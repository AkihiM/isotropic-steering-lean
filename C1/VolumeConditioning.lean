import C1.Volume
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# Conditioning the volume sample

Projection is computed in the original coordinate space. The rank-drop
is recorded in the cardinality of the residual sample.
-/

noncomputable section
open Finset Matrix
open scoped ComplexConjugate ComplexOrder
namespace C1.Volume

variable {d n : ℕ}
variable (v : Fin n → Fin d → ℂ) (w : Fin n → ℝ)
variable (K T : Finset (Fin n))

def columns : Matrix (Fin d) K ℂ := Matrix.of fun a i => v i a

theorem gram_columns : gram v K = (columns v K)ᴴ * columns v K := gram_eq v K

theorem independent_iff :
    (gram v K).det ≠ 0 ↔
      LinearIndependent ℂ (fun i : K => (WithLp.toLp 2 (v i) : EuclideanSpace ℂ (Fin d))) := by
  rw [← Matrix.det_gram_ne_zero_iff_linearIndependent]
  have he : gram v K = Matrix.gram ℂ
      (fun i : K => (WithLp.toLp 2 (v i) : EuclideanSpace ℂ (Fin d))) := by
    ext i j
    rw [Matrix.gram_apply, EuclideanSpace.inner_eq_star_dotProduct]
    exact dotProduct_comm (star (v i)) (v j)
  rw [he]

theorem gram_det_sq (e : Fin d ≃ K) :
    (gram v K).det.re = ‖((columns v K).submatrix id e).det‖ ^ 2 := by
  let A := (columns v K).submatrix id e
  have h : (gram v K).submatrix e e = Aᴴ * A := by
    ext i j
    rfl
  rw [← Matrix.det_submatrix_equiv_self e, h, det_mul, det_conjTranspose, Complex.star_def,
    mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- Orthogonal projection onto the perpendicular complement of the selected span. -/
def Q : Matrix (Fin d) (Fin d) ℂ :=
  1 - columns v K * (gram v K)⁻¹ * (columns v K)ᴴ

def projected (j : Fin n) : Fin d → ℂ := Q v K *ᵥ v j

theorem Q_star : (Q v K)ᴴ = Q v K := by
  unfold Q
  rw [gram_columns, conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, conjTranspose_nonsing_inv, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.mul_assoc]

variable (hK : (gram v K).det ≠ 0)

include hK in
theorem Q_kills : Q v K * columns v K = 0 := by
  rw [Q, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, ← gram_columns,
    Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.mpr hK), sub_self]

include hK in
theorem Q_idem : Q v K * Q v K = Q v K := by
  conv_lhs => rhs; unfold Q
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Q_kills v K hK,
    Matrix.zero_mul, Matrix.zero_mul, sub_zero]

theorem Q_fix {x : Fin d → ℂ} (h : (columns v K)ᴴ *ᵥ x = 0) : Q v K *ᵥ x = x := by
  rw [Q, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, h,
    Matrix.mulVec_zero, sub_zero]

include hK in
theorem projected_gram :
    gram (projected v K) T = (columns v T)ᴴ * Q v K * columns v T := by
  have hc : columns (projected v K) T = Q v K * columns v T := by
    ext a j
    rfl
  rw [gram_columns, hc, conjTranspose_mul, Q_star, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ (Q v K) (Q v K), Q_idem v K hK]

include hK in
theorem factor (h : Disjoint K T) :
    (gram v (K ∪ T)).det = (gram v K).det * (gram (projected v K) T).det := by
  let e := Equiv.Finset.union K T h
  have blocks : (gram v (K ∪ T)).submatrix e e =
      Matrix.fromBlocks (gram v K) ((columns v K)ᴴ * columns v T)
        ((columns v T)ᴴ * columns v K) (gram v T) := by
    ext (i | i) (j | j) <;> rfl
  let _ : Invertible (gram v K) :=
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hK)).invertible
  rw [← Matrix.det_submatrix_equiv_self e, blocks, Matrix.det_fromBlocks₁₁,
    Matrix.invOf_eq_nonsing_inv, projected_gram v K T hK, Q, Matrix.mul_sub, Matrix.mul_one,
    Matrix.sub_mul, gram_columns v T]
  simp only [Matrix.mul_assoc]

theorem factor_real (hK' : (gram v K).det ≠ 0) (h : Disjoint K T) :
    (gram v (K ∪ T)).det.re = (gram v K).det.re * (gram (projected v K) T).det.re := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, gram_det_real, gram_det_real, gram_det_real, factor v K T hK' h]

variable (hw : ∀ i, 0 < w i)
variable (ht : ∑ i, (w i : ℂ) • Matrix.vecMulVec (v i) (star (v i)) =
  (1 : Matrix (Fin d) (Fin d) ℂ))

include hK ht in
theorem projected_tight :
    ∑ j, (w j : ℂ) • vecMulVec (projected v K j) (star (projected v K j)) = Q v K := by
  conv_rhs => rw [← Q_idem v K hK]; lhs; rw [← Matrix.mul_one (Q v K), ← ht]
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    projected, Matrix.star_mulVec, Q_star]

include hK hw in
theorem positive_mass :
    0 < (∏ i ∈ K, w i) * (gram v K).det.re := by
  apply mul_pos (prod_pos fun i _ => hw i)
  apply lt_of_le_of_ne (Complex.nonneg_iff.mp (gram_nonneg v K)).1
  intro h
  apply hK
  rw [← gram_det_real, ← h, Complex.ofReal_zero]

include hK hw ht in
/-- Conditional *inclusion* probabilities in the projected, unnormalised frame. -/
theorem conditional_inclusion (h : Disjoint K T) :
    (∑ S : Finset (Fin n), if K ∪ T ⊆ S then prob v w S else 0) /
      (∑ S : Finset (Fin n), if K ⊆ S then prob v w S else 0) =
    (∏ j ∈ T, w j) * (gram (projected v K) T).det.re := by
  rw [inclusion v w ht, inclusion v w ht, factor_real v K T hK h, Finset.prod_union h]
  apply (div_eq_iff (positive_mass v w K hK hw).ne').mpr
  ring

include hK hw ht in
/-- Conditional *point* probabilities on the residual subsets. -/
theorem conditional (h : Disjoint K T) :
    prob v w (K ∪ T) /
      (∑ S : Finset (Fin n), if K ⊆ S then prob v w S else 0) =
    if K.card + T.card = d then (∏ j ∈ T, w j) * (gram (projected v K) T).det.re else 0 := by
  rw [prob, Finset.card_union_of_disjoint h, inclusion v w ht, factor_real v K T hK h,
    Finset.prod_union h]
  split_ifs
  · apply (div_eq_iff (positive_mass v w K hK hw).ne').mpr
    ring
  · rw [zero_div]


/-- The Euclidean length, for vectors represented as plain coordinate functions. -/
def len (x : Fin d → ℂ) : ℝ := Real.sqrt (∑ a, ‖x a‖ ^ 2)

/-- Division by zero is total in Lean. A zero column stays zero and gets weight zero. -/
def normalized (x : Fin d → ℂ) : Fin d → ℂ := (len x : ℂ)⁻¹ • x

theorem len_sq (x : Fin d → ℂ) : len x ^ 2 = ∑ a, ‖x a‖ ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem dot_len (x : Fin d → ℂ) : star x ⬝ᵥ x = (len x : ℂ) ^ 2 := by
  rw [← Complex.ofReal_pow, len_sq, Complex.ofReal_sum, dotProduct]
  refine sum_congr rfl fun a _ => ?_
  rw [Pi.star_apply, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.star_def,
    mul_comm]

theorem reconstruct (x : Fin d → ℂ) : (len x : ℂ) • normalized x = x := by
  by_cases h : (len x : ℂ) = 0
  · have hx : x = 0 := (dotProduct_star_self_eq_zero).mp (by rw [dot_len, h]; simp)
    rw [h, zero_smul, hx]
  · rw [normalized, smul_smul, mul_inv_cancel₀ h, one_smul]

theorem unit_normalized (x : Fin d → ℂ) (hx : x ≠ 0) :
    (∑ a, ‖normalized x a‖ ^ 2) = 1 := by
  have h : (len x : ℂ) ≠ 0 := by
    intro h
    exact hx ((dotProduct_star_self_eq_zero).mp (by rw [dot_len, h]; simp))
  apply Complex.ofReal_injective
  rw [← len_sq, Complex.ofReal_pow, ← dot_len, normalized, star_smul, star_inv₀,
    Complex.star_def, Complex.conj_ofReal, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, dot_len, Complex.ofReal_one, sq, ← mul_assoc _ (len x : ℂ) (len x : ℂ),
    inv_mul_cancel₀ h, one_mul, inv_mul_cancel₀ h]

theorem normalized_gram :
    (gram v T).det.re =
      (∏ j ∈ T, len (v j) ^ 2) * (gram (fun j => normalized (v j)) T).det.re := by
  let U := gram (fun j => normalized (v j)) T
  let a : T → ℂ := fun i => (len (v i) : ℂ)
  have he : gram v T =
      Matrix.of fun i j => a i * (Matrix.of fun p q => a q * U p q) i j := by
    ext i j
    change star (v i) ⬝ᵥ v j =
      (len (v i) : ℂ) * ((len (v j) : ℂ) * (star (normalized (v i)) ⬝ᵥ normalized (v j)))
    conv_lhs => lhs; arg 1; rw [← reconstruct (v i)]
    conv_lhs => rhs; rw [← reconstruct (v j)]
    rw [star_smul, Complex.star_def, Complex.conj_ofReal, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, gram_det_real, gram_det_real, he, det_mul_column a,
    det_mul_row a, Complex.ofReal_prod]
  have hp : ∏ i : T, a i = ∏ j ∈ T, (len (v j) : ℂ) :=
    prod_coe_sort T (fun j => (len (v j) : ℂ))
  simp only [hp, Complex.ofReal_pow, prod_pow, U]
  ring

include hK hw ht in
/-- The same law with unit columns and weights λⱼ‖Qvⱼ‖². -/
theorem conditional_normalized (h : Disjoint K T) :
    prob v w (K ∪ T) /
      (∑ S : Finset (Fin n), if K ⊆ S then prob v w S else 0) =
    if K.card + T.card = d then
      (∏ j ∈ T, w j * ∑ a, ‖projected v K j a‖ ^ 2) *
        (gram (fun j => normalized (projected v K j)) T).det.re
    else 0 := by
  rw [conditional v w K T hK hw ht h, normalized_gram (projected v K) T, prod_mul_distrib,
    mul_assoc]
  simp_rw [len_sq]

include hK ht in
theorem normalized_tight :
    (∑ j, ((w j * ∑ a, ‖projected v K j a‖ ^ 2 : ℝ) : ℂ) •
      vecMulVec (normalized (projected v K j)) (star (normalized (projected v K j)))) =
      Q v K := by
  rw [← projected_tight v w K hK ht]
  refine sum_congr rfl fun j _ => ?_
  generalize projected v K j = x
  rw [← len_sq, Complex.ofReal_mul, Complex.ofReal_pow, sq, mul_smul, mul_smul,
    ← Matrix.smul_vecMulVec, ← Matrix.vecMulVec_smul, reconstruct]
  have he : (len x : ℂ) • star (normalized x) = star x := by
    simpa only [star_smul, Complex.star_def, Complex.conj_ofReal] using
      congrArg star (reconstruct x)
  rw [he]

end C1.Volume

