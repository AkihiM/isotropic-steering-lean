import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Volume sampling for a finite tight frame

The probability mass is defined on all finite subsets, with zero weight outside
cardinality d. The rectangular determinant calculation uses Sylvester's identity
and the principal-minor expansion of det(I + X M) over the polynomial ring.
-/

noncomputable section
open Finset Matrix Polynomial
open scoped ComplexConjugate ComplexOrder
namespace C1.Volume

variable {d n : ℕ}
variable (v : Fin n → Fin d → ℂ) (w : Fin n → ℝ)

/-- Gram matrix of the unweighted columns, intrinsically indexed by the set. -/
def gram (S : Finset (Fin n)) : Matrix S S ℂ :=
  Matrix.of fun i j => star (v i) ⬝ᵥ v j

/-- Squared volume times the product of the weights. -/
def prob (S : Finset (Fin n)) : ℝ :=
  if S.card = d then (∏ i ∈ S, w i) * (gram v S).det.re else 0

private theorem coeff_top {m : Type} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ) :
    (det (1 + (X : ℂ[X]) • A.map C)).coeff (Fintype.card m) = A.det := by
  let e : (univ : Finset m) ≃ m := ⟨Subtype.val, fun i => ⟨i, mem_univ _⟩, fun _ => rfl, fun _ => rfl⟩
  rw [coeff_det_one_add_X_smul_eq_sum_minors, ← Finset.card_univ, powersetCard_self, sum_singleton]
  exact det_submatrix_equiv_self e A

private theorem coeff_comm {m l : Type} [Fintype m] [Fintype l] [DecidableEq m] [DecidableEq l]
    (A : Matrix m l ℂ) (B : Matrix l m ℂ) :
    (det (1 + (X : ℂ[X]) • (A * B).map C)).coeff (Fintype.card l) = (B * A).det := by
  rw [← coeff_top (B * A), Matrix.map_mul, Matrix.map_mul, ← Matrix.smul_mul,
    Matrix.det_one_add_mul_comm, Matrix.mul_smul]

private theorem minor_identity (b : Fin n → ℂ) :
    (∑ S ∈ (univ : Finset (Fin n)).powersetCard d, (∏ i ∈ S, b i) * (gram v S).det) =
    det (∑ i, b i • vecMulVec (v i) (star (v i))) := by
  let A : Matrix (Fin n) (Fin d) ℂ := Matrix.of fun i a => b i * star (v i a)
  let B : Matrix (Fin d) (Fin n) ℂ := Matrix.of fun a i => v i a
  have hBA : B * A = ∑ i, b i • vecMulVec (v i) (star (v i)) := by
    ext a c
    simp only [A, B, Matrix.mul_apply, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, vecMulVec_apply, Pi.star_apply]
    exact sum_congr rfl fun _ _ => by ring
  rw [← hBA, ← coeff_comm A B, Fintype.card_fin, coeff_det_one_add_X_smul_eq_sum_minors]
  refine sum_congr rfl fun S _ => ?_
  have hAB : (A * B).submatrix (Subtype.val : S → Fin n) (Subtype.val : S → Fin n) =
      Matrix.of fun (i j : S) => b i * gram v S i j := by
    ext i j
    simp only [submatrix_apply, Matrix.mul_apply, A, B, gram, Matrix.of_apply, dotProduct,
      Pi.star_apply, Finset.mul_sum, mul_assoc]
  rw [hAB, Matrix.det_mul_column (fun i : S => b i) (gram v S), prod_coe_sort S b]

theorem gram_eq (S : Finset (Fin n)) :
    gram v S = (Matrix.of (fun a (i : S) => v i a))ᴴ * (Matrix.of (fun a (i : S) => v i a)) := by
  ext i j
  rfl

theorem gram_nonneg (S : Finset (Fin n)) : 0 ≤ (gram v S).det := by
  rw [gram_eq]
  exact (Matrix.posSemidef_conjTranspose_mul_self _).det_nonneg

theorem gram_det_real (S : Finset (Fin n)) :
    ((gram v S).det.re : ℂ) = (gram v S).det := by
  exact Complex.ext rfl (Complex.nonneg_iff.mp (gram_nonneg v S)).2

theorem prob_nonneg (hw : ∀ i, 0 < w i) (S : Finset (Fin n)) :
    0 ≤ prob v w S := by
  unfold prob
  split_ifs
  · exact mul_nonneg (prod_nonneg fun i _ => (hw i).le)
      (Complex.nonneg_iff.mp (gram_nonneg v S)).1
  · exact le_rfl

theorem multivariate (z : Fin n → ℂ) :
    (∑ S : Finset (Fin n), (prob v w S : ℂ) * ∏ i ∈ S, z i) =
    det (∑ i, ((w i : ℂ) * z i) • vecMulVec (v i) (star (v i))) := by
  have h : univ.filter (fun S : Finset (Fin n) => S.card = d) =
      (univ : Finset (Fin n)).powersetCard d := by
    ext S
    simp [Finset.mem_powersetCard]
  rw [← minor_identity, ← h, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  by_cases hs : S.card = d
  · simp only [prob, ite_eq_left hs, Complex.ofReal_mul, Complex.ofReal_prod, gram_det_real,
      Finset.prod_mul_distrib]
    ring
  · simp [prob, hs]

variable (hu : ∀ i, ∑ a, ‖v i a‖ ^ 2 = 1)
variable (ht : ∑ i, (w i : ℂ) • Matrix.vecMulVec (v i) (star (v i)) =
  (1 : Matrix (Fin d) (Fin d) ℂ))

include ht in
theorem total : ∑ S : Finset (Fin n), prob v w S = 1 := by
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum, Complex.ofReal_one, prod_const_one, mul_one, ht, det_one]
    using (multivariate v w fun _ => 1)

include ht in
theorem generating (J : Finset (Fin n)) (t : ℂ) :
    (∑ S : Finset (Fin n), (prob v w S : ℂ) * t ^ (S ∩ J).card) =
    det (1 + (t - 1) • ∑ i ∈ J, (w i : ℂ) • vecMulVec (v i) (star (v i))) := by
  let z : Fin n → ℂ := fun i => if i ∈ J then t else 1
  have hz : ∀ S : Finset (Fin n), t ^ (S ∩ J).card = ∏ i ∈ S, z i := by
    intro S
    simp [z, Finset.prod_ite_mem]
  simp_rw [hz]
  rw [multivariate]
  congr 1
  conv_rhs => lhs; rw [← ht]
  rw [Finset.smul_sum]
  conv_rhs => rhs; rw [← Finset.univ_inter J, ← Finset.sum_ite_mem]
  rw [← Finset.sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ J
  · simp only [z, ite_eq_left hi, ← mul_smul, ← add_smul]
    congr 1
    ring
  · simp [z, hi]

include ht in
/-- Inclusion probability of an arbitrary prescribed set of columns. -/
theorem inclusion (J : Finset (Fin n)) :
    (∑ S : Finset (Fin n), if J ⊆ S then prob v w S else 0) =
      (∏ i ∈ J, w i) * (gram v J).det.re := by
  let A : Matrix (Fin d) J ℂ := Matrix.of fun a i => v i a
  let B : Matrix J (Fin d) ℂ := Matrix.of fun i a => (w i : ℂ) * star (v i a)
  have hAB : A * B = ∑ i ∈ J, (w i : ℂ) • vecMulVec (v i) (star (v i)) := by
    rw [← sum_coe_sort J (fun i => (w i : ℂ) • vecMulVec (v i) (star (v i)))]
    ext a b
    simp only [A, B, Matrix.mul_apply, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, vecMulVec_apply, Pi.star_apply]
    exact sum_congr rfl fun _ _ => by ring
  have hBA : B * A = Matrix.of fun (i j : J) => (w i : ℂ) * gram v J i j := by
    ext i j
    simp only [Matrix.mul_apply, A, B, gram, Matrix.of_apply, dotProduct,
      Pi.star_apply, Finset.mul_sum, mul_assoc]
  have poly :
      (∑ S : Finset (Fin n), C (prob v w S : ℂ) * (X + 1) ^ (S ∩ J).card) =
      det (1 + (X : ℂ[X]) • (A * B).map C) := by
    apply Polynomial.funext
    intro t
    rw [eval_finsetSum]
    simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one]
    rw [generating v w ht, add_sub_cancel_right, ← hAB]
    conv_rhs => rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext a b
    by_cases hh : a = b <;> simp [RingHom.mapMatrix_apply, hh, -Matrix.map_mul] <;> exact mul_comm _ _
  have hc := congrArg (fun p : ℂ[X] => p.coeff (Fintype.card J)) poly
  rw [coeff_comm, hBA, Matrix.det_mul_column (fun i : J => (w i : ℂ)) (gram v J),
    prod_coe_sort J (fun i => (w i : ℂ)), finsetSum_coeff, Fintype.card_coe] at hc
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_prod, gram_det_real, ← hc]
  refine sum_congr rfl fun S _ => ?_
  rw [coeff_C_mul, coeff_X_add_one_pow]
  by_cases h : J ⊆ S
  · simp [h]
  · have hlt : (S ∩ J).card < J.card :=
      Finset.card_lt_card ⟨inter_subset_right, fun hh => h (hh.trans inter_subset_left)⟩
    simp [h, Nat.choose_eq_zero_of_lt hlt]

include hu in
theorem unit_dot (i : Fin n) : star (v i) ⬝ᵥ v i = 1 := by
  have h := congrArg Complex.ofReal (hu i)
  simp only [Complex.ofReal_sum, Complex.ofReal_one, ← Complex.normSq_eq_norm_sq,
    ← Complex.mul_conj] at h
  rw [← h, dotProduct]
  exact sum_congr rfl fun i _ => mul_comm _ _

include hu ht in
theorem single (i : Fin n) :
    (∑ S : Finset (Fin n), if i ∈ S then prob v w S else 0) = w i := by
  have hdet : (gram v {i}).det = 1 := by
    rw [det_unique]
    simp [gram, unit_dot v hu]
  simpa [hdet, -det_unique] using inclusion v w ht {i}

include hu ht in
theorem pair (i j : Fin n) (hij : i ≠ j) :
    (∑ S : Finset (Fin n), if i ∈ S ∧ j ∈ S then prob v w S else 0) =
      w i * w j * (1 - ‖star (v i) ⬝ᵥ v j‖ ^ 2) := by
  let e : Fin 2 ≃ ({i,j} : Finset (Fin n)) :=
    { toFun := fun a => if a = 0 then ⟨i, by simp⟩ else ⟨j, by simp⟩
      invFun := fun a => if a.val = i then 0 else 1
      left_inv := by
        intro a
        fin_cases a <;> simp [hij.symm]
      right_inv := by
        rintro ⟨a,ha⟩
        simp only [mem_insert, mem_singleton] at ha
        rcases ha with rfl | rfl <;> simp [hij.symm] }
  have hdet : (gram v {i,j}).det.re = 1 - ‖star (v i) ⬝ᵥ v j‖ ^ 2 := by
    rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_two]
    simp only [submatrix_apply, gram, Matrix.of_apply, e, Equiv.coe_fn_mk, ite_true,
      one_ne_zero, ite_false, unit_dot v hu]
    rw [star_dotProduct (v j) (v i), Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
    simp only [one_mul, Complex.sub_re, Complex.one_re, Complex.ofReal_re]
  simpa [Finset.insert_subset_iff, hij, hdet] using inclusion v w ht {i,j}

end C1.Volume

