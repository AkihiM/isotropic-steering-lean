import C1.VolumeConditioning
import C1.VolumeAvoidance

/-!
# Conditional avoidance

A finite Cauchy-Binet identity on the projected frame gives the determinant
and exponential bound for the event that all the residual sampled columns pass
a deterministic test. The failing set J must exclude the conditioned indices.
-/
noncomputable section
open Finset Matrix
open scoped ComplexOrder
namespace C1.Volume

variable {d n : ℕ}
variable (v : Fin n → Fin d → ℂ) (w : Fin n → ℝ)
variable (K J : Finset (Fin n))

private theorem all_minors (M : Matrix (Fin n) (Fin n) ℂ) :
    det (1 + M) = ∑ T : Finset (Fin n),
      (M.submatrix (Subtype.val : T → Fin n) (Subtype.val : T → Fin n)).det := by
  let D := (detRowAlternating : ((Fin n → ℂ) [⋀^Fin n]→ₗ[ℂ] ℂ))
  rw [add_comm]
  change D (M.row + (1 : Matrix (Fin n) (Fin n) ℂ).row) = _
  rw [D.map_add_univ]
  exact sum_congr rfl fun T _ => Matrix.det_piecewise_one_eq_submatrix_det M T

private theorem all_minors_weighted (z : Fin n → ℂ) :
    det (1 + ∑ i, z i • vecMulVec (v i) (star (v i))) =
      ∑ T : Finset (Fin n), (∏ j ∈ T, z j) * (gram v T).det := by
  let A : Matrix (Fin n) (Fin d) ℂ := Matrix.of fun i a => z i * star (v i a)
  let B : Matrix (Fin d) (Fin n) ℂ := Matrix.of fun a i => v i a
  have hBA : B * A = ∑ i, z i • vecMulVec (v i) (star (v i)) := by
    ext a c
    simp only [A, B, Matrix.mul_apply, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, vecMulVec_apply, Pi.star_apply]
    exact sum_congr rfl fun _ _ => by ring
  rw [← hBA, Matrix.det_one_add_mul_comm, all_minors]
  refine sum_congr rfl fun S _ => ?_
  have hAB : (A * B).submatrix (Subtype.val : S → Fin n) (Subtype.val : S → Fin n) =
      Matrix.of fun (i j : S) => z i * gram v S i j := by
    ext i j
    simp only [submatrix_apply, Matrix.mul_apply, A, B, gram, Matrix.of_apply, dotProduct,
      Pi.star_apply, Finset.mul_sum, mul_assoc]
  rw [hAB, Matrix.det_mul_column (fun i : S => z i) (gram v S), prod_coe_sort S z]

private theorem det_avoid :
    det (1 - H v w J) =
      ((∑ T ∈ J.powerset, (-1 : ℝ) ^ T.card * ((∏ j ∈ T, w j) * (gram v T).det.re) : ℝ) : ℂ) := by
  let z : Fin n → ℂ := fun i => if i ∈ J then -(w i : ℂ) else 0
  have hz : -H v w J = ∑ i, z i • vecMulVec (v i) (star (v i)) := by
    rw [H, ← Finset.sum_neg_distrib, ← Finset.sum_ite_mem_eq]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : i ∈ J <;> simp [h, z]
  rw [sub_eq_add_neg, hz, all_minors_weighted, Complex.ofReal_sum]
  have h0 : ∀ T ∈ (univ : Finset (Finset (Fin n))), T ∉ J.powerset →
      (∏ i ∈ T, z i) * (gram v T).det = 0 := by
    intro T _ ht
    obtain ⟨i, hi, hn⟩ := Finset.not_subset.mp (mt Finset.mem_powerset.mpr ht)
    rw [prod_eq_zero hi (show z i = 0 from ite_eq_right hn), zero_mul]
  rw [← Finset.sum_subset (subset_univ J.powerset) h0]
  refine sum_congr rfl fun T ht => ?_
  have he : ∏ i ∈ T, z i = ∏ i ∈ T, -(w i : ℂ) :=
    prod_congr rfl fun _ hi => ite_eq_left (mem_powerset.mp ht hi)
  rw [he, prod_neg]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
    Complex.ofReal_prod, gram_det_real, mul_assoc]

private theorem avoidance_ie (p : Finset (Fin n) → ℝ) :
    (∑ S, if K ⊆ S ∧ Disjoint S J then p S else 0) =
      ∑ T ∈ J.powerset, (-1 : ℝ) ^ T.card *
        (∑ S, if K ∪ T ⊆ S then p S else 0) := by
  simp_rw [Finset.mul_sum]
  rw [sum_comm (s := J.powerset)]
  refine sum_congr rfl fun S _ => ?_
  by_cases h : K ⊆ S
  · let b : Fin n → ℝ := fun i => if i ∈ S then -1 else 0
    have hp : (if Disjoint S J then (1 : ℝ) else 0) =
        ∏ i ∈ J, (1 + b i) := by
      by_cases hd : Disjoint S J
      · rw [ite_eq_left hd]
        exact (prod_eq_one fun i hi => by simp [b, hd.symm.notMem_of_mem_left_finset hi]).symm
      · obtain ⟨i, hi, hj⟩ := Finset.not_disjoint_iff.mp hd
        rw [ite_eq_right hd]
        exact (prod_eq_zero hj (by simp [b, hi])).symm
    simp only [Finset.union_subset_iff, h, true_and]
    rw [← one_mul (p S)]
    conv_lhs => rw [← zero_mul (p S), ← ite_mul, hp, Finset.prod_one_add, Finset.sum_mul]
    refine sum_congr rfl fun T _ => ?_
    by_cases ht : T ⊆ S
    · have hb : ∏ i ∈ T, b i = ∏ _i ∈ T, (-1 : ℝ) :=
        prod_congr rfl fun _ hi => ite_eq_left (ht hi)
      rw [hb, prod_const, ite_eq_left ht, one_mul]
    · obtain ⟨i, hi, hn⟩ := Finset.not_subset.mp ht
      rw [prod_eq_zero hi (show b i = 0 from ite_eq_right hn), zero_mul, ite_eq_right ht, mul_zero]
  · simp [h, Finset.union_subset_iff]

def conditionalAvoidance : ℝ :=
  (∑ S : Finset (Fin n), if K ⊆ S ∧ Disjoint S J then prob v w S else 0) /
    (∑ S : Finset (Fin n), if K ⊆ S then prob v w S else 0)

variable (hK : (gram v K).det ≠ 0)
variable (hw : ∀ i, 0 < w i)
variable (ht : ∑ i, (w i : ℂ) • Matrix.vecMulVec (v i) (star (v i)) =
  (1 : Matrix (Fin d) (Fin d) ℂ))

include hK hw ht in
theorem conditionalAvoidance_det (h : Disjoint K J) :
    (conditionalAvoidance v w K J : ℂ) = (1 - H (projected v K) w J).det := by
  rw [det_avoid, conditionalAvoidance, avoidance_ie, sum_div]
  apply congrArg Complex.ofReal
  refine sum_congr rfl fun T ht' => ?_
  rw [mul_div_assoc, conditional_inclusion v w K T hK hw ht
    (Finset.disjoint_of_subset_right (mem_powerset.mp ht') h)]

include hK hw ht in
theorem conditionalAvoidance_le (h : Disjoint K J) :
    conditionalAvoidance v w K J ≤
      Real.exp (-(∑ j ∈ J, w j * ∑ a, ‖projected v K j a‖ ^ 2)) := by
  let y := projected v K
  let M := 1 - H y w J
  have hp : M.PosSemidef := by
    have hQ : (1 - Q v K).PosSemidef := by
      rw [Q, sub_sub_cancel]
      have hg : (gram v K).PosSemidef := by
        rw [gram_columns]
        exact Matrix.posSemidef_conjTranspose_mul_self _
      exact hg.inv.mul_mul_conjTranspose_same _
    have hsum : H y w J + H y w Jᶜ = Q v K := by
      rw [H, H, sum_add_sum_compl]
      exact projected_tight v w K hK ht
    have hm : M = (1 - Q v K) + H y w Jᶜ := by
      unfold M
      rw [← hsum]
      abel
    rw [hm]
    exact hQ.add (H_psd y w Jᶜ hw)
  let e := hp.isHermitian.eigenvalues
  have hd : conditionalAvoidance v w K J = ∏ i, e i := by
    apply Complex.ofReal_injective
    rw [conditionalAvoidance_det v w K J hK hw ht h, Complex.ofReal_prod]
    exact hp.isHermitian.det_eq_prod_eigenvalues
  have hsum : (∑ i, (e i - 1)) = -(∑ j ∈ J, w j * ∑ a, ‖y j a‖ ^ 2) := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_natCast, Complex.ofReal_neg,
      Complex.ofReal_sum]
    have hm : (∑ i, (e i : ℂ)) = M.trace := hp.isHermitian.trace_eq_sum_eigenvalues.symm
    rw [hm, show M = 1 - H y w J from rfl, Matrix.trace_sub, Matrix.trace_one,
      Fintype.card_fin, H, Matrix.trace_sum, sub_right_comm, sub_self, zero_sub]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [Matrix.trace_smul, Matrix.trace_vecMulVec, dotProduct_comm, dot_len, ← len_sq,
      Complex.ofReal_mul, Complex.ofReal_pow, smul_eq_mul]
  rw [hd, ← hsum, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun i _ => hp.eigenvalues_nonneg i) fun i _ => ?_
  simpa using Real.add_one_le_exp (e i - 1)

end C1.Volume

