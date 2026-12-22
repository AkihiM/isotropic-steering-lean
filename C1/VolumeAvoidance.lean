import C1.Volume
import Mathlib.Tactic.Abel
import Mathlib.Analysis.Complex.Exponential

/-!
# Exclusion of a set of columns

The allowed set A is the complement of the excluded set J in §5. The
formulas use the original coordinates, even after conditioning.
-/
noncomputable section
open Finset Matrix
open scoped ComplexOrder
namespace C1.Volume
variable {d n : ℕ}
variable (v : Fin n → Fin d → ℂ) (w : Fin n → ℝ)
variable (A : Finset (Fin n))

def H : Matrix (Fin d) (Fin d) ℂ :=
  ∑ i ∈ A, (w i : ℂ) • Matrix.vecMulVec (v i) (star (v i))

def survival : ℝ := ∑ S : Finset (Fin n), if S ⊆ A then prob v w S else 0

def survivingInclusion (i : Fin n) : ℝ :=
  (∑ S : Finset (Fin n), if S ⊆ A ∧ i ∈ S then prob v w S else 0) / survival v w A

theorem survival_det : (survival v w A : ℂ) = (H v w A).det := by
  let z : Fin n → ℂ := fun i => if i ∈ A then 1 else 0
  have hm : H v w A =
      ∑ i, ((w i : ℂ) * z i) • vecMulVec (v i) (star (v i)) := by
    unfold H
    rw [← Finset.sum_ite_mem_eq]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : i ∈ A <;> simp [h, z]
  rw [hm, ← multivariate, survival, Complex.ofReal_sum]
  refine sum_congr rfl fun S _ => ?_
  by_cases h : S ⊆ A
  · have h1 : ∏ i ∈ S, z i = 1 :=
      prod_eq_one fun _ hi => ite_eq_left (h hi)
    rw [ite_eq_left h, h1, mul_one]
  · obtain ⟨i, hi, hn⟩ := Finset.not_subset.mp h
    have h0 : ∏ i ∈ S, z i = 0 := prod_eq_zero hi (ite_eq_right hn)
    rw [ite_eq_right h, h0, mul_zero, Complex.ofReal_zero]

theorem survivingInclusion_eq (i : Fin n) :
    survivingInclusion v w A i =
      (survival v w A - survival v w (A.erase i)) / survival v w A := by
  unfold survivingInclusion survival
  rw [← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun S _ => ?_
  by_cases h : S ⊆ A <;> by_cases k : i ∈ S <;> simp [Finset.subset_erase, h, k]

private theorem det_remove {M : Matrix (Fin d) (Fin d) ℂ} (h : IsUnit M.det)
    (u : Fin d → ℂ) (t : ℂ) :
    det (M - t • vecMulVec u (star u)) =
      M.det * (1 - t * (star u ⬝ᵥ M⁻¹ *ᵥ u)) := by
  have he : M - t • vecMulVec u (star u) =
      M * (1 + vecMulVec ((-t) • (M⁻¹ *ᵥ u)) (star u)) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_vecMulVec, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h, Matrix.one_mulVec,
      Matrix.smul_vecMulVec, neg_smul, sub_eq_add_neg]
  rw [he, det_mul, Matrix.vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow,
    dotProduct_smul, smul_eq_mul, neg_mul, sub_eq_add_neg]

variable (hq : 0 < survival v w A)

include hq in
theorem H_unit : IsUnit (H v w A).det := by
  rw [← survival_det, isUnit_iff_ne_zero]
  exact Complex.ofReal_ne_zero.mpr hq.ne'

include hq in
theorem survivingInclusion_formula (i : Fin n) (hi : i ∈ A) :
    survivingInclusion v w A i =
      w i * (star (v i) ⬝ᵥ (H v w A)⁻¹ *ᵥ (v i)).re := by
  have he : H v w (A.erase i) =
      H v w A - (w i : ℂ) • vecMulVec (v i) (star (v i)) := by
    rw [eq_sub_iff_add_eq, H, H, Finset.sum_erase_add _ _ hi]
  have hdet := survival_det v w (A.erase i)
  rw [he, det_remove (H_unit v w A hq), ← survival_det] at hdet
  have hr := congrArg Complex.re hdet
  simp only [Complex.ofReal_re, Complex.re_ofReal_mul, Complex.sub_re, Complex.one_re] at hr
  rw [survivingInclusion_eq, hr]
  apply (div_eq_iff hq.ne').mpr
  ring

variable (hw : ∀ i, 0 < w i)
variable (hu : ∀ i, ∑ a, ‖v i a‖ ^ 2 = 1)
variable (ht : ∑ i, (w i : ℂ) • Matrix.vecMulVec (v i) (star (v i)) =
  (1 : Matrix (Fin d) (Fin d) ℂ))

include hw in
theorem H_psd : (H v w A).PosSemidef :=
  Matrix.posSemidef_sum A fun i _ =>
    (Matrix.posSemidef_vecMulVec_self_star (v i)).smul (show 0 ≤ (w i : ℂ) from Complex.nonneg_iff.mpr ⟨(hw i).le, rfl⟩)

include ht in
theorem H_compl : H v w Aᶜ = 1 - H v w A := by
  rw [eq_sub_iff_add_eq, add_comm, H, H, Finset.sum_add_sum_compl, ht]

include hq hw ht in
theorem H_inverse_large : ((H v w A)⁻¹ - 1).PosSemidef := by
  have hc : (1 - H v w A).PosSemidef := H_compl v w A ht ▸ H_psd v w Aᶜ hw
  have h := hc.add ((H_psd v w A hw).inv.conjTranspose_mul_mul_same (1 - H v w A))
  rw [hc.isHermitian.eq, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_nonsing_inv _ (H_unit v w A hq), Matrix.mul_sub, Matrix.mul_one,
    Matrix.sub_mul, Matrix.nonsing_inv_mul _ (H_unit v w A hq), Matrix.one_mul] at h
  convert h using 1
  abel

include hq hw hu ht in
theorem survivingInclusion_ge (i : Fin n) (hi : i ∈ A) :
    w i ≤ survivingInclusion v w A i := by
  have h := (H_inverse_large v w A hq hw ht).re_dotProduct_nonneg (v i)
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, unit_dot v hu] at h
  change 0 ≤ Complex.re (_ - 1) at h
  rw [Complex.sub_re, Complex.one_re] at h
  rw [survivingInclusion_formula v w A hq i hi]
  exact le_mul_of_one_le_right (hw i).le (sub_nonneg.mp h)

include hq in
theorem survivingInclusion_total :
    (∑ i ∈ A, survivingInclusion v w A i) = d := by
  unfold survivingInclusion
  rw [← Finset.sum_div, Finset.sum_comm, div_eq_iff hq.ne', survival, Finset.mul_sum]
  refine sum_congr rfl fun S _ => ?_
  by_cases hs : S ⊆ A
  · by_cases hc : S.card = d
    · simp only [hs, true_and, ite_true, Finset.sum_ite_mem, inter_eq_right.mpr hs,
        Finset.sum_const, hc, nsmul_eq_mul]
    · simp [prob, hc]
  · simp [hs]

include hu ht in
theorem weight_total :
    (∑ i, w i) = d := by
  have h : survival v w univ = 1 := by simpa [survival] using total v w ht
  have hq' : 0 < survival v w univ := h.symm ▸ zero_lt_one
  have e : ∀ i, survivingInclusion v w univ i = w i := by
    intro i
    simp [survivingInclusion, h, single v w hu ht]
  simpa only [e] using survivingInclusion_total v w univ hq'

include hq hu ht in
theorem total_increase :
    (∑ i ∈ A, (survivingInclusion v w A i - w i)) = ∑ i ∈ Aᶜ, w i := by
  rw [sum_sub_distrib, survivingInclusion_total v w A hq, ← weight_total v w hu ht,
    sub_eq_iff_eq_add, add_comm, Finset.sum_add_sum_compl]


include hw in
theorem survival_nonneg : 0 ≤ survival v w A :=
  Finset.sum_nonneg fun S _ => by split <;> first | exact prob_nonneg v w hw S | exact le_rfl

include hw hu ht in
/-- Avoidance upper bound used in the small-maxima argument of §3. -/
theorem survival_le : survival v w A ≤ Real.exp (-(∑ j ∈ Aᶜ, w j)) := by
  have hp := H_psd v w A hw
  let e := hp.isHermitian.eigenvalues
  have hpdet : survival v w A = ∏ i, e i := by
    apply Complex.ofReal_injective
    rw [survival_det, hp.isHermitian.det_eq_prod_eigenvalues, Complex.ofReal_prod]
    rfl
  have hsum : (∑ i, e i) = ∑ j ∈ A, w j := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum]
    change (∑ i, (hp.isHermitian.eigenvalues i : ℂ)) = _
    have htrace : (∑ i, (e i : ℂ)) = (H v w A).trace := hp.isHermitian.trace_eq_sum_eigenvalues.symm
    rw [htrace, H, Matrix.trace_sum, Complex.ofReal_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.trace_smul, Matrix.trace_vecMulVec, dotProduct_comm, unit_dot v hu,
      smul_eq_mul, mul_one]
  have ht' : (∑ i, (e i - 1)) = -(∑ j ∈ Aᶜ, w j) := by
    rw [sum_sub_distrib, hsum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, ← weight_total v w hu ht, ← sum_add_sum_compl A w]
    abel
  rw [hpdet, ← ht', Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun i _ => hp.eigenvalues_nonneg i) fun i _ => ?_
  simpa using Real.add_one_le_exp (e i - 1)

include hw hu ht in
/-- Complementary union bound, with no independence assumption. -/
theorem survival_ge : 1 - (∑ j ∈ Aᶜ, w j) ≤ survival v w A := by
  have hwt : (∑ j ∈ Aᶜ, w j) =
      ∑ S : Finset (Fin n), ∑ j ∈ Aᶜ, if j ∈ S then prob v w S else 0 := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => (single v w hu ht i).symm
  rw [hwt, ← total v w ht, ← sum_sub_distrib]
  refine sum_le_sum fun S _ => ?_
  by_cases h : S ⊆ A
  · rw [ite_eq_left h]
    apply sub_le_self
    exact sum_nonneg fun i _ => by split <;> first | exact prob_nonneg v w hw S | exact le_rfl
  · obtain ⟨i, hi, hn⟩ := Finset.not_subset.mp h
    rw [ite_eq_right h, sub_nonpos]
    exact (ite_eq_left hi : (if i ∈ S then prob v w S else 0) = prob v w S).symm.le.trans
      (single_le_sum (f := fun j => if j ∈ S then prob v w S else 0)
        (fun j _ => by split <;> first | exact prob_nonneg v w hw S | exact le_rfl)
        (Finset.mem_compl.mpr hn))

include hw hu ht in
theorem weight_le_one (i : Fin n) : w i ≤ 1 := by
  rw [← single v w hu ht i, ← total v w ht]
  refine sum_le_sum fun S _ => ?_
  split
  · exact le_rfl
  · exact prob_nonneg v w hw S

include hu ht in
/-- Parallel pieces of a split outcome cannot both be sampled. -/
theorem parallel_exclusion (i j : Fin n) (hij : i ≠ j)
    (hp : ‖star (v i) ⬝ᵥ v j‖ ^ 2 = 1) :
    (∑ S : Finset (Fin n), if i ∈ S ∧ j ∈ S then prob v w S else 0) = 0 := by
  rw [pair v w hu ht i j hij, hp, sub_self, mul_zero]

include hu ht in
/-- Orthogonal pieces have product joint inclusion probability. -/
theorem orthogonal_product (i j : Fin n) (hij : i ≠ j)
    (ho : star (v i) ⬝ᵥ v j = 0) :
    (∑ S : Finset (Fin n), if i ∈ S ∧ j ∈ S then prob v w S else 0) = w i * w j := by
  rw [pair v w hu ht i j hij, ho, norm_zero]
  simp

end C1.Volume

