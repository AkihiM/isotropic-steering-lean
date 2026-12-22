import C1.Scalar
import C1.ErrorIntegralPairs

/-!
# Closing the scalar comparison from the interpolation and residual-law inputs

The pairwise derivative is projected onto the real part. One common phase
has been averaged into h, leaving the difference θ. The discrepancy of h
from a phase-independent function matters only below rho. The analytical
inputs to the result are spelled out by InterpolationEstimate and LocalBound.
-/
noncomputable section
open Real MeasureTheory Set
namespace C1.Frame
open ErrorIntegral
variable {d n : ℕ} (F : Frame d n)

def corr (i j : Fin n) : ℝ := √(F.ov i j)

lemma corr_eq (i j : Fin n) :
    F.corr i j = ‖star (F.v i) ⬝ᵥ F.v j‖ := by
  rw [corr, ov, sqrt_sq (norm_nonneg _)]

lemma corr_sq (i j : Fin n) : (F.corr i j)^2 = F.ov i j :=
  Real.sq_sqrt (F.ov_nonneg i j)

lemma corr_le_one (i j : Fin n) : F.corr i j ≤ 1 := by
  have h := F.ov_le_one i j
  nlinarith [F.corr_sq i j]

private lemma defect_weight [NeZero d] : (∑ i, F.w i * F.defect i) = d * F.D := by
  have hd : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [D, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [p, ← mul_assoc, mul_div_cancel₀ _ hd]

/-- The two Young corrections each have the same total mass as the defect. -/
theorem summed_row_cost [NeZero d] :
    (∑ i, ∑ j, F.w i * F.w j * rowCost d (F.corr i j) (F.defect i + F.defect j)) =
       3 * d * F.D := by
  have hd : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have h1 (i) : (∑ j, F.w i * F.w j *
      rowCost d (F.corr i j) (F.defect i + F.defect j)) =
      F.w i * F.defect i + (F.w i * F.defect i + F.w i * F.D) := by
    calc
      _ = ∑ j, (F.w i * (F.w j * F.ov i j * min 1 (log d * (1-F.ov i j))) +
           ((F.w i * F.defect i / d) * F.w j + (F.w i / d) * (F.w j * F.defect j))) :=
        Finset.sum_congr rfl fun j _ => by rw [rowCost, F.corr_sq]; ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, ← Finset.mul_sum, F.sum_w, F.defect_weight,
          div_mul_cancel₀ _ hd, ← mul_assoc (F.w i / d), div_mul_cancel₀ _ hd]
        rfl
  simp_rw [h1]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, F.sum_w, F.defect_weight]
  ring

variable [NeZero n]

/-- The pairwise input to the scalar comparison in dimension d. For parallel
pairs the weight is zero, so h may simply be chosen zero. No scalar comparison
or bound on the mean is included here. -/
def InterpolationEstimate (c C : ℝ) : Prop :=
  ∀ x : ℝ, 0 < x →
    ∃ h : Fin n → Fin n → ℝ → ℝ → ℝ,
      |F.tail x - (1 - (1 - exp (-x)) ^ d)| ≤
        ∑ i, ∑ j, F.w i * F.w j * flux x (F.corr i j) (h i j) ∧
      ∀ i j, LocalBound d x (F.corr i j) (C * exp (-c * m d x))
        (F.defect i + F.defect j) (h i j)

/-- Sharp form before the integrable envelope is inserted. -/
theorem sharp_of_interpolation (hd : 2 ≤ d) (hL : 2 ≤ log d)
    {c C : ℝ} (hC : 0 ≤ C) (h : F.InterpolationEstimate c C) :
    ∀ x, 0 < x → |F.tail x - (1 - (1 - exp (-x)) ^ d)| ≤
      C * scalarConst * F.D * (m d x * (1 + m d x)^2 * exp (-c * m d x) * delta d x) := by
  have : NeZero d := ⟨by omega⟩
  intro x hx
  obtain ⟨f, hf, hh⟩ := h x hx
  let M := C * exp (-c * m d x)
  have hM : 0 ≤ M := mul_nonneg hC (exp_pos _).le
  let K := pairConst * M * scale d x
  refine hf.trans ?_
  calc
    _ ≤ K * (∑ i, ∑ j, F.w i * F.w j * rowCost d (F.corr i j) (F.defect i + F.defect j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [mul_left_comm K]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (F.pos i).le (F.pos j).le)
      exact combined hd hL hx (sqrt_nonneg _) (F.corr_le_one i j) hM
        (add_nonneg (F.defect_nonneg i) (F.defect_nonneg j))
        (by linarith [F.defect_le_one i, F.defect_le_one j]) (hh i j)
    _ = C * scalarConst * F.D *
        (m d x * (1 + m d x)^2 * exp (-c * m d x) * delta d x) := by
      rw [F.summed_row_cost]
      unfold K scale M scalarConst m
      ring

theorem scalar_of_interpolation (hd : 2 ≤ d) (hL : 2 ≤ log d)
    {c C : ℝ} (hC : 0 ≤ C) (h : F.InterpolationEstimate c C) :
    F.ScalarEstimate c (C * scalarConst) := by
  have : NeZero d := ⟨by omega⟩
  intro x hx
  refine (F.sharp_of_interpolation hd hL hC h x hx).trans ?_
  simp only [integrand, pow_zero, mul_one]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg hC scalarConst_pos.le) F.D_nonneg)
  apply mul_le_mul_of_nonneg_right _ (delta_nonneg hd hx.le)
  exact le_mul_of_one_le_right (by unfold m; positivity)
    (le_add_of_nonneg_right (by positivity))

end C1.Frame
