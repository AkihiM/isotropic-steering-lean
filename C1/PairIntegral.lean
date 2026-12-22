import C1.PairPhases

/-! The full expectation in (tie). Both phases are uniform and
independent. Squared radius has the uniform law on [L+W,L+W+1]. -/
noncomputable section
open MeasureTheory Matrix Real

namespace C1.Tie
lemma paired_integral {f : ℝ → ℝ} (hf : Continuous f) {a u : ℝ}
    (hu : ∀ r ∈ Set.Icc a (a+1/2), u ≤ (f r + f (r+1/2))/2) :
    u ≤ ∫ r in a..a+1, f r := by
  have hh : Continuous (fun r => f (r+1/2)) := hf.comp (continuous_id.add continuous_const)
  have hh' : Continuous (fun r => (f r + f (r+1/2))/2) := (hf.add hh).div_const _
  have h := intervalIntegral.integral_mono_on (show a ≤ a+1/2 by linarith)
    (intervalIntegrable_const (μ := volume)) (hh'.intervalIntegrable _ _) hu
  rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_div,
    intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hh.intervalIntegrable _ _),
    intervalIntegral.integral_comp_add_right f,
    intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _), show a + 1/2 + 1/2 = a + 1 by ring] at h
  linarith only [h]
end C1.Tie

namespace C1.Frame
open Tie
variable {d n : ℕ} [NeZero d] (F : Frame d n) (B : Fin n → Mat d)

def phaseScore (i j : Fin n) (a b : ℂ) :=
  shifted (pairA B i j) (F.pairQ i j) (a • F.v i + b • F.v j)

def radiusScore (i j : Fin n) (r : ℝ) :=
  angles (F.phaseScore B i j) (Real.sqrt r)

def tieMean (i j : Fin n) (W : ℝ) :=
  ∫ r in Real.log d + W..Real.log d + W + 1, F.radiusScore B i j r

lemma continuous_phaseScore (hB : F.Centered B) (i j : Fin n) :
    Continuous (F.phaseScore B i j).uncurry := by
  have hA : (pairA B i j).IsHermitian := (hB.1 i).sub (hB.1 j)
  exact (continuous_shifted _ _ hA (F.pairQ_star i j)).comp
    (show Continuous (fun p : ℂ × ℂ => p.1 • F.v i + p.2 • F.v j) by fun_prop)

lemma continuous_signRadius (hB : F.Centered B) (i j : Fin n) :
    Continuous (F.signRadius B i j).uncurry := by
  have hA : (pairA B i j).IsHermitian := (hB.1 i).sub (hB.1 j)
  have hc := continuous_shifted _ _ hA (F.pairQ_star i j)
  change Continuous (fun p : ℂ × ℂ => F.signRadius B i j p.1 p.2)
  unfold signRadius signMean evenMean
  fun_prop

lemma continuous_radiusScore (hB : F.Centered B) (i j : Fin n) :
    Continuous (F.radiusScore B i j) :=
  (continuous_angles (F.continuous_phaseScore B hB i j)).comp Real.continuous_sqrt

lemma signRadius_mean (hB : F.Centered B) (i j : Fin n) (r : ℝ) :
    angles (F.signRadius B i j) (Real.sqrt r) = F.radiusScore B i j r := by
  have hA : (pairA B i j).IsHermitian := (hB.1 i).sub (hB.1 j)
  exact signs_cancel (continuous_shifted _ _ hA (F.pairQ_star i j))
    (F.v i) (F.v j) (Real.sqrt_nonneg r)

/-- §4 (tie). The constant `Tie.coefficient` is positive and independent of
the dimension, the frame and the auxiliary cutoff W. -/
theorem tie (hB : F.Centered B) {i j : Fin n} {τ W : ℝ}
    (h : F.correlation i j ≤ τ) (ht : τ < 1) (hL : 1 ≤ Real.log d) (hW : 0 ≤ W) :
    F.pairM B i j / (4 * coefficient * (1 + W)) -
      8 * Real.log d * (F.pairE B i j + τ * F.pairU B i j) ≤ F.tieMean B i j W := by
  apply paired_integral (F.continuous_radiusScore B hB i j)
  intro r hr
  have h₁ : Real.log d ≤ r := (le_add_of_nonneg_right hW).trans hr.1
  have h₂ : r ≤ Real.log d + W + 1 := by linarith only [hr.2]
  let C := F.pairM B i j / (4 * coefficient * (1 + W)) -
    8 * Real.log d * (F.pairE B i j + τ * F.pairU B i j)
  have hc := F.continuous_signRadius B hB i j
  have hm : 2 * C - F.radiusScore B i j (r+1/2) ≤ F.radiusScore B i j r := by
    rw [← F.signRadius_mean B hB i j r]
    apply angles_const_le hc (Real.sqrt_nonneg _)
    intro a b ha hb
    suffices 2 * C - F.signRadius B i j a b ≤ F.radiusScore B i j (r+1/2) by
      linarith only [this]
    rw [← F.signRadius_mean B hB i j]
    apply angles_const_le hc (Real.sqrt_nonneg _)
    intro a' b' ha' hb'
    have hr₀ : 0 ≤ r := by linarith only [hL,h₁]
    have hr₁ : 0 ≤ r + 1/2 := by linarith only [hr₀]
    have hh := F.tie_two_radii B hB h ht hL hW h₁ h₂
      (ha ▸ Real.sq_sqrt hr₀ : ‖a‖ ^ 2 = r) (hb ▸ Real.sq_sqrt hr₀ : ‖b‖ ^ 2 = r)
      (ha' ▸ Real.sq_sqrt hr₁ : ‖a'‖ ^ 2 = r+1/2) (hb' ▸ Real.sq_sqrt hr₁ : ‖b'‖ ^ 2 = r+1/2)
    unfold C
    linarith only [hh]
  unfold C at hm
  linarith only [hm]
end C1.Frame
