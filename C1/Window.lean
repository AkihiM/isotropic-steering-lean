import C1.ProjectionLaw
import C1.Far

/-! Conditional sample averages and integration over a window of unit width.
The estimates for the angular and residual variables enter before this step. -/
noncomputable section
open MeasureTheory Real Set
namespace C1
variable {d n : ℕ}

def band (x : ℝ) := {z : ℂ | x < ‖z‖^2 ∧ ‖z‖^2 ≤ x + 1}
lemma band_measurable (x : ℝ) : MeasurableSet (band x) := by unfold band; measurability
def bandFactor (B : ℝ) := exp (-B) - exp (-(B+1))
lemma bandFactor_pos (B : ℝ) : 0 < bandFactor B :=
  sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))

theorem band_mass [NeZero d] {B : ℝ} (hB : 0 ≤ B) :
    gaussianLine.real (band (log d + B)) = bandFactor B / d := by
  let x := log d + B
  have hd : (0:ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hx : 0 ≤ x := add_nonneg (Real.log_nonneg (by exact_mod_cast NeZero.pos d)) hB
  have he : band x = {z : ℂ | x < ‖z‖^2} \ {z : ℂ | x+1 < ‖z‖^2} := by
    ext; simp [band]
  have h (t : ℝ) (ht : 0 ≤ t) : gaussianLine.real {z : ℂ | t < ‖z‖^2} = exp (-t) := by
    rw [Measure.real, gaussianLine_tail ht, ENNReal.toReal_ofReal (exp_pos _).le]
  have hh : {z : ℂ | x+1 < ‖z‖^2} ⊆ {z : ℂ | x < ‖z‖^2} :=
    fun z hz => lt_trans (by linarith : x < x+1) hz
  rw [he, measureReal_sdiff hh (by measurability), h _ hx, h _ (by linarith), bandFactor]
  unfold x
  rw [add_assoc, neg_add, neg_add, exp_add, exp_add, exp_neg (log _), exp_log hd]
  ring

theorem integrate_window [NeZero d] {B L : ℝ} (hB : 0 ≤ B) {f : ℂ → ℝ}
    (hf : Integrable f gaussianLine) (hn : ∀ z, 0 ≤ f z)
    (hl : ∀ z, log d + B < ‖z‖^2 → ‖z‖^2 ≤ log d + B + 1 → L ≤ f z) :
    bandFactor B / d * L ≤ ∫ z, f z ∂gaussianLine := by
  rw [← band_mass hB, ← smul_eq_mul, ← setIntegral_const]
  exact (setIntegral_mono_on (integrableOn_const) hf.integrableOn (band_measurable _)
    (fun z hz => hl z hz.1 hz.2)).trans (setIntegral_le_integral hf (ae_of_all _ hn))

lemma integrate_pin {v : Vec d} (hv : mass v = 1) {f : Vec d → ℝ}
    (hf : Integrable f (gaussian d)) :
    Integrable (fun z => ∫ g, f (pin v z g) ∂gaussian d) gaussianLine :=
  ((gaussian_pin v hv).integrable_comp_of_integrable hf).integral_prod_left

namespace Frame
variable (F : Frame d n)
def pinnedMean (i : Fin n) (f : Sets n → Vec d → ℝ) (z : ℂ) :=
  F.sampleMean fun S g => f S (pin (F.v i) z g)

lemma pinned_integrable (i : Fin n) {f : Sets n → Vec d → ℝ}
    (hf : ∀ S, Integrable (f S) (gaussian d)) :
    Integrable (F.pinnedMean i f) gaussianLine := by
  unfold pinnedMean sampleMean
  exact integrable_finsetSum _ fun S _ =>
    (integrate_pin (F.norm_one i) (hf S)).const_mul (Volume.prob F.v F.w S)

theorem pinned_mean (i : Fin n) {f : Sets n → Vec d → ℝ}
    (hf : ∀ S, Integrable (f S) (gaussian d)) :
    F.sampleMean f = ∫ z, F.pinnedMean i f z ∂gaussianLine := by
  unfold pinnedMean sampleMean
  rw [integral_finsetSum _ (fun S _ =>
    (integrate_pin (F.norm_one i) (hf S)).const_mul _)]
  apply Finset.sum_congr rfl
  intro S _
  rw [integral_const_mul, integral_pin (F.norm_one i) (hf S)]

variable [NeZero n]
def pinnedGap (i : Fin n) (z : ℂ) :=
  ∑ S, Volume.prob F.v F.w S * F.pinnedMean i (F.gapAt i S) z

lemma pinnedGap_nonneg (i : Fin n) (z : ℂ) : 0 ≤ F.pinnedGap i z := by
  unfold pinnedGap pinnedMean sampleMean
  refine Finset.sum_nonneg fun S _ => mul_nonneg (Volume.prob_nonneg _ _ F.pos S)
    (Finset.sum_nonneg fun T _ => mul_nonneg (Volume.prob_nonneg _ _ F.pos T)
      (integral_nonneg fun g => ?_))
  dsimp only [gapAt, spread, Pi.zero_apply]
  split_ifs <;> simp

theorem gap_from_pinned [NeZero d] {K B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i (z : ℂ), log d + B + 1 ≤ ‖z‖^2 → ‖z‖^2 ≤ log d + B + 2 →
      F.w i * F.misses K i / 2 ≤ F.pinnedGap i z) :
    F.FarEstimate K (bandFactor (B+1) / 2) := by
  intro i
  have hi (S) := (F.pinned_integrable i (F.integrable_gap i S)).const_mul (Volume.prob F.v F.w S)
  have he : F.twoMean (F.gapAt i) = ∫ z, F.pinnedGap i z ∂gaussianLine := by
    unfold pinnedGap twoMean
    rw [integral_finsetSum _ fun S _ => hi S]
    apply Finset.sum_congr rfl
    intro S _
    rw [integral_const_mul, F.pinned_mean i (F.integrable_gap i S)]
  rw [he, p]
  have hint : Integrable (F.pinnedGap i) gaussianLine := integrable_finsetSum _ fun S _ => hi S
  refine le_trans (le_of_eq ?_) (integrate_window (d := d) (B := B+1) (by linarith)
    hint (F.pinnedGap_nonneg i) (L := F.w i * F.misses K i / 2) ?_)
  · ring
  · intro z hl hu
    exact h i z (by linarith) (by linarith)

theorem near_from_pinned [NeZero d] (A : Fin n → Mat d) {K B a C : ℝ} (hB : 0 ≤ B)
    (h : ∀ i j, F.distance i j ≤ K → ∀ z : ℂ, log d+B < ‖z‖^2 → ‖z‖^2 ≤ log d+B+1 →
      F.w i * (a*√(F.distance i j) - C*(F.size A i + F.size A j)) ≤
        F.pinnedMean i (F.switch A i j) z) :
    F.NearEstimate A K (bandFactor B * a) (bandFactor B * C) := by
  intro i j hij
  unfold switchMean
  rw [F.pinned_mean i (F.integrable_switch A i j)] -- expose the radial law
  have hn (z) : 0 ≤ F.pinnedMean i (F.switch A i j) z := by
    unfold pinnedMean sampleMean
    refine Finset.sum_nonneg fun S _ => mul_nonneg (Volume.prob_nonneg _ _ F.pos S)
      (integral_nonneg fun g => ?_)
    dsimp only [switch, Pi.zero_apply]; split <;> first | exact le_max_right _ _ | exact le_rfl
  refine le_trans (le_of_eq ?_) (integrate_window hB
    (F.pinned_integrable i (F.integrable_switch A i j)) hn (h i j hij))
  unfold p
  ring

end Frame
end C1
