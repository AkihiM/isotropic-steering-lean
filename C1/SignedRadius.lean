import C1.RadiusRotation
import C1.Main

/-! The signed law and the expansion at each positive squared radius. -/
noncomputable section
open MeasureTheory Matrix Real Set Filter
namespace C1
open ErrorIntegral
namespace Frame
variable {d n : ℕ} [NeZero n] (F : Frame d n) (B : Fin n → Mat d)

lemma signed_pinned (i : Fin n) {s : Set ℝ} (hs : MeasurableSet s) :
    F.signedRadius B i s =
      ∫ z : ℂ, s.indicator (fun _ => F.pinnedY B i z) (‖z‖^2) ∂gaussianLine := by
  let u (g : Vec d) := s.indicator (fun _ => quad (B i) g) (F.X g i)
  have hu : Integrable u (gaussian d) := by
    have hm : Measurable (fun g => F.X g i) := by unfold X dotProduct; fun_prop
    refine ((integrable_quad (B i)).indicator (hm hs)).congr (.of_forall fun g => ?_)
    by_cases hg : F.X g i ∈ s
    · rw [Set.indicator_of_mem (show g ∈ (fun t => F.X t i) ⁻¹' s from hg)]
      exact (Set.indicator_of_mem hg (fun _ => quad (B i) g)).symm
    · rw [Set.indicator_of_notMem (show g ∉ (fun t => F.X t i) ⁻¹' s from hg)]
      exact (Set.indicator_of_notMem hg (fun _ => quad (B i) g)).symm
  unfold signedRadius
  rw [F.pinned_mean i (F.onWin_integrable i hu)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  by_cases hz : ‖z‖^2 ∈ s
  · simp only [pinnedY,pinnedMean,sampleMean,u,onWin,F.X_pin,Set.indicator_of_mem hz]
  · simp [pinnedMean,sampleMean,u,onWin,F.X_pin,hz]

theorem radius_of_pinned [NeZero d] {c C : ℝ} (h : F.PinnedEstimate B c C) :
    F.RadiusEstimate B c C := by
  intro i
  let Y (x : ℝ) := F.pinnedY B i (↑(√x))
  have hm : Measurable Y :=
    (F.measurable_pinnedY B i).comp (by fun_prop : Measurable fun x : ℝ => (↑(√x) : ℂ))
  have hr (z : ℂ) : Y (‖z‖^2) = F.pinnedY B i z := F.radial_pinned B i z
  refine ⟨fun x => exp (-x) * Y x, ?_, ?_, ?_⟩
  · rw [← gaussianLine_radial_int hm]
    simp_rw [hr]
    exact F.pinnedY_integrable B i
  · intro s hs
    rw [F.signed_pinned B i hs,← Measure.restrict_restrict hs,← integral_indicator hs]
    refine Eq.trans ?_ ((integral_gaussian_radius (hm.indicator hs)).trans ?_)
    · refine integral_congr_ae (.of_forall fun z => ?_)
      by_cases hz : ‖z‖^2 ∈ s <;> simp [hz,hr]
    · refine integral_congr_ae (.of_forall fun x => ?_)
      by_cases hx : x ∈ s <;> simp [hx]
  · intro x hx
    have he : ‖(↑(√x) : ℂ)‖^2 = x := by
      rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hx.le]
    have hp := h i (↑(√x)) (he.symm ▸ hx)
    rw [he] at hp
    have hw : F.w i = d * F.p i := by
      rw [p,mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne d)]
    rw [show m d x * (F.p i * F.leading B i x) =
      exp (-x) * (F.w i * F.leading B i x) by rw [hw]; unfold m; ring,
      ← mul_sub, abs_mul, abs_of_pos (exp_pos _)]
    exact (mul_le_mul_of_nonneg_left hp (exp_pos (-x)).le).trans_eq
      (by unfold integrand envelope m; ring)

end Frame

theorem radius : UniformRadius := by
  obtain ⟨c,C,hc,hC,h⟩ := uniform_pinned tests
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [eventually_gt_atTop 0,h] with d hd ht n hn F B hB
  have : NeZero d := ⟨hd.ne'⟩
  exact F.radius_of_pinned B (ht n F B hB)

end C1
