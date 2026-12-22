import C1.Inputs
import C1.PairUniform
import C1.WinnerSmall

/-! The gain inequality, with no analytic hypotheses. -/
noncomputable section
namespace C1

theorem gain : UniformGain := gain_reduction uniform_winners Frame.uniform_pairs windows

theorem of_errors (hb : UniformBoundary) (hr : UniformResidual) (ht : UniformTests) :
    GaussianStability ∧ SteeringThreshold := by
  have e := error_of_pinned (uniform_scalar hb hr) (uniform_pinned ht)
  have s := stability_of_gain_error gain e
  exact ⟨s,threshold_of_stability s⟩

end C1
