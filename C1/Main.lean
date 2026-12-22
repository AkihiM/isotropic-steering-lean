import C1.UniformTests
import C1.MomentIBP
import C1.TwoCopiesSteering

/-! Unconditional statements. See C1.Statements for the two propositions. -/
noncomputable section
open Filter
open scoped ComplexOrder
namespace C1

theorem uniform_moment_formula : UniformMomentFormula :=
  .of_forall fun _ _ _ F => F.moment_formula

theorem moment : UniformMoment := uniform_moment scalar uniform_moment_formula

theorem tests : UniformTests := uniform_tests scalar moment

theorem error : UniformError := error_of_pinned scalar (uniform_pinned tests)

/-- Theorem 2, including both directions of the equality characterization. -/
theorem gaussian_stability : GaussianStability := stability_of_gain_error gain error

/-- Theorem 1, with a single uniform parent even at the endpoint. -/
theorem steering_threshold : SteeringThreshold := threshold_of_stability gaussian_stability

theorem paper : GaussianStability ∧ SteeringThreshold :=
  ⟨gaussian_stability, steering_threshold⟩

open TwoCopies in
/-- Section 2. For each fixed factor, all sufficiently large dimensions
have a finite two-copy violation while the single copy has a common LHS model. -/
theorem activation (b : ℝ) (hb : 0 ≤ b) :
    ∀ᶠ n : ℕ in atTop, ∃ _ : NeZero n,
      HasLHS n (threshold n) ∧ (square (critical n)).PosSemidef ∧
      (square (critical n)).trace = 1 ∧ Violates (square (critical n)) b :=
  TwoCopies.activation steering_threshold b hb

open TwoCopies in
theorem steering_activation :
    ∀ᶠ n : ℕ in atTop, HasStateLHS (critical n) ∧ ¬ HasStateLHS (square (critical n)) ∧
      ∃ s, ¬ HasBasisLHS (square (critical n)) s :=
  TwoCopies.steering_activation steering_threshold

end C1
