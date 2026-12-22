import C1

/-! Check the final types and trace all project declarations to their axioms. -/
open C1

example : GaussianStability := gaussian_stability
example : SteeringThreshold := steering_threshold
example : GaussianStability ∧ SteeringThreshold := paper

example : ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ (n : ℕ) [NeZero n]
    (F : Frame d n) (B : Fin n → Mat d), F.Centered B →
      H d + c * (F.D + F.R B) ≤ F.value B ∧
      (F.value B = H d ↔ F.Split ∧ ∀ i, B i = 0) := gaussian_stability

open MeasureTheory Matrix in
example : ∃ d₀ : ℕ, ∀ d ≥ d₀, ∃ σ : Measure (Sphere d), Uniform σ ∧
    ∀ η : ℝ, 0 ≤ η → η ≤ 1 →
      (HasLHS d η ↔ η ≤ (H d - 1) / ((d : ℝ) - 1)) ∧
      (η ≤ (H d - 1) / ((d : ℝ) - 1) →
        Simulates σ (fun ψ => (proj ψ.val)ᵀ) η) := steering_threshold

example : GaussianStability ∧ SteeringThreshold :=
  reduction uniform_winners Frame.uniform_pairs windows scalar radius

#print axioms C1.paper
#print axioms C1.isotropic_steering
#print axioms C1.Parent.haar_entry
#print axioms C1.Parent.postprocessing
#print axioms C1.Frame.small_maximum_law
#print axioms C1.Frame.integrable_small_maximum
#print axioms C1.BL.gaussian_tight
#print axioms C1.BL.gaussian_integrable
#print axioms C1.radius
#print axioms C1.Frame.radius_of_pinned
#print axioms C1.Frame.compression_bound
#print axioms C1.Frame.drop_matrix_center
#print axioms C1.Frame.drop_scalar_center
#print axioms C1.Control.both_conditions_needed
#print axioms C1.Control.mixed_defect
#print axioms C1.gaussian_stability
#print axioms C1.steering_threshold
#print axioms C1.activation
#print axioms C1.steering_activation
#print axioms C1.gain
#print axioms C1.error
#print axioms C1.tests
#print axioms C1.moment
#print axioms C1.scalar
#print axioms C1.scalar_lemma
#print axioms C1.Frame.scalar_exact
#print axioms C1.uniform_boundary
#print axioms C1.Frame.boundary_formula
#print axioms C1.uniform_small
#print axioms C1.uniform_residual
#print axioms C1.uniform_moment_formula
#print axioms C1.Frame.moment_formula
#print axioms C1.uniform_flip_small
#print axioms C1.Frame.uniform_pairs
#print axioms C1.Frame.lower_moment
#print axioms C1.Frame.split_basis
#print axioms C1.gaussian_duplicate_control
#print axioms C1.gaussian_qubit_control
#print axioms C1.basis_qubit_control
#print axioms C1.TwoCopies.finite_obstruction
#print axioms C1.TwoCopies.state_isotropic

example : UniformWinners → UniformPairs → UniformWindows → UniformScalar → UniformRadius →
    GaussianStability ∧ SteeringThreshold := reduction
example : GaussianStability → SteeringThreshold := threshold_of_stability
example {d : ℕ} (hd : 2 ≤ d) {η : ℝ} (h : HasLHS d η) : η ≤ threshold d :=
  Necessity.necessary hd h

example : UniformSmall → UniformPairs → UniformBoundary → UniformResidual → UniformTests →
    GaussianStability ∧ SteeringThreshold := from_estimates

#print axioms C1.from_estimates
#print axioms C1.windows
#print axioms C1.uniform_fourth
#print axioms C1.pin_mean_variance
#print axioms C1.Tie.affine_fourth
#print axioms C1.uniform_winners_of_small
#print axioms C1.Frame.tie
#print axioms C1.Frame.scalar_of_boundary
#print axioms C1.Frame.compression
#print axioms C1.Frame.pinned_of_tests
#print axioms C1.Frame.pinned_error
#print axioms C1.Frame.pin_twice_rms
#print axioms C1.Frame.charge_integral
#print axioms C1.Frame.flip_row
#print axioms C1.ErrorIntegral.band_integral
#print axioms C1.reduction
#print axioms C1.Necessity.necessary
#print axioms C1.threshold_of_stability
#print axioms C1.Frame.split_value
#print axioms C1.Frame.D_zero
#print axioms C1.Frame.R_zero
#print axioms C1.qubit_obstruction
#print axioms C1.TwoCopies.activation
#print axioms C1.TwoCopies.unbounded_finite_violation
#print axioms C1.TwoCopies.critical_violation
#print axioms C1.TwoCopies.ratio_asymptotics
#print axioms C1.TwoCopies.finite_witness
#print axioms C1.TwoCopies.conditional_isotropic
#print axioms C1.ErrorIntegral.estimate
#print axioms C1.gaussian_max_mean
#print axioms C1.Volume.inclusion
#print axioms C1.Frame.equality_iff
#print axioms C1.sufficiency

open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut modules : Nat := 0
  let mut constants : Nat := 0
  let mut proofs : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`C1).isPrefixOf mod then
      modules := modules + 1
      for name in data.constNames do
        constants := constants + 1
        let some info := env.find? name | throwError "missing constant {name}"
        if info.isTheorem then proofs := proofs + 1
        for a in ← collectAxioms name do
          unless #[`propext, `Classical.choice, `Quot.sound].contains a do
            throwError "unapproved dependency {a} of {name} in {mod}"
  if proofs == 0 then throwError "no project theorems found"
  logInfo m!"Project audit passed, modules={modules}, declarations={constants}, theorem_constants={proofs}"

