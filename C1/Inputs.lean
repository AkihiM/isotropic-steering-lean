import C1.Windows
import C1.RadiusJoin
import C1.ErrorIntegralLaw
import C1.WinnerPinned
import C1.TwoCopies

/-! Uniform estimates used as inputs to the stability and steering implications.
Each predicate uses the actual Gaussian and finite sampling laws. -/
noncomputable section
open Filter Real
namespace C1

def UniformBoundary : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ (n : ℕ) [NeZero n] (F : Frame d n), F.BoundaryFormula

def UniformResidual : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ᶠ d : ℕ in atTop, ∀ (n : ℕ) [NeZero n]
    (F : Frame d n), F.ResidualSmall c C

def UniformTests : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ᶠ d : ℕ in atTop, ∀ (n : ℕ) [NeZero n]
    (F : Frame d n), F.RestoredScalar c C ∧ F.RestoredMoment c C ∧
    ∀ (A : Fin n → Mat d), F.Centered A → F.FlipEstimate A c C

def UniformPinned : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ᶠ d : ℕ in atTop, ∀ (n : ℕ) [NeZero n]
    (F : Frame d n) (A : Fin n → Mat d), F.Centered A → F.PinnedEstimate A c C

lemma log_large : ∀ᶠ d : ℕ in atTop, 2 ≤ log d :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2)

theorem uniform_scalar (hb : UniformBoundary) (hr : UniformResidual) : UniformScalar := by
  obtain ⟨c,C,hc,hC,hr⟩ := hr
  have := ErrorIntegral.scalarConst_pos
  refine ⟨c, 48*C*ErrorIntegral.scalarConst,hc,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 2,log_large,hb,hr] with d hd hL hb hr n hn F
  exact F.scalar_of_boundary hd hL hC (hb n F) (hr n F)

theorem uniform_pinned (ht : UniformTests) : UniformPinned := by
  obtain ⟨c,C,hc,hC,ht⟩ := ht
  refine ⟨c,30*C,hc,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 2,log_large,ht] with d hd hL ht n hn F A hA
  obtain ⟨hs,hm,hf⟩ := ht n F
  exact F.pinned_of_tests A hd (by linarith) hA hC (hf A hA) hs hm

theorem error_of_pinned (hx : UniformScalar) (hy : UniformPinned) : UniformError := by
  obtain ⟨c,C,hc,hC,scalar⟩ := hx
  obtain ⟨q,Q,hq,hQ,radius⟩ := hy
  have h1 := ErrorIntegral.coeff_pos hc 2 0
  have h2 := ErrorIntegral.coeff_pos hq 4 1
  refine ⟨4*C*ErrorIntegral.coeff c 2 0 + 8*Q*ErrorIntegral.coeff q 4 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 2, scalar, radius] with d hd hs hr n hn F B hB
  have : NeZero d := ⟨by omega⟩
  have hl : 0 < log d := log_pos (by exact_mod_cast show 1 < d by omega)
  have hD : C * F.D ≤ C * (F.D + F.R B) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (F.R_nonneg B)) hC
  have hX := (F.scalar_error hd hc hC (hs n F)).trans
    (mul_le_mul_of_nonneg_right hD (by positivity))
  have hY := F.pinned_error B hd hB hq hQ (hr n F B hB)
  exact (add_le_add hX hY).trans_eq (by ring)

/-- Modular implication. All inputs are proved in the project. -/
theorem from_estimates (hs : UniformSmall) (hp : UniformPairs)
    (hb : UniformBoundary) (hr : UniformResidual) (ht : UniformTests) :
    GaussianStability ∧ SteeringThreshold := by
  have g := gain_reduction (uniform_winners_of_small hs) hp windows
  have e := error_of_pinned (uniform_scalar hb hr) (uniform_pinned ht)
  have s := stability_of_gain_error g e
  exact ⟨s,threshold_of_stability s⟩

end C1
