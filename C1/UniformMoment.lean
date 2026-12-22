import C1.MomentEstimate
import C1.Gain
import C1.SmallFlip
import C1.ErrorIntegralBoundary

/-! Uniform constants through two successive compressions. -/
noncomputable section
open Filter MeasureTheory Real
namespace C1
open ErrorIntegral

theorem uniform_boundary : UniformBoundary := by
  filter_upwards [eventually_gt_atTop 0] with d hd n hn F
  exact F.boundary_formula hd

def UniformMomentFormula : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ (n : ℕ) [NeZero n] (F : Frame d n), F.MomentFormula

def UniformMoment : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ᶠ d : ℕ in atTop,
    ∀ (n : ℕ) [NeZero n] (F : Frame d n), F.MomentEstimate c C

lemma Frame.flipSmall_mono {d n : ℕ} [NeZero n] (F : Frame d n) {c b C : ℝ}
    (h : F.FlipSmall c C) (hC : 0 ≤ C) (hb : b ≤ c) : F.FlipSmall b C := by
  intro i j hij z hz a
  refine (h i j hij z hz a).trans (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hC) _)
  exact mul_le_mul_of_nonneg_right (neg_le_neg hb) (by unfold m; positivity)

lemma later_succ {p : ℕ → Prop} (h : ∀ᶠ d : ℕ in atTop, p d) :
    ∀ᶠ d : ℕ in atTop, p (d-1) := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (k+1)] with d hd using hk _ (by omega)

theorem uniform_moment (hx : UniformScalar) (hi : UniformMomentFormula) : UniformMoment := by
  obtain ⟨c,C,hc,hC,h⟩ := hx
  obtain ⟨b,B,hb,hB,hf⟩ := uniform_flip_small
  let u := min (c/2) b
  have hu : 0 < u := by unfold u; positivity
  have hv := faceCoeff_nn hB.le (by positivity : 0 ≤ 4*C)
  have hw := momentLoss_pos (half_pos hu)
  refine ⟨u/2,2*faceCoeff B (4*C)*momentLoss (u/2),half_pos hu,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 3,log_large,hi,hf,later_succ h] with d hd hL hi hf hs n hn F
  cases d with
  | zero => omega
  | succ d =>
    have hσ : F.RestoredScalar u (4*C) :=
      F.restore_scalar (by omega) hu.le (by linarith [show u ≤ c/2 from min_le_left _ _]) hC hs
    exact F.moment_estimate (by omega) hL (hi n F) (half_pos hu) (by linarith : 2*(u/2) ≤ u)
      hB (by positivity) (F.flipSmall_mono (hf n F) hB.le (min_le_right _ _)) hσ
end C1
