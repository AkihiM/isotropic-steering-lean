import C1.FaceSum
import C1.Restoration

/-! A centered truncated moment. The conditional disk changes in this
argument use the same small-maximum input as the quadratic score. -/
noncomputable section
open Real MeasureTheory Matrix
namespace C1
open ErrorIntegral

def momentLoss (b : ℝ) := cap 1 (1/2) * cap 1 b

lemma momentLoss_pos {b : ℝ} (hb : 0 < b) : 0 < momentLoss b :=
  mul_pos (cap_pos _ (by norm_num)) (cap_pos _ hb)

lemma exp_loss {c b x : ℝ} (hb : 0 < b) (hh : 2*b ≤ c) (hx : 0 ≤ x) (d : ℕ) :
    exp (-x)*(1+x)*√(d:ℝ)*exp (-c*m d x) ≤ momentLoss b * exp (-b*m d x) := by
  let t := m d x
  have ht : 0 ≤ t := by unfold t m; positivity
  have h1 : (1+x)*exp (-(1/2)*x) ≤ cap 1 (1/2) := by
    simpa only [pow_one] using poly_exp 1 (by norm_num : (0:ℝ)<1/2) hx
  have h2 : √t * exp (-b*t) ≤ cap 1 b := by
    have hv : √t ≤ 1+t := by nlinarith [Real.sq_sqrt ht, sq_nonneg (√t-1)]
    simpa only [pow_one] using (show √t * exp (-b*t) ≤ (1+t)^1 * exp (-b*t) by
      rw [pow_one]; exact mul_le_mul_of_nonneg_right hv (exp_pos _).le).trans (poly_exp 1 hb ht)
  have he : √t = √(d:ℝ)*exp (-(1/2)*x) := by
    rw [show t = (d:ℝ)*exp (-x) from rfl,Real.sqrt_mul (Nat.cast_nonneg _),
      show exp (-x) = exp (-(1/2)*x)^2 by rw [sq,← exp_add]; congr 1; ring,
      sqrt_sq (exp_pos _).le]
  have h3 := mul_le_mul h1 h2 (by positivity) (cap_pos _ (by norm_num)).le
  have hc : exp (-c*t) ≤ exp (-b*t)*exp (-b*t) := by
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hh ht])
  refine (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ exp (-x)*(1+x)*√(d:ℝ))).trans ?_
  rw [he] at h3
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h3 (exp_pos (-b*t)).le)
  rw [show exp (-x) = exp (-(1/2)*x)*exp (-(1/2)*x) by rw [← exp_add]; congr 1; ring]
  ring

lemma Frame.moment_estimate {d n : ℕ} [NeZero n] (F : Frame d n)
    (hd : 2 ≤ d) (hL : 2 ≤ log d) (hm : F.MomentFormula)
    {b c C K : ℝ} (hb : 0 < b) (hh : 2*b ≤ c) (hC : 0 < C) (hK : 0 ≤ K)
    (h : F.FlipSmall c C) (hs' : F.RestoredScalar c K) :
    F.MomentEstimate b (2*faceCoeff C K * momentLoss b) := by
  have : NeZero d := ⟨by omega⟩
  intro x hx T ht
  refine (F.moment_sum hd hL hm hC hK h hs' T ht hx).trans ?_
  let M := 2*faceCoeff C K * hs T * √F.D * (1+m d x)^4 *
    (1+(1+x)/√(d:ℝ)) * delta d x
  have hp : 0 ≤ M := by
    have := faceCoeff_nn hC.le hK
    have := hs_nn T
    have := delta_nonneg hd hx.le
    unfold M m; positivity
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left (exp_loss hb hh hx.le d)
    hp).trans_eq ?_)
  · unfold M core; ring
  · unfold M core; ring

end C1
