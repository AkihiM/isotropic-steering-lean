import C1.PairPrize

/-! Two pointwise orientations are assembled before the angular and
radial integrals. This retains the absolute tie score of §4. -/
noncomputable section
open Matrix Real MeasureTheory Finset
namespace C1
namespace Tie

def coord (r θ : ℝ) : ℂ := circleMap 0 (√r) θ

lemma coord_sq {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖coord r θ‖ ^ 2 = r := by
  simp [coord,Real.sq_sqrt hr]

lemma coord_dist {L r t : ℝ} (hL : 0 ≤ L) (hr : L ≤ r) (ht : 0 ≤ t) (θ : ℝ) :
    √L * ‖coord (r+t) θ - coord r θ‖ ≤ t := by
  have h : √r ≤ √(r+t) := sqrt_le_sqrt (by linarith)
  have he : ‖coord (r+t) θ - coord r θ‖ = √(r+t) - √r := by
    simp only [coord,circleMap,zero_add,← sub_mul,← Complex.ofReal_sub,norm_mul,
      Complex.norm_exp_ofReal_mul_I,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr h),mul_one]
  rw [he]
  refine (mul_le_mul_of_nonneg_right ((sqrt_le_sqrt hr).trans
    (le_add_of_nonneg_left (sqrt_nonneg (r+t)))) (sub_nonneg.mpr h)).trans_eq ?_
  rw [← sq_sub_sq,Real.sq_sqrt (by linarith : 0 ≤ r+t),Real.sq_sqrt (hL.trans hr)]
  ring

lemma signed_comparison {σ q p : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    max (σ*q) 0 ≤ max (σ*p) 0 + |p-q| := by
  refine max_le ?_ (add_nonneg (le_max_right _ _) (abs_nonneg _))
  rcases hσ with rfl|rfl
  · linarith only [le_max_left (1*p) 0,neg_le_abs (p-q)]
  · linarith only [le_max_left (-1*p) 0,le_abs_self (p-q)]
end Tie

namespace Frame
open Tie
variable {d n : ℕ} [NeZero d] [NeZero n] (F : Frame d n) (B : Fin n → Mat d)

def pinPrize (i j : Fin n) (a b : ℂ) :=
  ∫ g, F.prize B i j (F.pairPinned i j a b g) ∂gaussian d

def idealSide (i j : Fin n) (a b : ℂ) (σ : ℝ) :=
  ∫ g, max (σ * F.idealDifference B i j a b g) 0 ∂gaussian d

lemma side_integral (hB : F.Centered B) {i j : Fin n} {W r t σ δ : ℝ}
    (h : F.Allowed (tau d) (commonCutoff d) i j)
    (hL : 8 ≤ log d) (hW : 0 ≤ W) (hWL : W+2 ≤ log d) (hr : log d + W < r) (ht : 0 < t)
    (hd : 0 < δ) (he : exclusionBound d W ≤ δ^2) {a b x y : ℂ}
    (hx : ‖x‖^2 ≤ log d+W+2) (hy : ‖y‖^2 ≤ log d+W+2)
    (hs : (σ = 1 ∧ ‖x‖^2 = r ∧ ‖y‖^2 = r+t) ∨ (σ = -1 ∧ ‖x‖^2 = r+t ∧ ‖y‖^2 = r))
    (hb : F.StripBounds B i j W t a b x y) :
    F.idealSide B i j a b σ ≤ F.pinPrize B i j x y + t +
      δ * F.stripCost B i j W + F.shiftCost B i j t := by
  have hc : F.correlation i j < 1 := h.1.trans_lt (((tau_small hL).2.1).trans_lt (by norm_num))
  let p := fun g => F.loss i j W (F.pairPinned i j x y g)
  let q := F.pinDifference B i j x y
  let z := F.idealDifference B i j a b
  have hp : Integrable p (gaussian d) := (F.loss_integral _ _ _ _ _).1
  have hp₀ (g) : 0 ≤ p g := (F.loss_bounds hc _ _).1
  have hp₁ (g) : p g ≤ 1 := (F.loss_bounds hc _ _).2
  have hm : (∫ g, p g * |q g| ∂gaussian d) ≤ δ * F.stripCost B i j W :=
    hb.2.fractional p hp hp₀ hp₁ hd ((F.loss_le hL hW hWL h hx hy).trans he)
  have hi : Integrable (fun g => p g * |q g|) (gaussian d) := by
    refine hb.2.int.abs.mono' (hp.aestronglyMeasurable.mul hb.2.int.abs.aestronglyMeasurable) ?_
    filter_upwards with g
    simp only [Real.norm_eq_abs,abs_mul,abs_abs,abs_of_nonneg (hp₀ g)]
    exact mul_le_of_le_one_left (abs_nonneg _) (hp₁ g)
  have hz : Integrable z (gaussian d) := shift_int (pairA B i j) _ ((hB.1 i).sub (hB.1 j))
    (F.pairQ_star i j) _
  have hu := F.pin_prize_int B hB i j x y
  have hv := hb.1.int.abs
  have hh (g) : max (σ * z g) 0 ≤
      F.prize B i j (F.pairPinned i j x y g) + t + p g * |q g| + |q g - z g| := by
    refine (signed_comparison (by rcases hs with hh|hh; exact .inl hh.1; exact .inr hh.1)).trans
      (add_le_add ?_ le_rfl)
    refine F.prize_side B hc hr ht ?_
    rw [(F.pairPinned_values hc x y g).1,(F.pairPinned_values hc x y g).2]
    exact hs
  have hl := integral_mono ((hz.const_mul σ).sup (integrable_zero _ _ _))
    (((hu.add (integrable_const t)).add hi).add hv) hh
  rw [integral_add' ((hu.add (integrable_const t)).add hi) hv,
    integral_add' (hu.add (integrable_const t)) hi,integral_add' hu (integrable_const t),
    integral_const,probReal_univ,one_smul] at hl
  refine hl.trans ?_
  exact add_le_add (add_le_add le_rfl hm) hb.1.abs_le

omit [NeZero d] [NeZero n] in
lemma ideal_sides (hB : F.Centered B) (i j : Fin n) (a b : ℂ) :
    F.phaseScore B i j a b = F.idealSide B i j a b 1 + F.idealSide B i j a b (-1) := by
  have hz : Integrable (F.idealDifference B i j a b) (gaussian d) :=
    shift_int (pairA B i j) _ ((hB.1 i).sub (hB.1 j)) (F.pairQ_star i j) _
  have hi (σ : ℝ) : Integrable (fun g => max (σ*F.idealDifference B i j a b g) 0) (gaussian d) :=
    (hz.const_mul σ).sup (integrable_zero _ _ _)
  unfold idealSide
  rw [← integral_add (hi _) (hi _)]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  change |F.idealDifference B i j a b g| = _
  dsimp only
  rw [one_mul,neg_one_mul]
  rcases le_total 0 (F.idealDifference B i j a b g) with h|h
  · rw [abs_of_nonneg h,max_eq_left h,max_eq_right (neg_nonpos.mpr h),add_zero]
  · rw [abs_of_nonpos h,max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_add]



def localCost (i j : Fin n) (W ε δ : ℝ) :=
  (2*δ) * F.stripCost B i j W + 896 * F.correlation i j * log d * F.pairU B i j +
    900*ε * F.pairU B i j

theorem local_lower (hB : F.Centered B) {i j : Fin n} {W r t ε δ : ℝ}
    (h : F.Allowed (tau d) (commonCutoff d) i j)
    (hL : 8 ≤ log d) (hW : 0 ≤ W) (hWL : W+2 ≤ log d)
    (hr : log d + W < r) (hR : r ≤ log d + W + 1)
    (hε : 0 < ε) (hε' : ε ≤ 1) (ht : 0 < t) (ht' : t ≤ ε * F.stripWidth B i j)
    (hd : 0 < δ) (he : exclusionBound d W ≤ δ^2) (α β : ℝ) :
    F.phaseScore B i j (coord r α) (coord r β) - F.localCost B i j W ε δ ≤
      F.pinPrize B i j (coord r α) (coord (r+t) β) +
      F.pinPrize B i j (coord (r+t) α) (coord r β) := by
  have hc := h.1.trans (tau_small hL).2.1
  have ht₀ : t ≤ ε := ht'.trans (mul_le_of_le_one_right hε.le (min_le_left _ _))
  have ht₁ := ht₀.trans hε'
  have ht₂ : t ≤ ε * F.pairU B i j :=
    ht'.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hε.le)
  have hp : 0 ≤ log d := by linarith
  have hj : log d ≤ r := by linarith
  have ha := coord_sq (hp.trans hj) α
  have hb := coord_sq (hp.trans hj) β
  have hx := coord_sq (show 0 ≤ r+t by linarith) α
  have hy := coord_sq (show 0 ≤ r+t by linarith) β
  have hu : r ≤ log d + W + 2 := by linarith
  have hv : r+t ≤ log d + W + 2 := by linarith
  have hs {x y : ℂ} := F.strip_bounds (x := x) (y := y) B hB hc (by linarith) hW hj hR (by linarith) ht.le ht₁ ha hb
  have hs₁ := hs (strip_coord_le hp hWL (ha.trans_le hu)) (strip_coord_le hp hWL (hy.trans_le hv))
    (by simpa using ht.le) (coord_dist hp hj ht.le β)
  have hs₂ := hs (strip_coord_le hp hWL (hx.trans_le hv)) (strip_coord_le hp hWL (hb.trans_le hu))
    (coord_dist hp hj ht.le α) (by simpa using ht.le)
  have h₁ := F.side_integral B hB h hL hW hWL hr ht hd he (ha.trans_le hu) (hy.trans_le hv)
    (Or.inl ⟨rfl,ha,hy⟩) hs₁
  have h₂ := F.side_integral B hB h hL hW hWL hr ht hd he (hx.trans_le hv) (hb.trans_le hu)
    (Or.inr ⟨rfl,hx,hb⟩) hs₂
  rw [F.ideal_sides B hB]
  unfold shiftCost at h₁ h₂
  unfold localCost
  linarith only [h₁,h₂,ht₂,ht.le,mul_le_mul_of_nonneg_right ht₀ (F.pairU_nn B i j)]
end Frame
end C1
