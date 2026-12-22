import C1.PairUpper

/-! §4 (strip), including the choice of either raised squared radius.
The square-mean bounds include explicit integrability statements. -/
noncomputable section
open Matrix Real
namespace C1.Frame
open Tie
variable {d n : ℕ} (F : Frame d n) (B : Fin n → Mat d)

def pairPinned (i j : Fin n) (a b : ℂ) (g : Vec d) :=
  F.pairQ i j *ᵥ g + F.pairShift i j a b

def pinDifference (i j : Fin n) (a b : ℂ) (g : Vec d) :=
  quad (pairA B i j) (F.pairPinned i j a b g)

def idealDifference (i j : Fin n) (a b : ℂ) (g : Vec d) :=
  quad (pairA B i j) (F.pairQ i j *ᵥ g + (a • F.v i + b • F.v j))

def shiftCost (i j : Fin n) (t : ℝ) :=
  448 * (F.correlation i j * log d + t) * F.pairU B i j

def stripCost (i j : Fin n) (W : ℝ) :=
  1024 * ((1+W) * F.pairU B i j +
    log d * (F.pairE B i j + F.correlation i j * F.pairU B i j))

def StripBounds (i j : Fin n) (W t : ℝ) (a b x y : ℂ) : Prop :=
  RMS (fun g => F.pinDifference B i j x y g - F.idealDifference B i j a b g)
    (F.shiftCost B i j t) ∧ RMS (F.pinDifference B i j x y) (F.stripCost B i j W)

lemma ideal_rms (hB : F.Centered B) {i j : Fin n} (h : F.correlation i j < 1)
    {W r : ℝ} (hL : 1 ≤ log d) (hr : log d ≤ r) (hR : r ≤ log d + W + 1)
    (hr' : r ≤ 2 * log d) {a b : ℂ} (ha : ‖a‖^2 = r) (hb : ‖b‖^2 = r) :
    RMS (F.idealDifference B i j a b)
      ((36+8*W)*F.pairU B i j + 28*log d*F.pairE B i j) := by
  have hA : (pairA B i j).IsHermitian := (hB.1 i).sub (hB.1 j)
  have hn : ∀ z : ℂ, ‖z‖^2 = r → ‖z‖ ≤ 2 * √(log d) := by
    intro z hz
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,hz,Real.sq_sqrt (zero_le_one.trans hL)]
    linarith
  have hx : hs (F.tieBlock B i j) ≤ F.pairU B i j :=
    (hs_project_right _ (F.pairQ_star _ _) (F.pairQ_idem h) _).trans
      ((hs_project_left _ (F.pairQ_star _ _) (F.pairQ_idem h) _).trans (F.pairA_hs B _ _))
  have ht := F.tie_offset_upper B hB h hL hr hR hr' ha hb
  have hu := F.tie_linear_upper B h hL (hn _ ha) (hn _ hb)
  unfold tieBlock at hx ht
  refine (shift_rms _ _ hA (F.pairQ_star i j) _).mono ?_
  linarith only [hx,ht,hu]

lemma strip_bounds (hB : F.Centered B) {i j : Fin n} (h : F.correlation i j ≤ 1/4)
    {W r t : ℝ} (hL : 1 ≤ log d) (hW : 0 ≤ W) (hr : log d ≤ r) (hR : r ≤ log d + W + 1)
    (hr' : r ≤ 2 * log d) (ht : 0 ≤ t) (ht' : t ≤ 1)
    {a b x y : ℂ} (ha : ‖a‖^2 = r) (hb : ‖b‖^2 = r)
    (hx : ‖x‖ ≤ 2*√(log d)) (hy : ‖y‖ ≤ 2*√(log d))
    (hax : √(log d) * ‖x-a‖ ≤ t) (hby : √(log d) * ‖y-b‖ ≤ t) :
    F.StripBounds B i j W t a b x y := by
  have hA : (pairA B i j).IsHermitian := (hB.1 i).sub (hB.1 j)
  have h' : F.correlation i j < 1 := by linarith
  let u := F.pairShift i j x y
  let v := a • F.v i + b • F.v j
  have h₀ : 0 ≤ log d := zero_le_one.trans hL
  have hp : 1 ≤ √(log d) := by simpa using Real.sqrt_le_sqrt hL
  have hc : 0 ≤ F.correlation i j := norm_nonneg _
  have hU := F.pairU_nn B i j
  have he : RMS (fun g => F.pinDifference B i j x y g - F.idealDifference B i j a b g)
      (F.shiftCost B i j t) := by
    have hn : ∀ z : ℂ, ‖z‖^2 = r → ‖z‖ ≤ 2 * √(log d) := by
      intro z hz
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,hz,Real.sq_sqrt h₀]
      linarith
    have hl : len u + len v + 2 ≤ 14 * √(log d) := by
      unfold u v
      linarith only [hx,hy,hp,F.shift_length h x y,F.combo_le i j a b,hn _ ha,hn _ hb]
    have hd : (len u + len v + 2) * len (u-v) ≤ 224 * (F.correlation i j * log d + t) := by
      refine (mul_le_mul_of_nonneg_right hl (len_nn _)).trans ?_
      have h₁ : √(log d) * len (u-v) ≤ 16 * F.correlation i j * log d + 2 * t :=
        F.shift_displacement h hL hx hy hax hby
      linarith only [h₁,ht]
    refine (difference_rms _ _ hA (F.pairQ_star i j) (F.pairQ_idem h') u v).mono ?_
    refine (mul_le_mul_of_nonneg_left hd (mul_nonneg (by norm_num) (hs_nn _))).trans ?_
    unfold shiftCost
    linarith only [mul_le_mul_of_nonneg_right (F.pairA_hs B i j)
      (add_nonneg (mul_nonneg hc h₀) ht)]
  refine ⟨he,?_⟩
  have hi := F.ideal_rms B hB h' hL hr hR hr' ha hb
  have hh := he.add hi
  simp only [sub_add_cancel] at hh
  refine hh.mono ?_
  unfold stripCost shiftCost
  linarith only [mul_le_mul_of_nonneg_right ht' hU,hU,mul_nonneg hW hU,
    mul_nonneg h₀ (F.pairE_nn B i j),mul_nonneg (mul_nonneg hc h₀) hU]

end C1.Frame
