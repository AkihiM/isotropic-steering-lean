import C1.PairAssemble

/-! Final finite-dimensional near-tie estimate, with explicit dependence
on the window W, relative strip width ε, and exclusion probability δ². -/
noncomputable section
open MeasureTheory Matrix Real Filter
namespace C1.Frame
open Tie
variable {d n : ℕ} [NeZero n] [NeZero d] (F : Frame d n) (B : Fin n → Mat d)

def stripFactor (W ε : ℝ) := ε * exp (-(W+3))^2 / 4
def stripLeading (W : ℝ) := 1 / (4 * coefficient * (1+W))
def remainder (W ε δ : ℝ) := 2048*δ*(1+W) + 901*ε

lemma pair_reward (hB : F.Centered B) {i j : Fin n} {W ε δ : ℝ}
    (h : F.Allowed (tau d) (commonCutoff d) i j)
    (hL : 8 ≤ log d) (hW : 0 ≤ W) (hWL : W+2 ≤ log d)
    (hε : 0 < ε) (hε' : ε ≤ 1) (hd : 0 < δ) (he : exclusionBound d W ≤ δ^2) :
    F.p i * (F.p j * (F.stripWidth B i j * (stripFactor W ε *
      (F.tieMean B i j W - F.localCost B i j W ε δ)))) ≤
      F.runnerMean B i j + F.runnerMean B j i := by
  have hc := h.1.trans (tau_small hL).2.1
  have hc' : F.correlation i j < 1 := by linarith
  have hm : F.w i * F.w j / 2 ≤ F.pairMass i j := by
    have hx : 1/2 ≤ 1 - F.correlation i j ^ 2 := by
      nlinarith only [hc,show 0 ≤ F.correlation i j from norm_nonneg _]
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hx (mul_nonneg (F.pos _).le (F.pos _).le)
  have hn : 0 < (d : ℝ) := by exact_mod_cast NeZero.pos d
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right hm (integral_nonneg (F.prize_nn B hc'))).trans
    (F.prize_le B hc'))
  have ht := F.pin_to_prize B hB h hL hW hWL hε hε' hd he
  unfold p stripFactor
  field_simp
  have hh := mul_le_mul_of_nonneg_left ht (mul_nonneg (F.pos i).le (F.pos j).le)
  linarith only [hh]

omit [NeZero n] [NeZero d] in
private lemma costs {M U E L c τ W ε δ T : ℝ}
    (h : c ≤ τ) (hc : 0 ≤ c) (hL : 0 ≤ L) (hU : 0 ≤ U) (hE : 0 ≤ E)
    (hδ : δ ≤ 1) (hε : 4096 * τ * L ≤ ε)
    (ht : M / (4 * coefficient * (1+W)) - 8*L*(E + τ*U) ≤ T) :
    stripLeading W * M - remainder W ε δ * U - 2056*L*E ≤
      T - (2*δ*(1024*((1+W)*U + L*(E+c*U))) + 896*c*L*U + 900*ε*U) := by
  rw [stripLeading,one_div,inv_mul_eq_div,remainder]
  have h₁ := mul_le_mul_of_nonneg_right hδ
    (mul_nonneg hL (add_nonneg hE (mul_nonneg hc hU)))
  have h₂ := mul_le_mul_of_nonneg_right h (mul_nonneg hL hU)
  have h₃ := mul_le_mul_of_nonneg_right hε hU
  linarith only [ht,h₁,h₂,h₃,mul_nonneg hc (mul_nonneg hL hU)]

theorem pair_estimate (hB : F.Centered B) {W ε δ : ℝ}
    (hL : 8 ≤ log d) (hW : 0 ≤ W) (hWL : W+2 ≤ log d)
    (hε : 0 < ε) (hε' : ε ≤ 1) (hd : 0 < δ) (hd' : δ ≤ 1)
    (he : exclusionBound d W ≤ δ^2) (ht : 4096 * tau d * log d ≤ ε) :
    F.PairEstimate B (stripFactor W ε * stripLeading W)
      (stripFactor W ε * remainder W ε δ) (stripFactor W ε * 2056) := by
  intro i j h
  refine le_trans ?_ (F.pair_reward B hB h hL hW hWL hε hε' hd he)
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ?_ (F.stripWidth_nn B i j)) (F.p_pos _).le) (F.p_pos _).le
  have hs : 0 ≤ stripFactor W ε := by unfold stripFactor; positivity
  rw [mul_assoc,mul_assoc, mul_assoc (stripFactor W ε) 2056, mul_assoc (stripFactor W ε) (2056*_),
    ← mul_sub,← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ hs
  exact costs h.1 (norm_nonneg _) (by linarith) (F.pairU_nn B i j) (F.pairE_nn B i j)
    hd' ht (F.tie B hB h.1 ((tau_small hL).2.1.trans_lt (by norm_num)) (by linarith) hW)
end C1.Frame
