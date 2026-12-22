import C1.PairGain
import C1.Winner
import C1.Split
import C1.Physical

/-! Combining the estimates with uniform, strictly positive constants.
This file is a reduction. Its inputs are separate analytic propositions. -/
noncomputable section
open Real Filter
namespace C1

/-- Intermediate estimates in paper order. See C1.Main and C1.SignedRadius. -/
def UniformWinners : Prop :=
  ∃ W : ℝ, 0 ≤ W ∧ ∀ᶠ d : ℕ in atTop, ∀ (n : ℕ) [NeZero n]
    (F : Frame d n) (B : Fin n → Mat d), F.Centered B → F.WinnerEstimate B W

def UniformPairs : Prop :=
  ∃ a b C : ℝ, 0 < a ∧ 0 ≤ b ∧ 96*b ≤ a ∧ 0 ≤ C ∧
    ∀ᶠ d : ℕ in atTop, ∀ (n : ℕ) [NeZero n] (F : Frame d n) (B : Fin n → Mat d),
      F.Centered B → F.PairEstimate B a b C

/-- Both estimates must use the same cutoff K. -/
def UniformWindows : Prop :=
  ∃ K u V b : ℝ, 1 ≤ K ∧ 0 < u ∧ 0 ≤ V ∧ 0 < b ∧
    ∀ᶠ d : ℕ in atTop, ∀ (n : ℕ) [NeZero n] (F : Frame d n) (B : Fin n → Mat d),
      F.Centered B → F.NearEstimate B K u V ∧ F.FarEstimate K b

def UniformScalar : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ᶠ d : ℕ in atTop, ∀ (n : ℕ) [NeZero n]
    (F : Frame d n), F.ScalarEstimate c C

def UniformRadius : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ᶠ d : ℕ in atTop, ∀ (n : ℕ) [NeZero n]
    (F : Frame d n) (B : Fin n → Mat d), F.Centered B → F.RadiusEstimate B c C

/-- There is no dimension dependence in this loss factor. -/
def lossFactor (r s t v w : ℝ) := 1/r + 2*((1 + v/r)/s) + (2 + w/r)/t

theorem combine_gain {r s t v w : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (hv : 0 ≤ v) (hw : 0 ≤ w) {G R N D : ℝ}
    (hp : r*R ≤ G) (hn : s*N - v*R ≤ G) (hf : t*(D-2*N) ≤ 2*G + w*R) :
    D + R ≤ lossFactor r s t v w * G := by
  have h1 : R ≤ G/r := (le_div_iff₀ hr).mpr (by linarith)
  have h2 : N ≤ (1 + v/r)*G/s := by
    rw [le_div_iff₀ hs]
    simp only [div_eq_mul_inv] at h1 ⊢
    linarith only [hn, mul_le_mul_of_nonneg_left h1 hv]
  have h3 : D-2*N ≤ (2 + w/r)*G/t := by
    rw [le_div_iff₀ ht]
    simp only [div_eq_mul_inv] at h1 ⊢
    linarith only [hf, mul_le_mul_of_nonneg_left h1 hw]
  unfold lossFactor
  simp only [div_eq_mul_inv] at h1 h2 h3 ⊢
  linarith only [h1,h2,h3]

def UniformGain : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ᶠ d : ℕ in atTop, ∀ (n : ℕ) [NeZero n] (F : Frame d n)
    (B : Fin n → Mat d), F.Centered B → a * (F.D + F.R B) ≤ F.G B

theorem gain_reduction (hw : UniformWinners) (hp : UniformPairs) (hn : UniformWindows) :
    UniformGain := by
  obtain ⟨W,hW,winner⟩ := hw
  obtain ⟨a,b,C,ha,hb,hb',hC,pairs⟩ := hp
  obtain ⟨K,u,V,t,hK,hu,hV,ht,windows⟩ := hn
  let v := 2 * (V + V^2 / u)
  let M := lossFactor (a/24) (u/2) t v (32*W)
  have hv : 0 ≤ v := by unfold v; positivity
  have hM : 0 < M := by unfold M lossFactor; positivity
  refine ⟨M⁻¹, inv_pos.mpr hM, ?_⟩
  have scale := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (2*K))
  filter_upwards [eventually_ge_atTop 2, scale, winner, pairs, windows,
    Frame.gain_pair_eventually ha hb hb' hC] with d hd hL hw' hp' hn' hpair n hno F B hB
  have : NeZero d := ⟨by omega⟩
  obtain ⟨hn,hf⟩ := hn' n F B hB
  rw [inv_mul_le_iff₀ hM]
  exact combine_gain (by positivity : 0 < a / 24) (by positivity : 0 < u / 2)
    ht hv (by positivity : 0 ≤ 32*W)
    (hpair n F B hB (hp' n F B hB)) (F.gain_near B hu hV hn)
    (F.gain_far B hK hL ht hf (F.truncated_estimate B (hw' n F B hB)))

def UniformError : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d : ℕ in atTop, ∀ (n : ℕ) [NeZero n] (F : Frame d n)
    (B : Fin n → Mat d), F.Centered B →
    |F.sampleMean F.selectedX - H d| + |F.sampleMean (F.selectedY B)| ≤
      (C / log d) * (F.D + F.R B)

theorem error_reduction (hx : UniformScalar) (hy : UniformRadius) : UniformError := by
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
  have hY := F.radius_error B hd hB hq hQ (hr n F B hB)
  exact (add_le_add hX hY).trans_eq (by ring)

theorem stability_of_gain_error (hg : UniformGain) (he : UniformError) : GaussianStability := by
  obtain ⟨a,ha,gain⟩ := hg
  obtain ⟨C,_,err⟩ := he
  have scale := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (2*C/a))
  refine ⟨a/2, by positivity, ?_⟩
  apply eventually_atTop.1
  filter_upwards [eventually_ge_atTop 2, gain, err, scale] with d hd hG he hL n hn F B hB
  have : NeZero d := ⟨by omega⟩
  have hl : 0 < log d := log_pos (by exact_mod_cast show 1 < d by omega)
  change 2*C/a ≤ log d at hL
  have hsmall : C / log d ≤ a/2 := by
    rw [div_le_iff₀ hl]
    linarith only [(div_le_iff₀ ha).mp hL]
  have h := (he n F B hB).trans (mul_le_mul_of_nonneg_right hsmall
    (add_nonneg F.D_nonneg (F.R_nonneg B)))
  have hfinal : H d + a/2 * (F.D + F.R B) ≤ F.value B := by
    linarith only [h, hG n F B hB, F.G_eq B, neg_le_abs (F.sampleMean F.selectedX - H d),
      neg_le_abs (F.sampleMean (F.selectedY B))]
  exact ⟨hfinal, F.equality_iff hd B (by positivity) hfinal⟩

/-- Alternative assembly through the signed radial density. -/
theorem reduction (hw : UniformWinners) (hp : UniformPairs) (hn : UniformWindows)
    (hx : UniformScalar) (hy : UniformRadius) : GaussianStability ∧ SteeringThreshold := by
  have h := stability_of_gain_error (gain_reduction hw hp hn) (error_reduction hx hy)
  exact ⟨h, threshold_of_stability h⟩

end C1
