import C1.PairRestriction
import C1.Near

/-! Summing the two orientations of the strip estimates (§4). Use the
winner of the erased sample to identify the runner-up. Hence the sum
of all oriented gains is bounded by regret, including at ties. -/
noncomputable section
open Matrix Finset MeasureTheory Filter
namespace C1.Frame
variable {d n : ℕ} [NeZero n] (F : Frame d n) (B : Fin n → Mat d)

def runnerGain (i j : Fin n) (S : Sets n) (g : Vec d) : ℝ :=
  if F.winner (S.erase i) g = j then F.switch B i j S g else 0

def runnerMean (i j : Fin n) := F.sampleMean (F.runnerGain B i j)

lemma runnerMean_nonneg (i j : Fin n) : 0 ≤ F.runnerMean B i j := by
  unfold runnerMean sampleMean
  apply sum_nonneg
  intro S _
  apply mul_nonneg (Volume.prob_nonneg F.v F.w F.pos S)
  apply integral_nonneg
  intro g
  unfold runnerGain switch
  split_ifs <;> first | exact le_rfl | exact le_max_right _ _

lemma integrable_runnerGain (i j : Fin n) (S : Sets n) :
    Integrable (F.runnerGain B i j S) (gaussian d) := by
  have hm : MeasurableSet {g | F.winner (S.erase i) g = j} :=
    measurableSet_eq_fun (F.winner_measurable _) measurable_const
  refine ((F.integrable_switch B i j S).indicator hm).congr (ae_of_all _ fun g => ?_)
  by_cases h : F.winner (S.erase i) g = j <;> simp [runnerGain, h]

theorem runnerMean_sum : (∑ i, ∑ j, F.runnerMean B i j) ≤ F.G B := by
  have hs (i S) : Integrable (fun g => ∑ j, F.runnerGain B i j S g) (gaussian d) :=
    integrable_finsetSum _ fun j _ => F.integrable_runnerGain B i j S
  have h : F.sampleMean (fun S g => ∑ i, ∑ j, F.runnerGain B i j S g) ≤ F.G B := by
    apply F.sampleMean_mono (fun S => integrable_finsetSum _ fun i _ => hs i S)
      (F.integrable_regret B)
    intro S g
    simp only [runnerGain, sum_ite_eq, mem_univ, ↓reduceIte]
    exact (sum_le_sum fun i _ => F.switch_le B i _ S g).trans_eq (by simp)
  rw [F.sampleMean_sum _ hs] at h
  refine le_trans (le_of_eq ?_) h
  exact sum_congr rfl fun i _ => (F.sampleMean_sum _ (fun j => F.integrable_runnerGain B i j)).symm

/-- Local Gaussian estimate required only for pairs surviving the deletion.
The coefficient of U includes the small window, displacement and exclusion
errors. The E coefficient accounts for cross-components. -/
def PairEstimate (a b C : ℝ) : Prop :=
  ∀ i j, F.Allowed (tau d) (commonCutoff d) i j →
    F.p i * (F.p j * (F.stripWidth B i j *
      (a * F.pairM B i j - b * F.pairU B i j - C * Real.log d * F.pairE B i j))) ≤
      F.runnerMean B i j + F.runnerMean B j i

variable [NeZero d]

theorem pair_gain_sum {a b C : ℝ} (hb : 0 ≤ b) (hC : 0 ≤ C)
    (h : F.PairEstimate B a b C) :
    a * F.pairAvg (F.retained B (tau d) (commonCutoff d)) -
      b * F.pairAvg (fun i j => F.stripWidth B i j * F.pairU B i j) -
      C * Real.log d * F.pairAvg (fun i j => F.stripWidth B i j * F.pairE B i j) ≤
      2 * F.G B := by
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ d by exact_mod_cast NeZero.pos d)
  have hs (i j : Fin n) :
      F.p i * (F.p j * (a * F.retained B (tau d) (commonCutoff d) i j -
        b * (F.stripWidth B i j * F.pairU B i j) -
        C * Real.log d * (F.stripWidth B i j * F.pairE B i j))) ≤
      F.runnerMean B i j + F.runnerMean B j i := by
    by_cases he : F.Allowed (tau d) (commonCutoff d) i j
    · refine (le_of_eq ?_).trans (h i j he)
      rw [retained, lost, ite_eq_left he]
      ring
    · rw [retained, lost, ite_eq_right he, sub_self, zero_mul, mul_zero]
      refine le_trans ?_ (add_nonneg (F.runnerMean_nonneg B i j) (F.runnerMean_nonneg B j i))
      apply mul_nonpos_of_nonneg_of_nonpos (F.p_pos i).le
      apply mul_nonpos_of_nonneg_of_nonpos (F.p_pos j).le
      have hu : 0 ≤ F.pairU B i j := add_nonneg (F.size_nonneg B _) (F.size_nonneg B _)
      have hE : 0 ≤ F.pairE B i j := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hw := F.stripWidth_nn B i j
      exact sub_nonpos.mpr ((sub_nonpos.mpr (mul_nonneg hb (mul_nonneg hw hu))).trans
        (mul_nonneg (mul_nonneg hC hl) (mul_nonneg hw hE)))
  have hsum := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => hs i j
  simp only [mul_sub, mul_left_comm (F.p _) a, mul_left_comm (F.p _) b,
    mul_left_comm (F.p _) (C * Real.log d), sum_sub_distrib, ← Finset.mul_sum,
    sum_add_distrib] at hsum
  refine hsum.trans ?_
  rw [sum_comm (f := fun i j => F.runnerMean B j i)]
  linarith only [F.runnerMean_sum B]

theorem gain_pair {a b C : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hb' : 96*b ≤ a)
    (hC : 0 ≤ C) (hC' : 120*C*Real.log d ≤ a*Real.sqrt d)
    (hr : F.R B ≤ 6 * F.pairAvg (F.retained B (tau d) (commonCutoff d)))
    (h : F.PairEstimate B a b C) : a / 24 * F.R B ≤ F.G B := by
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ d by exact_mod_cast NeZero.pos d)
  have hE := mul_le_mul_of_nonneg_left (F.pair_error B) (mul_nonneg hC hl)
  have hE' : C * Real.log d * (5 * F.R B / Real.sqrt d) ≤ a / 24 * F.R B := by
    rw [← mul_div_assoc, div_le_iff₀ (Real.sqrt_pos.mpr hd)]
    linarith only [mul_le_mul_of_nonneg_right hC' (F.R_nonneg B)]
  linarith only [F.pair_gain_sum B hb hC h, hE.trans hE', mul_le_mul_of_nonneg_left hr ha.le,
    mul_le_mul_of_nonneg_right hb' (F.R_nonneg B), mul_le_mul_of_nonneg_left (F.pair_upper B) hb]

theorem gain_pair_eventually {a b C : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hb' : 96*b ≤ a) (hC : 0 ≤ C) :
    ∀ᶠ k : ℕ in atTop, ∀ (m : ℕ) [NeZero m] (V : Frame k m) (A : Fin m → Mat k),
      V.Centered A → V.PairEstimate A a b C → a / 24 * V.R A ≤ V.G A := by
  have hdec := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1/2 by norm_num)).bound
    (div_pos ha (show 0 < 120*C+1 by positivity))
  have he := tendsto_natCast_atTop_atTop.eventually hdec
  filter_upwards [eventually_gt_atTop 0, allowed_pairs_eventually, he] with k hk hr h m hm V A hA hp
  have : NeZero k := ⟨hk.ne'⟩
  refine V.gain_pair A ha hb hb' hC ?_ (hr m V A hA) hp
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ k by exact_mod_cast hk)
  simp only [Real.norm_of_nonneg hl, ← Real.sqrt_eq_rpow,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 120*C+1)] at h
  linarith only [hl, h]

end C1.Frame
