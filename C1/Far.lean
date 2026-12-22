import C1.Near
import C1.VolumeAvoidance

/-! §5. Two independent volume samples with one shared Gaussian input.
For K ≤ (log d)/2 a coarser exclusion estimate suffices. -/
noncomputable section
open MeasureTheory Finset
namespace C1.Frame
variable {d n : ℕ} (F : Frame d n)

def misses (K : ℝ) (i : Fin n) := Volume.survival F.v F.w (F.closeSet K i)ᶜ

lemma misses_ge (K : ℝ) (hK : 1 ≤ K) (hL : 2*K ≤ Real.log d) (i : Fin n) :
    F.defect i - 2 * F.nearRow K i ≤ F.misses K i := by
  have hq := Volume.survival_ge F.v F.w (F.closeSet K i)ᶜ F.pos F.unit F.tight
  rw [compl_compl, closeSet, sum_filter] at hq
  refine le_trans ?_ hq
  conv_rhs => lhs; rw [← F.ov_total i]
  rw [nearRow, Finset.mul_sum, defect, ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_le_sum
  intro j _
  change F.w j * F.ov i j * min 1 (F.distance i j) - _ ≤ _
  have hb := F.ov_le_one i j
  have hc := F.ov_nonneg i j
  have hw := F.pos j
  have hu : 2 ≤ Real.log d := by linarith
  have hs : 0 ≤ F.distance i j := mul_nonneg (by linarith) (by linarith)
  by_cases he : F.distance i j ≤ K
  · rw [ite_eq_left he, nearWeight, ite_eq_left he, Real.sq_sqrt (le_min zero_le_one hs)]
    have half : (1:ℝ)/2 ≤ F.ov i j := by
      unfold distance at he
      nlinarith
    have hcost : 1 - F.ov i j ≤ F.ov i j * min 1 (F.distance i j) := by
      rcases le_total 1 (F.distance i j) with h|h
      · rw [min_eq_left h]; linarith
      rw [min_eq_right h, distance, ← mul_assoc]
      exact le_mul_of_one_le_left (by linarith) (by nlinarith)
    linarith only [mul_le_mul_of_nonneg_left hcost hw.le]
  · rw [ite_eq_right he, nearWeight, ite_eq_right he,
      min_eq_left (hK.trans (le_of_not_ge he))]
    ring_nf
    exact le_rfl

variable [NeZero n]
def twoMean (f : Sets n → Sets n → Vec d → ℝ) : ℝ :=
  ∑ S, Volume.prob F.v F.w S * F.sampleMean (f S)
def spread (S T : Sets n) (g : Vec d) : ℝ :=
  if F.selectedX S g + 1 ≤ F.selectedX T g then 1 else 0
def gapAt (i : Fin n) (S T : Sets n) (g : Vec d) : ℝ :=
  if F.winner T g = i then F.spread S T g else 0
def trunc (B : Fin n → Mat d) (S : Sets n) (g : Vec d) :=
  min 1 ((F.selectedY B S g) ^ 2)

def FarEstimate (K b : ℝ) : Prop :=
  ∀ i, b * F.p i * F.misses K i ≤ F.twoMean (F.gapAt i)

lemma integrable_gap (i : Fin n) (S T : Sets n) :
    Integrable (F.gapAt i S T) (gaussian d) := by
  have hm : Measurable (F.gapAt i S T) := by
    unfold gapAt spread
    have hX (U) : Measurable (F.selectedX U) := by
      let f (i : Fin n) (g : Vec d) := F.X g i
      have hf (j) : Measurable (f j) := by
        unfold f X dotProduct; fun_prop
      have hw := F.winner_measurable U
      have he : (fun g => ∑ j, if F.winner U g = j then f j g else 0) = F.selectedX U := by
        funext g; simp [selectedX, f]
      rw [← he]
      exact Finset.measurable_fun_sum _ fun j _ => Measurable.ite
        (measurableSet_eq_fun hw measurable_const) (hf j) measurable_const
    exact Measurable.ite (measurableSet_eq_fun (F.winner_measurable T) measurable_const)
      (Measurable.ite (measurableSet_le ((hX S).add measurable_const) (hX T))
        measurable_const measurable_const) measurable_const
  apply Integrable.of_bound hm.aestronglyMeasurable 1
  exact ae_of_all _ fun g => by unfold gapAt spread; split_ifs <;> norm_num

variable (B : Fin n → Mat d)

lemma integrable_trunc (S : Sets n) : Integrable (F.trunc B S) (gaussian d) := by
  have hm : AEMeasurable (F.trunc B S) (gaussian d) :=
    aemeasurable_const.min ((F.integrable_selectedY B S).aemeasurable.pow_const 2)
  apply Integrable.of_bound hm.aestronglyMeasurable 1
  refine ae_of_all _ fun g => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (sq_nonneg _))]
  exact min_le_left _ _

/-- If neither perturbation exceeds 1/4, the first winner loses at least 1/2.
Otherwise a truncated second moment pays for the entire event. -/
lemma spread_le (S T : Sets n) (g : Vec d) :
    F.spread S T g ≤ 2 * F.regret B S g + 16 * F.trunc B S g + 16 * F.trunc B T g := by
  have hr := F.regret_nonneg B S g
  have ht (U) : 0 ≤ F.trunc B U g := le_min zero_le_one (sq_nonneg _)
  have hu (U) (h : F.trunc B U g < 1/16) : |F.selectedY B U g| < 1/4 := by
    rw [trunc, min_lt_iff] at h
    rcases h with h|h
    · norm_num at h
    exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  unfold spread
  split
  next he =>
    by_cases hs : F.trunc B S g < 1/16
    · by_cases h' : F.trunc B T g < 1/16
      · have hreg : F.selectedX T g + F.selectedY B T g -
            (F.selectedX S g + F.selectedY B S g) ≤ F.regret B S g :=
          sub_le_sub (Finset.le_sup' (fun i => F.X g i + quad (B i) g)
            (mem_univ (F.winner T g))) le_rfl
        linarith [(abs_lt.mp (hu S hs)).2, (abs_lt.mp (hu T h')).1, ht S, ht T]
      · linarith [ht S]
    · linarith [ht T]
  · linarith [ht S, ht T]

lemma spread_average (S T : Sets n) :
    (∑ i, ∫ g, F.gapAt i S T g ∂gaussian d) ≤
      2 * (∫ g, F.regret B S g ∂gaussian d) + 16 * (∫ g, F.trunc B S g ∂gaussian d) +
      16 * (∫ g, F.trunc B T g ∂gaussian d) := by
  rw [← integral_finsetSum _ (fun i _ => F.integrable_gap i S T)]
  have h : Integrable (fun g => 2 * F.regret B S g + 16 * F.trunc B S g) (gaussian d) :=
    ((F.integrable_regret B S).const_mul _).add ((F.integrable_trunc B S).const_mul _)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((F.integrable_regret B S).const_mul _) ((F.integrable_trunc B S).const_mul _),
    ← integral_add h ((F.integrable_trunc B T).const_mul _)]
  apply integral_mono (integrable_finsetSum _ fun i _ => F.integrable_gap i S T)
    (h.add ((F.integrable_trunc B T).const_mul _))
  intro g
  simpa [gapAt] using F.spread_le B S T g

lemma spread_bound :
    (∑ i, F.twoMean (F.gapAt i)) ≤ 2 * F.G B + 32 * F.sampleMean (F.trunc B) := by
  let p := Volume.prob F.v F.w
  let t (S : Sets n) := ∫ g, F.trunc B S g ∂gaussian d
  let r (S : Sets n) := ∫ g, F.regret B S g ∂gaussian d
  have hp : ∑ S, p S = 1 := Volume.total F.v F.w F.tight
  have h (S : Sets n) :
      (∑ i, F.sampleMean (F.gapAt i S)) ≤
        2 * r S + 16 * t S + 16 * F.sampleMean (F.trunc B) := by
    unfold sampleMean
    rw [sum_comm]
    simp only [← Finset.mul_sum]
    refine le_trans (sum_le_sum fun T _ => mul_le_mul_of_nonneg_left
      (F.spread_average B S T) (Volume.prob_nonneg _ _ F.pos T)) ?_
    change (∑ T, p T * (2 * r S + 16 * t S + 16 * t T)) ≤
      2 * r S + 16 * t S + 16 * ∑ T, p T * t T
    simp only [mul_add, sum_add_distrib, mul_left_comm (p _) 16, ← sum_mul, ← mul_sum, hp, one_mul]
    exact le_rfl
  unfold twoMean
  rw [sum_comm]
  simp only [← mul_sum]
  refine le_trans (sum_le_sum fun S _ => mul_le_mul_of_nonneg_left
    (h S) (Volume.prob_nonneg _ _ F.pos S)) ?_
  change (∑ S, p S * (2 * r S + 16 * t S + 16 * ∑ T, p T * t T)) ≤
    2 * (∑ S, p S * r S) + 32 * ∑ S, p S * t S
  simp only [mul_add, sum_add_distrib, mul_left_comm (p _) 16, mul_left_comm (p _) 2,
    ← sum_mul, ← mul_sum, hp, one_mul]
  linarith

theorem gain_far [NeZero d] {K b C : ℝ} (hK : 1 ≤ K) (hL : 2*K ≤ Real.log d)
    (hb : 0 < b) (hf : F.FarEstimate K b) (ht : F.sampleMean (F.trunc B) ≤ C * F.R B) :
    b * (F.D - 2 * F.nearD K) ≤ 2 * F.G B + 32 * C * F.R B := by
  have h (i) : b * F.p i * (F.defect i - 2 * F.nearRow K i) ≤ F.twoMean (F.gapAt i) :=
    (mul_le_mul_of_nonneg_left (F.misses_ge K hK hL i)
      (mul_nonneg hb.le (F.p_pos i).le)).trans (hf i)
  have hs := (sum_le_sum (s := univ) fun i _ => h i).trans (F.spread_bound B)
  rw [D, nearD, mul_sum, ← sum_sub_distrib, mul_sum]
  simp_rw [show ∀ i, b * (F.p i * F.defect i - 2 * (F.p i * F.nearRow K i)) =
    b * F.p i * (F.defect i - 2 * F.nearRow K i) from fun i => by ring]
  linarith only [hs, ht]
end C1.Frame
