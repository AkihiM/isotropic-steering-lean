import C1.PairBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Restriction to the set of pairs in §4 with small correlation and
little common correlated mass. The discarded fraction is uniform in the
frame, the perturbation and the outcome count. -/
noncomputable section
open Finset Matrix Filter
namespace C1.Frame
variable {d n : ℕ} (F : Frame d n)

def correlation (i j : Fin n) : ℝ := ‖star (F.v i) ⬝ᵥ F.v j‖
def largeFlag (τ : ℝ) (i j : Fin n) : ℝ := if τ < F.correlation i j then 1 else 0
def commonWeight (τ : ℝ) (i j : Fin n) : ℝ :=
  ∑ k, F.w k * (F.largeFlag τ i k * F.largeFlag τ j k)
def Allowed (τ r : ℝ) (i j : Fin n) : Prop :=
  F.correlation i j ≤ τ ∧ F.commonWeight τ i j ≤ r
open Classical in
def lost (τ r : ℝ) (i j : Fin n) : ℝ := if F.Allowed τ r i j then 0 else 1

theorem commonWeight_eq (τ : ℝ) (i j : Fin n) :
    F.commonWeight τ i j =
      ∑ k ∈ univ.filter (fun k => τ < F.correlation i k ∧ τ < F.correlation j k), F.w k := by
  rw [commonWeight, sum_filter]
  apply sum_congr rfl
  intro k _
  by_cases hi : τ < F.correlation i k <;> by_cases hj : τ < F.correlation j k <;>
    simp [largeFlag, hi, hj]

lemma correlation_symm (i j : Fin n) : F.correlation i j = F.correlation j i := by
  rw [correlation, correlation, reverse_inner (F.v i), Complex.norm_conj]

lemma allowed_symm (τ r : ℝ) (i j : Fin n) : F.Allowed τ r i j ↔ F.Allowed τ r j i := by
  simp only [Allowed, F.correlation_symm i j, commonWeight, mul_comm (F.largeFlag τ i _)]

lemma lost_symm (τ r : ℝ) (i j : Fin n) : F.lost τ r i j = F.lost τ r j i := by
  unfold lost
  by_cases h : F.Allowed τ r i j
  · rw [ite_eq_left h, ite_eq_left ((F.allowed_symm _ _ _ _).mp h)]
  · rw [ite_eq_right h, ite_eq_right (mt (F.allowed_symm _ _ _ _).mpr h)]

lemma largeFlag_nn (τ : ℝ) (i j : Fin n) : 0 ≤ F.largeFlag τ i j := by
  unfold largeFlag
  split <;> simp

lemma large_weight {τ : ℝ} (ht : 0 < τ) (i : Fin n) :
    ∑ j, F.w j * F.largeFlag τ i j ≤ 1 / τ ^ 2 := by
  rw [le_div_iff₀ (sq_pos_of_pos ht), Finset.sum_mul]
  refine le_trans ?_ (F.ov_total i).le
  refine sum_le_sum fun j _ => ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (F.pos j).le
  unfold largeFlag
  split
  next h =>
    rw [one_mul]
    exact pow_le_pow_left₀ ht.le h.le _
  next => rw [zero_mul]; exact F.ov_nonneg i j

private lemma lost_le {τ r : ℝ} (hr : 0 < r) (i j : Fin n) :
    F.lost τ r i j ≤ F.largeFlag τ i j + F.commonWeight τ i j / r := by
  have hp : 0 ≤ F.commonWeight τ i j :=
    sum_nonneg fun k _ => mul_nonneg (F.pos k).le
      (mul_nonneg (F.largeFlag_nn τ i k) (F.largeFlag_nn τ j k))
  unfold lost
  split
  next => exact add_nonneg (F.largeFlag_nn _ _ _) (div_nonneg hp hr.le)
  next h =>
    by_cases ht : F.correlation i j ≤ τ
    · exact le_add_of_nonneg_of_le (F.largeFlag_nn _ _ _)
        ((one_le_div hr).mpr (lt_of_not_ge (fun he => h ⟨ht,he⟩)).le)
    · rw [largeFlag, ite_eq_left (lt_of_not_ge ht)]
      exact le_add_of_nonneg_right (div_nonneg hp hr.le)

theorem large_mass {τ : ℝ} (ht : 0 < τ) (i : Fin n) :
    ∑ j, F.p j * F.largeFlag τ i j ≤ (1 / τ ^ 2) / d := by
  simp_rw [p, div_mul_eq_mul_div, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (F.large_weight ht i) (Nat.cast_nonneg _)

theorem common_mass {τ : ℝ} (ht : 0 < τ) (i : Fin n) :
    ∑ j, F.p j * F.commonWeight τ i j ≤ (1 / τ ^ 2) * ((1 / τ ^ 2) / d) := by
  calc
    _ = ∑ k, F.w k * F.largeFlag τ i k * (∑ j, F.p j * F.largeFlag τ k j) := by
      simp only [commonWeight, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
      rw [show F.largeFlag τ j k = F.largeFlag τ k j by
        rw [largeFlag, largeFlag, F.correlation_symm j k]]
      ring
    _ ≤ ∑ k, F.w k * F.largeFlag τ i k * ((1 / τ ^ 2) / d) :=
      sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (F.large_mass ht k)
        (mul_nonneg (F.pos k).le (F.largeFlag_nn _ _ _))
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (F.large_weight ht i) (by positivity)

def discardedBound (d : ℕ) (τ r : ℝ) := (1 / τ ^ 2) / d + (1 / τ ^ 2) * ((1 / τ ^ 2) / d) / r

theorem lost_mass {τ r : ℝ} (ht : 0 < τ) (hr : 0 < r) (i : Fin n) :
    ∑ j, F.p j * F.lost τ r i j ≤ discardedBound d τ r := by
  refine (sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left
    (F.lost_le (τ := τ) hr i j) (div_nonneg (F.pos j).le (Nat.cast_nonneg _))).trans ?_
  simp only [mul_add, sum_add_distrib, ← mul_div_assoc, ← sum_div]
  exact add_le_add (F.large_mass ht i) (div_le_div_of_nonneg_right (F.common_mass ht i) hr.le)

variable (B : Fin n → Mat d)

def retained (τ r : ℝ) (i j : Fin n) :=
  (1 - F.lost τ r i j) * (F.stripWidth B i j * F.pairM B i j)

variable [NeZero d]

theorem restriction_loss (hB : F.Centered B) (hL : 1 ≤ Real.log d)
    {τ r : ℝ} (ht : 0 < τ) (hr : 0 < r) :
    F.pairAvg (fun i j => F.lost τ r i j * (F.stripWidth B i j * F.pairM B i j)) ≤
    12 * discardedBound d τ r * F.R B := by
  let f := fun i j => F.penalty B i * F.lost τ r i j
  have ha : F.pairAvg f ≤ discardedBound d τ r * F.R B := by
    unfold pairAvg f
    rw [R, Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm (discardedBound d τ r) (F.p i)]
    apply mul_le_mul_of_nonneg_left _ (F.p_pos i).le
    simp_rw [mul_left_comm (F.p _) (F.penalty B i), ← Finset.mul_sum]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (F.lost_mass ht hr i) (F.penalty_nn _ _)
  calc
    _ ≤ F.pairAvg (fun i j => 6 * (f i j + f j i)) := by
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left ?_ (F.p_pos j).le) (F.p_pos i).le
      have hn : 0 ≤ F.lost τ r i j := by unfold lost; split <;> simp
      refine (mul_le_mul_of_nonneg_left (F.strip_pairM B hB hL i j) hn).trans ?_
      dsimp only [f]
      rw [F.lost_symm τ r j i]
      exact le_of_eq (by ring)
    _ = 6 * (F.pairAvg f + F.pairAvg (fun i j => f j i)) := by
      simp only [pairAvg, mul_left_comm (F.p _) 6, ← Finset.mul_sum, mul_add, sum_add_distrib]
    _ ≤ _ := by rw [F.swap_pairAvg f]; linarith only [ha]

theorem restricted_lower (hB : F.Centered B) (hL : 1 ≤ Real.log d)
    {τ r : ℝ} (ht : 0 < τ) (hr : 0 < r) (he : discardedBound d τ r ≤ 1 / 72) :
    F.R B ≤ 6 * F.pairAvg (F.retained B τ r) := by
  have h := F.restriction_loss B hB hL ht hr
  have ha := F.pair_lower B hB hL
  have hid : F.pairAvg (F.retained B τ r) =
      F.pairAvg (fun i j => F.stripWidth B i j * F.pairM B i j) -
      F.pairAvg (fun i j => F.lost τ r i j * (F.stripWidth B i j * F.pairM B i j)) := by
    simp only [pairAvg, retained, sub_mul, one_mul, mul_sub, sum_sub_distrib]
  linarith only [h, ha, hid, mul_le_mul_of_nonneg_right he (F.R_nonneg B)]


def tau (d : ℕ) := ((Real.log d) ^ 4)⁻¹
def commonCutoff (d : ℕ) := (d : ℝ) ^ (-(1/4) : ℝ)

open scoped Topology in
theorem discarded_tendsto :
    Tendsto (fun k : ℕ => discardedBound k (tau k) (commonCutoff k)) atTop (𝓝 0) := by
  have hm (a : ℕ) (s : ℝ) (hs : 0 < s) :
      Tendsto (fun k : ℕ => Real.log k ^ a / (k : ℝ) ^ s) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop (a : ℝ) hs).tendsto_div_nhds_zero
    simpa [Function.comp_def] using h.comp tendsto_natCast_atTop_atTop
  have ht := (hm 8 1 one_pos).add (hm 16 (3/4) (by norm_num))
  rw [add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have he : (k : ℝ) ^ (3 / 4 : ℝ) = (k : ℝ) * commonCutoff k := by
    rw [commonCutoff, show (3/4 : ℝ) = 1 + -(1/4) by norm_num, Real.rpow_add hk', Real.rpow_one]
  simp only [discardedBound, tau, one_div, ← inv_pow, inv_inv, Real.rpow_one, he]
  ring

/-- Uniform form of the restricted lower bound, with the two thresholds of §4. -/
theorem allowed_pairs_eventually :
    ∀ᶠ k : ℕ in atTop, ∀ (m : ℕ) (V : Frame k m) (A : Fin m → Mat k), V.Centered A →
      V.R A ≤ 6 * V.pairAvg (V.retained A (tau k) (commonCutoff k)) := by
  have hl := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop 1)
  filter_upwards [eventually_gt_atTop 0, hl, discarded_tendsto.eventually
    (gt_mem_nhds (show 0 < (1 / 72 : ℝ) by norm_num))] with k hk hL he m V A hA
  have : NeZero k := ⟨hk.ne'⟩
  change 1 ≤ Real.log k at hL
  have hpos : 0 < Real.log k := one_pos.trans_le hL
  apply V.restricted_lower A hA hL _ _ (le_of_lt he)
  · unfold tau; positivity
  · exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) _
end C1.Frame
