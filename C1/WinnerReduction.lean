import C1.WinnerIntegral
import C1.WindowTailUnion
import C1.Assembly

/-! Section 3, from the small maximum and the fourth conditional moment
to the winning probabilities and truncated second moments. -/
noncomputable section
open MeasureTheory Real Finset Filter
namespace C1.Frame
open ErrorIntegral
variable {d n : ℕ} [NeZero n] (F : Frame d n) (B : Fin n → Mat d)

def PinnedSmall (c C : ℝ) : Prop :=
  ∀ i (z : ℂ), F.pinnedMean i (F.onWin i (fun _ => 1)) z ≤
    F.w i * C * exp (-c*m d (‖z‖^2))^2

omit [NeZero n] in
def PinnedFourth (C : ℝ) : Prop :=
  ∀ i, Integrable (fun g => quad (B i) g ^ 2) (gaussian d) ∧ ∀ (z : ℂ),
    Integrable (fun g => quad (B i) (pin (F.v i) z g) ^ 2) (gaussian d) ∧
    Integrable (fun g => quad (B i) (pin (F.v i) z g) ^ 4) (gaussian d) ∧
    (∫ g, quad (B i) (pin (F.v i) z g) ^ 4 ∂gaussian d) ≤
      C * ((1+|‖z‖^2-log d|) * F.size B i)^4

private lemma pin_win_int (i : Fin n) (z : ℂ) (S : Sets n)
    {f : Vec d → ℝ} (hf : Integrable (fun u => f (pin (F.v i) z u)) (gaussian d)) :
    Integrable (fun u => F.onWin i f S (pin (F.v i) z u)) (gaussian d) := by
  have hs : MeasurableSet {u | F.winner S (pin (F.v i) z u) = i} :=
    measurableSet_eq_fun ((F.winner_measurable S).comp (F.pin_cont i z).measurable)
      measurable_const
  refine (hf.indicator hs).congr (ae_of_all _ fun g => ?_)
  by_cases h : F.winner S (pin (F.v i) z g) = i <;> simp [onWin,h]

lemma pinned_young [NeZero d] (i : Fin n) (z : ℂ) (t : ℝ)
    (h2 : Integrable (fun u => quad (B i) (pin (F.v i) z u) ^ 2) (gaussian d))
    (h4 : Integrable (fun u => quad (B i) (pin (F.v i) z u) ^ 4) (gaussian d)) :
    2*t * F.pinnedMean i (F.onWin i (fun g => quad (B i) g ^ 2)) z ≤
      t^2 * F.pinnedMean i (F.onWin i (fun _ => 1)) z +
      F.w i * (∫ u, quad (B i) (pin (F.v i) z u)^4 ∂gaussian d) := by
  let f (v) := quad (B i) v ^ 2
  let q (u) := pin (F.v i) z u
  let a (S u) := F.onWin i f S (q u)
  let b (S u) := F.onWin i (fun _ => 1) S (q u)
  let g (u) := quad (B i) (q u)^4
  have ha (S) : Integrable (a S) (gaussian d) := F.pin_win_int i z S (f := f) h2
  have hb (S) : Integrable (b S) (gaussian d) :=
    F.pin_win_int i z S (f := fun _ => 1) (integrable_const _)
  have hh (S) : 2*t * (∫ u, a S u ∂gaussian d) ≤
      t^2 * (∫ u, b S u ∂gaussian d) + ∫ u, g u ∂gaussian d := by
    rw [← integral_const_mul,← integral_const_mul,← integral_add ((hb S).const_mul (t^2)) h4]
    apply integral_mono ((ha S).const_mul _) (((hb S).const_mul _).add h4)
    intro u
    change 2*t*a S u ≤ t^2*b S u + g u
    unfold a b g f onWin
    split
    · nlinarith only [sq_nonneg (t-quad (B i) (q u)^2)]
    · simp [show 0 ≤ quad (B i) (q u)^4 by positivity]
  let P := Volume.prob F.v F.w
  change 2*t * (∑ S, P S * ∫ u, a S u ∂gaussian d) ≤
    t^2 * (∑ S, P S * ∫ u, b S u ∂gaussian d) + F.w i * ∫ u, g u ∂gaussian d
  rw [← F.pinned_total i, mul_sum, mul_sum, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun S _ ↦ ?_
  by_cases hi : i ∈ S
  · rw [pinnedWeight,ite_eq_left hi]
    have hP : 0 ≤ P S := Volume.prob_nonneg _ _ F.pos S
    change _ ≤ _ + P S * _
    linarith only [mul_le_mul_of_nonneg_left (hh S) hP]
  by_cases hS : S.Nonempty
  · have he (u) : F.winner S (q u) ≠ i :=
      fun h => hi (h ▸ (F.wins hS (q u)).1)
    simp [pinnedWeight,hi,a,b,onWin,he]
  rw [not_nonempty_iff_eq_empty.mp hS]
  simp [P,Volume.prob,pinnedWeight,(NeZero.ne d).symm]

private lemma young_bound {A E N X : ℝ} (ha : 0 < A) (he : 0 < E)
    (h : ∀ t, 2*t*X ≤ t^2*(A*E^2) + A*N^4) : X ≤ A*E*N^2 := by
  have h1 := h (X/(A*E^2))
  field_simp at h1
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [h1]

theorem pinned_second [NeZero d] {c C D : ℝ} (hC : 0 < C) (hD : 0 ≤ D)
    (hl : F.PinnedSmall c C) (hm : F.PinnedFourth B D) (i : Fin n) (z : ℂ) :
    F.pinnedMean i (F.onWin i (fun g => quad (B i) g ^ 2)) z ≤
      (F.w i * (C+D) * F.size B i^2) * (1+|‖z‖^2-log d|)^2 * exp (-c*m d (‖z‖^2)) := by
  have hw := F.pos i
  let N := (1+|‖z‖^2-log d|) * F.size B i
  refine le_trans (young_bound (show 0 < F.w i * (C+D) by positivity)
    (exp_pos (-c*m d (‖z‖^2))) (N := N) ?_) (by unfold N; exact le_of_eq (by ring))
  obtain ⟨h2,h4,h4'⟩ := (hm i).2 z
  intro t
  refine (F.pinned_young B i z t h2 h4).trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_left ((hl i z).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hD) hw.le) (sq_nonneg _))) (sq_nonneg _)
  · rw [mul_assoc (F.w i)]
    exact mul_le_mul_of_nonneg_left (h4'.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) (by positivity))) hw.le

theorem winner_reduction [NeZero d] {c C D : ℝ} (hc : 0 < c) (hC : 0 < C) (hD : 0 ≤ D)
    (hl : F.PinnedSmall c C) (hm : F.PinnedFourth B D) :
    F.WinnerEstimate B ((C+D) * winnerCoeff c) := by
  intro i
  have hw := F.pos i
  have hi : ∀ S, Integrable (F.onWin i (fun _ => 1) S) (gaussian d) :=
    F.onWin_integrable i (integrable_const _)
  have hi' := F.onWin_integrable i (hm i).1
  refine ⟨?_,hi',?_⟩
  · rw [F.pinned_mean i hi]
    refine (winner_average (d := d) hc (show 0 ≤ F.w i * (C+D) by positivity)
      (F.pinned_integrable i hi) ?_).trans_eq ?_
    · intro z
      refine (hl i z).trans ?_
      have hv : 1 ≤ (1+|‖z‖^2-log d|)^2 := one_le_pow₀ (by simp)
      have he : exp (-c*m d (‖z‖^2)) ≤ 1 := exp_le_one_iff.mpr (by
        unfold m
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (by positivity))
      exact mul_le_mul ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hD) hw.le).trans
        (le_mul_of_one_le_right (by positivity) hv)) (by
          rw [sq]; exact mul_le_of_le_one_right (exp_pos _).le he) (sq_nonneg _) (by positivity)
    · unfold p; ring
  · rw [F.pinned_mean i hi']
    refine (winner_average (d := d) hc (show 0 ≤ F.w i * (C+D)*F.size B i^2 by positivity)
      (F.pinned_integrable i hi') (F.pinned_second B hC hD hl hm i)).trans_eq ?_
    unfold p
    ring

end C1.Frame

namespace C1
open ErrorIntegral

def UniformSmall : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ d : ℕ in atTop, ∀ (n : ℕ) [NeZero n] (F : Frame d n),
    F.PinnedSmall c C

def UniformFourth : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ d : ℕ in atTop, ∀ (n : ℕ) [NeZero n] (F : Frame d n) (B : Fin n → Mat d),
    (∀ i, (B i).IsHermitian) → F.PinnedFourth B D

theorem uniform_winners_of_small_fourth (hs : UniformSmall) (hf : UniformFourth) :
    UniformWinners := by
  obtain ⟨c,C,hc,hC,hs⟩ := hs
  obtain ⟨D,hD,hf⟩ := hf
  have hc' := winnerCoeff_pos hc
  refine ⟨(C+D) * winnerCoeff c,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,hs,hf] with d hd hl hm n hn F B hB
  have : NeZero d := ⟨hd.ne'⟩
  exact F.winner_reduction B hc hC hD (hl n F) (hm n F B hB.1)

end C1
