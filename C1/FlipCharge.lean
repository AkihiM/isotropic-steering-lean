import C1.FlipChance

/-! Integrating the union bound for disk changes. -/
noncomputable section
open MeasureTheory Real Finset
namespace C1.Frame
variable {d n : ℕ} [NeZero n] (F : Frame d n)

def rivals (i : Fin n) := univ.filter (fun j => F.correlation i j < 1)

def share (i j : Fin n) (z : ℂ) (S : Sets n) (g : Vec d) :=
  F.pairMass i j * (F.pairLaw i j S *
    ((F.hit i j z ∩ F.survive i z S).indicator (fun _ => (1:ℝ)) g))

lemma share_nn (i j : Fin n) (z : ℂ) (S : Sets n) (g : Vec d) (hj : j ∈ F.rivals i) :
    0 ≤ F.share i j z S g := by
  have h := (mem_filter.mp hj).2
  refine mul_nonneg (F.pairMass_pos h).le (mul_nonneg (F.pairLaw_nn h S) ?_)
  simp [Set.indicator]; split <;> simp

lemma share_eq (i j : Fin n) (z : ℂ) (g : Vec d) (f : Vec d → ℝ) :
    ∑ S, F.share i j z S g * |f g| =
      F.pairMass i j * ((F.hit i j z).indicator (fun g => F.survival i j z g * |f g|) g) := by
  by_cases h : g ∈ F.hit i j z
  · rw [Set.indicator_of_mem h,survival,Finset.sum_mul,Finset.mul_sum]
    apply sum_congr rfl
    intro S _
    by_cases h' : g ∈ F.survive i z S
    · rw [share,Set.indicator_of_mem (show g ∈ F.hit i j z ∩ F.survive i z S from ⟨h,h'⟩),
        Set.indicator_of_mem h',mul_assoc]
    · simp [share,h']
  · simp [share,Set.indicator,h]

def changeValue (i : Fin n) (z : ℂ) (f : Vec d → ℝ) (S : Sets n) (g : Vec d) :=
  Volume.prob F.v F.w S * ((F.winSet i z S).indicator f g -
    (F.cleanSet i (‖z‖^2) S).indicator f g)

lemma change_bound (hd : 2 ≤ d) (i : Fin n) (z : ℂ) (hz : 0 < ‖z‖^2)
    (f : Vec d → ℝ) (S : Sets n) (g : Vec d) :
    |F.changeValue i z f S g| ≤ ∑ j ∈ F.rivals i, F.share i j z S g * |f g| := by
  have hp := Volume.prob_nonneg F.v F.w F.pos S
  have h0 (j) (hj : j ∈ F.rivals i) := mul_nonneg (F.share_nn i j z S g hj) (abs_nonneg (f g))
  by_cases ht : g ∈ F.winSet i z S ↔ g ∈ F.cleanSet i (‖z‖^2) S
  · have he : (F.winSet i z S).indicator f g = (F.cleanSet i (‖z‖^2) S).indicator f g := by
      by_cases hn : g ∈ F.winSet i z S
      · rw [Set.indicator_of_mem hn,Set.indicator_of_mem (ht.mp hn)]
      · rw [Set.indicator_of_notMem hn,Set.indicator_of_notMem (mt ht.mpr hn)]
    simpa [changeValue,he] using (sum_nonneg h0)
  rcases hp.eq_or_lt with h|h
  · simpa [changeValue,← h] using (sum_nonneg h0)
  have hs : S.Nonempty := by
    by_contra! hS
    simp [Volume.prob,hS,show 0 ≠ d by omega] at h
  obtain ⟨hi,hsu,j,hj,hg⟩ := F.exists_hit hd i z hz S hs g ht
  have hc := F.pair_used i j S hi hj h
  have he : F.share i j z S g = Volume.prob F.v F.w S := by
    have hsub : ({i,j} : Sets n) ⊆ S := insert_subset_iff.mpr
      ⟨hi,singleton_subset_iff.mpr (mem_of_mem_erase hj)⟩
    rw [share,Set.indicator_of_mem (show g ∈ F.hit i j z ∩ F.survive i z S from ⟨hg,hsu⟩),
      mul_one,pairLaw,ite_eq_left hsub,mul_div_cancel₀ _ (F.pairMass_pos hc).ne']
  refine le_trans ?_ (single_le_sum h0 (mem_filter.mpr ⟨mem_univ j,hc⟩))
  rw [he,changeValue,abs_mul,abs_of_pos h]
  apply mul_le_mul_of_nonneg_left _ h.le
  unfold Set.indicator
  split_ifs <;> simp

lemma share_int {i j : Fin n} (h : F.correlation i j < 1) (z : ℂ) {f : Vec d → ℝ}
    (hf : Integrable f (gaussian d)) :
    Integrable ((F.hit i j z).indicator (fun g => F.survival i j z g * |f g|)) (gaussian d) := by
  apply Integrable.indicator _ (F.hit_meas _ _ _)
  refine hf.abs.mono' ((F.survival_meas i j z).aestronglyMeasurable.mul
    hf.abs.aestronglyMeasurable) (ae_of_all _ fun g => ?_)
  obtain ⟨hl,hu⟩ := F.survival_bounds h z g
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hl (abs_nonneg _))]
  exact mul_le_of_le_one_left (abs_nonneg _) hu

theorem charge_integral (hd : 2 ≤ d) (i : Fin n) (z : ℂ) (hz : 0 < ‖z‖^2)
    {f : Vec d → ℝ} (hf : Integrable f (gaussian d)) :
    |∫ g, ∑ S, F.changeValue i z f S g ∂gaussian d| ≤
      ∑ j ∈ F.rivals i, F.pairMass i j * ∫ g in F.hit i j z, F.survival i j z g * |f g|
        ∂gaussian d := by
  have hi (S) : Integrable (F.changeValue i z f S) (gaussian d) :=
    ((hf.indicator (F.winSet_meas _ _ _)).sub
      (hf.indicator (F.clean_meas _ _ _))).const_mul _
  have hj (j) (h : j ∈ F.rivals i) :=
    (F.share_int (mem_filter.mp h).2 z hf).const_mul (F.pairMass i j)
  refine abs_integral_le_integral_abs.trans ?_
  have hb := integral_mono (integrable_finsetSum univ (fun S _ => hi S)).abs
    (integrable_finsetSum (F.rivals i) hj) (fun g => by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_sum
        (fun S _ => F.change_bound hd i z hz f S g)).trans_eq ?_)
      rw [sum_comm]
      exact sum_congr rfl fun j _ => F.share_eq i j z g f)
  rw [integral_finsetSum _ hj] at hb
  refine hb.trans_eq (sum_congr rfl fun j _ => ?_)
  rw [integral_const_mul,integral_indicator (F.hit_meas _ _ _)]

end C1.Frame
