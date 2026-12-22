import C1.WindowTailLimit

/-! Union bounds for a basis forced to include i, and for an independent
basis avoiding a prescribed set of directions. -/
noncomputable section
open MeasureTheory Real Filter Finset
namespace C1.Frame
open WindowTail
variable {d n : ℕ} (F : Frame d n)

def restrictedWeight (A S : Sets n) := if S ⊆ A then Volume.prob F.v F.w S else 0
def pinnedWeight (i : Fin n) (T : Sets n) := if i ∈ T then Volume.prob F.v F.w T else 0

lemma restrictedWeight_nonneg (A S : Sets n) : 0 ≤ F.restrictedWeight A S := by
  unfold restrictedWeight
  split
  · exact Volume.prob_nonneg _ _ F.pos S
  · exact le_rfl

lemma pinnedWeight_nonneg (i : Fin n) (T : Sets n) : 0 ≤ F.pinnedWeight i T := by
  unfold pinnedWeight
  split
  · exact Volume.prob_nonneg _ _ F.pos T
  · exact le_rfl

lemma pinned_total (i : Fin n) : ∑ T, F.pinnedWeight i T = F.w i :=
  Volume.single _ _ F.unit F.tight i

lemma pinned_cost (i : Fin n) (p : Fin n → ℝ) :
    (∑ T, F.pinnedWeight i T * ∑ j ∈ T.erase i, p j) =
      F.w i * ∑ j, F.w j * (1-F.ov i j) * p j := by
  have hpair (j) :
      (∑ T, if j ∈ T.erase i then F.pinnedWeight i T else 0) =
        F.w i * F.w j * (1-F.ov i j) := by
    by_cases he : i = j
    · subst j; simp
    rw [show F.w i * F.w j * (1-F.ov i j) =
      ∑ T, if i ∈ T ∧ j ∈ T then Volume.prob F.v F.w T else 0 from
      (Volume.pair F.v F.w F.unit F.tight i j he).symm]
    apply sum_congr rfl
    intro T _
    simp [pinnedWeight,Ne.symm he,ite_and]
    split_ifs <;> rfl
  have hs (T : Sets n) : F.pinnedWeight i T * ∑ j ∈ T.erase i, p j =
      ∑ j, (if j ∈ T.erase i then F.pinnedWeight i T else 0)*p j := by
    simp only [ite_mul,zero_mul,Finset.sum_ite_mem,mul_sum, univ_inter]
  simp_rw [hs]
  rw [sum_comm,mul_sum]
  simp only [← sum_mul,hpair,mul_assoc]

lemma restricted_cost (A : Sets n) (p : Fin n → ℝ) (hm : 0 < Volume.survival F.v F.w A) :
    (∑ S, F.restrictedWeight A S * ∑ j ∈ S, p j) =
      Volume.survival F.v F.w A * ∑ j ∈ A, Volume.survivingInclusion F.v F.w A j * p j := by
  have hs (S : Sets n) : F.restrictedWeight A S * ∑ j ∈ S, p j =
      ∑ j ∈ A, (if S ⊆ A ∧ j ∈ S then Volume.prob F.v F.w S else 0)*p j := by
    by_cases h : S ⊆ A
    · simp [restrictedWeight,h,ite_mul,Finset.sum_ite_mem,mul_sum]
    · simp [restrictedWeight,h]
  simp_rw [hs]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← sum_mul,Volume.survivingInclusion,← mul_assoc,mul_div_cancel₀ _ hm.ne']

private lemma weighted_difference {α : Type} [Fintype α] (r s a b : α → ℝ) :
    (∑ i, r i * ∑ j, s j * (1-a i-b j)) =
    (∑ i, r i) * (∑ j, s j) - (∑ i, r i * a i) * (∑ j, s j)
      - (∑ i, r i) * (∑ j, s j * b j) := by
  simp only [mul_sub,mul_one,sum_sub_distrib,← sum_mul,← mul_assoc, mul_comm (∑ j, s j)]

lemma joint_cost (i : Fin n) (K : ℝ) (p : Fin n → ℝ)
    (hm : 0 < F.misses K i)
    (h₁ : (∑ j, F.w j * (1-F.ov i j) * p j) +
      (∑ j ∈ (F.closeSet K i)ᶜ, Volume.survivingInclusion F.v F.w (F.closeSet K i)ᶜ j *
        p j) ≤ 1/2) :
    F.w i * F.misses K i / 2 ≤
      ∑ S, F.restrictedWeight (F.closeSet K i)ᶜ S *
        ∑ T, F.pinnedWeight i T * (1-(∑ j ∈ S, p j) - ∑ j ∈ T.erase i, p j) := by
  rw [weighted_difference (F.restrictedWeight (F.closeSet K i)ᶜ) (F.pinnedWeight i)
    (fun S ↦ ∑ j ∈ S, p j) (fun T ↦ ∑ j ∈ T.erase i, p j)]
  have hs : ∑ S, F.restrictedWeight (F.closeSet K i)ᶜ S = F.misses K i := rfl
  rw [hs,F.pinned_total,F.restricted_cost _ p hm,F.pinned_cost]
  unfold misses at *
  linarith only [mul_le_mul_of_nonneg_left h₁ (mul_nonneg (F.pos i).le hm.le)]

end C1.Frame
