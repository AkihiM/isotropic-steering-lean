import C1.ResidualFrame
import C1.FlipChance

/-! Exact law of the reindexed residual sample. -/
noncomputable section
open Matrix Finset Real
namespace C1.Frame
variable {d n : ℕ} (F : Frame (d+1) n) (i : Fin n)

def extendSample (T : Sets (F.remaining i)) := insert i (T.map (F.keep i))

lemma keep_avoids (T : Sets (F.remaining i)) : i ∉ T.map (F.keep i) := by
  intro h
  obtain ⟨a,_,ha⟩ := mem_map.mp h
  exact F.keep_ne i a ha

lemma erase_extend (T : Sets (F.remaining i)) :
    (F.extendSample i T).erase i = T.map (F.keep i) :=
  erase_insert (F.keep_avoids _ _)

lemma extend_injective : Function.Injective (F.extendSample i) := by
  intro T R h
  have he := congrArg (fun S => S.erase i) h
  simp only [F.erase_extend] at he
  exact (Finset.map_injective _) he

lemma extend_support (S : Sets n) (hi : i ∈ S) (hp : 0 < Volume.prob F.v F.w S) :
    ∃ T, F.extendSample i T = S := by
  let T := univ.filter fun a => F.keep i a ∈ S
  have he : T.map (F.keep i) = S.erase i := by
    ext j
    rw [mem_erase,mem_map]
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨F.keep_ne i a,(mem_filter.mp ha).2⟩
    · rintro ⟨hne,hj⟩
      have h := F.pairMass_pos (F.pair_used i j S hi (mem_erase.mpr ⟨hne,hj⟩) hp)
      rw [F.pairMass_weight] at h
      obtain ⟨a,ha⟩ := F.keep_onto i j (pos_of_mul_pos_right h (F.pos i).le)
      exact ⟨a,mem_filter.mpr ⟨mem_univ _,ha.symm ▸ hj⟩,ha⟩
  exact ⟨T,by rw [extendSample,he,insert_erase hi]⟩

variable (V : Slice (F.v i))

lemma lower_gram (T : Sets (F.remaining i)) :
    (Volume.gram (F.compressedDirection i) (T.map (F.keep i))).det =
    (Volume.gram (F.lower i V).v T).det := by
  rw [← Matrix.det_submatrix_equiv_self (Finset.equivMap (F.keep i) T)]
  congr 1
  ext a b
  simp only [Volume.gram,lower,submatrix_apply,Matrix.of_apply,V.inner (F.residual_orth _ _)]
  rfl

lemma lower_prob (T : Sets (F.remaining i)) :
    Volume.prob (F.lower i V).v (F.lower i V).w T =
      Volume.prob F.v F.w (F.extendSample i T) / F.w i := by
  have hd : (Volume.gram F.v {i}).det ≠ 0 := by
    rw [Matrix.det_unique]
    simp [Volume.gram, Volume.unit_dot F.v F.unit]
  have h := Volume.conditional_normalized F.v F.w {i} (T.map (F.keep i)) hd
    F.pos F.tight (disjoint_singleton_left.mpr (F.keep_avoids i T))
  have hprod (j) : F.w j * (∑ a, ‖Volume.projected F.v {i} j a‖ ^ 2) =
      F.compressedWeight i j := (F.compressed_weight_eq _ _).symm
  simp only [singleton_subset_iff,Volume.single _ _ F.unit F.tight,card_map,card_singleton,
    singleton_union, hprod,prod_map, Nat.add_comm 1, Nat.add_right_cancel_iff] at h
  rw [extendSample,h]
  have he := F.lower_gram i V T
  unfold compressedDirection at he
  rw [he]; rfl

theorem lower_average (f : Sets n → ℝ) (hf : ∀ S, i ∉ S → f S = 0) :
    ∑ T, Volume.prob (F.lower i V).v (F.lower i V).w T * f (F.extendSample i T) =
      (∑ S, Volume.prob F.v F.w S * f S) / F.w i := by
  rw [sum_div]
  refine sum_of_injOn _ (F.extend_injective i).injOn (fun T _ => mem_univ _) ?_ ?_
  · intro S _ hs
    by_cases hi : i ∈ S
    · by_cases hp : 0 < Volume.prob F.v F.w S
      · obtain ⟨T,hT⟩ := F.extend_support i S hi hp
        exact False.elim (hs ⟨T,mem_univ _,hT⟩)
      · rw [le_antisymm (not_lt.mp hp) (Volume.prob_nonneg _ _ F.pos _), zero_mul,zero_div]
    · simp [hf S hi]
  · intro T _
    rw [F.lower_prob i V]
    ring

end C1.Frame
