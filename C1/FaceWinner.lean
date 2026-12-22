import C1.MomentFormula
import C1.ErrorIntegralRest

/-! Replacing the face constraint by the measurable maximizer.
Any other column present in a positive-probability sample has a strictly
positive residual variance. -/
noncomputable section
open MeasureTheory Real Matrix Finset
namespace C1.Frame
variable {d n : ℕ} (F : Frame d n)

lemma no_pin_tie {i j : Fin n} (h : F.correlation i j < 1) (z : ℂ) (x : ℝ) :
    ∀ᵐ g ∂gaussian d, F.X (pin (F.v i) z g) j ≠ x := by
  let v := Volume.residual F.v i j
  have hp : 0 < mass v := by
    unfold v
    rw [mass, ← Volume.len_sq,Volume.residual_len F.v F.unit]
    change 0 < 1-F.correlation i j^2
    have : 0 ≤ F.correlation i j := norm_nonneg _
    nlinarith
  have he (g) : F.X (pin (F.v i) z g) j = ‖star v ⬝ᵥ g + (star (F.v j) ⬝ᵥ F.v i)*z‖^2 := by
    simp only [X,v,Volume.residual,pin,star_sub,star_smul,dotProduct_add,sub_dotProduct,
      dotProduct_smul,smul_dotProduct,smul_eq_mul,Complex.star_def]
    rw [← reverse_inner (F.v j) (F.v i)]
    congr 2; ring
  simp_rw [he]
  exact no_circle_atom hp _ _

variable [NeZero n]
lemma face_eq [NeZero d] (i : Fin n) (z : ℂ) (S : Sets n) (hp : 0 < Volume.prob F.v F.w S) :
    F.face i (‖z‖^2) z S =ᵐ[gaussian d] F.winSet i z S := by
  have hS : S.Nonempty := by
    by_contra! he; simp [Volume.prob,he,NeZero.ne' d] at hp
  have ht : ∀ᵐ g ∂gaussian d, ∀ j, i ∈ S → j ∈ S.erase i →
      F.X (pin (F.v i) z g) j ≠ ‖z‖^2 := by
    rw [ae_all_iff]
    intro j
    by_cases h : i ∈ S ∧ j ∈ S.erase i
    · exact (F.no_pin_tie (F.pair_used i j S h.1 h.2 hp) z _).mono (fun g hg _ _ => hg)
    · exact ae_of_all _ fun _ hi hj => False.elim (h ⟨hi,hj⟩)
  filter_upwards [ht] with g h
  let u := pin (F.v i) z g
  obtain ⟨hw,hm⟩ := F.wins hS u
  have hx : F.X u i = ‖z‖^2 := F.X_pin _ _ _
  constructor
  · intro ha
    change F.winner S u = i
    by_contra he
    have hj := mem_erase.mpr ⟨he,hw⟩
    exact h _ ha.1 hj (le_antisymm (ha.2 _ hj) (hx.symm.le.trans (hm i ha.1)))
  · intro he
    change F.winner S u = i at he
    rw [he] at hw hm
    exact ⟨hw,fun j hj => (hm j (mem_of_mem_erase hj)).trans hx.le⟩

lemma faceAmount_eq [NeZero d] (T : Mat d) (i : Fin n) (z : ℂ) :
    F.faceAmount T i (‖z‖^2) z =
      ∑ S, Volume.prob F.v F.w S * ∫ g in F.winSet i z S,
        F.field T i z (pin (F.v i) z g) ∂gaussian d := by
  refine sum_congr rfl fun S _ => ?_
  rcases (Volume.prob_nonneg F.v F.w F.pos S).eq_or_lt with h|h
  · simp [← h]
  · rw [setIntegral_congr_set (F.face_eq i z S h)]

end C1.Frame
