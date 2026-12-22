import C1.SmallFrame
import C1.WinnerPinned

/-! The winning probability is bounded by the small-maximum event after
pinning one coordinate. This completes the two estimates after Lemma 3. -/
noncomputable section
open Matrix MeasureTheory Real Finset Filter
namespace C1.Frame
open Volume
variable {d n : ℕ} (F : Frame d n)

lemma gram_single (i : Fin n) : gram F.v {i} = 1 := by
  ext a b
  have ha : a.val = i := mem_singleton.mp a.property
  have hb : b.val = i := mem_singleton.mp b.property
  rw [Matrix.one_apply,ite_eq_left (Subsingleton.elim a b)]
  simp only [Volume.gram,Matrix.of_apply,ha,hb,unit_dot F.v F.unit i]

lemma projected_single (i j : Fin n) :
    projected F.v {i} j = F.v j - (star (F.v i) ⬝ᵥ F.v j) • F.v i := by
  have hc : columns F.v {i} * (columns F.v {i})ᴴ = proj (F.v i) := by
    ext a b
    simp [proj,columns,Matrix.mul_apply,conjTranspose_apply,vecMulVec_apply]
  rw [projected,Q,F.gram_single,show ((1 : Matrix ({i} : Sets n) ({i} : Sets n) ℂ)⁻¹) = 1 by simp,Matrix.mul_one,hc,
    Matrix.sub_mulVec,Matrix.one_mulVec,proj_mul]

lemma pin_shifted (i j : Fin n) (z : ℂ) (g : Vec d) :
    star (F.v j) ⬝ᵥ pin (F.v i) z g =
      BL.score (projected F.v {i} j) g + z * (star (F.v j) ⬝ᵥ F.v i) := by
  rw [F.projected_single,BL.score,pin,star_sub,sub_dotProduct,star_smul,smul_dotProduct,
    dotProduct_add,dotProduct_smul,smul_eq_mul,smul_eq_mul,Complex.star_def,
    ← reverse_inner (F.v j) (F.v i)]
  ring

lemma inclusionMass_single (i : Fin n) : F.inclusionMass {i} = F.w i := by
  simpa only [inclusionMass,singleton_subset_iff] using single F.v F.w F.unit F.tight i

variable [NeZero d] [NeZero n]
def pinnedPoint (i : Fin n) (z : ℂ) (g : Vec d) := ∑ S, Volume.prob F.v F.w S *
    F.onWin i (fun _ => 1) S (pin (F.v i) z g)

omit [NeZero d] in
lemma pinnedPoint_mean (i : Fin n) (z : ℂ) :
    F.pinnedMean i (F.onWin i (fun _ => 1)) z = ∫ g, F.pinnedPoint i z g ∂gaussian d := by
  have hi (S : Sets n) : Integrable
      (fun g => F.onWin i (fun _ => 1) S (pin (F.v i) z g)) (gaussian d) := by
    have hs : MeasurableSet {g | F.winner S (pin (F.v i) z g) = i} :=
      measurableSet_eq_fun ((F.winner_measurable S).comp (F.pin_cont i z).measurable) measurable_const
    refine ((integrable_const (μ := gaussian d) (1:ℝ)).indicator hs).congr (ae_of_all _ fun g => ?_)
    by_cases h : F.winner S (pin (F.v i) z g) = i <;> simp [onWin,h]
  unfold pinnedPoint pinnedMean sampleMean
  rw [integral_finsetSum _ fun S _ => (hi S).const_mul (Volume.prob F.v F.w S)]
  simp only [integral_const_mul]

lemma pinnedPoint_le (i : Fin n) (z : ℂ) (g : Vec d) :
    F.pinnedPoint i z g ≤ F.smallMass {i} (‖z‖^2)
      (fun j => BL.score (projected F.v {i} j) g + z * (star (F.v j) ⬝ᵥ F.v i)) := by
  refine sum_le_sum fun S _ => ?_
  by_cases hS : S.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hS]
    simp [Volume.prob,(NeZero.ne d).symm]
  by_cases hw : F.winner S (pin (F.v i) z g) = i
  · obtain ⟨hm,hx⟩ := F.wins hS (pin (F.v i) z g)
    rw [hw] at hm hx
    rw [F.X_pin] at hx
    have he : {i} ⊆ S ∧ ∀ j ∈ S, j ∉ ({i} : Sets n) →
        ‖BL.score (projected F.v {i} j) g + z * (star (F.v j) ⬝ᵥ F.v i)‖^2 ≤ ‖z‖^2 := by
      refine ⟨singleton_subset_iff.mpr hm,fun j hj _ => ?_⟩
      rw [← F.pin_shifted]
      exact hx j hj
    simp only [onWin,ite_eq_left hw,mul_one,ite_eq_left he,le_refl]
  · rw [onWin,ite_eq_right hw,mul_zero]
    split
    · exact prob_nonneg _ _ F.pos _
    · exact le_rfl

theorem pinned_small : F.PinnedSmall (BL.kappa/2) (exp BL.kappa) := by
  intro i z
  have hK : (gram F.v {i}).det ≠ 0 := by rw [F.gram_single,det_one]; exact one_ne_zero
  rw [F.pinnedPoint_mean]
  refine (F.small_shifted {i} hK (fun j => z * (star (F.v j) ⬝ᵥ F.v i))
    (sq_nonneg _) (F.pinnedPoint_le i z)).trans_eq ?_
  rw [F.inclusionMass_single,card_singleton,Nat.cast_one,ErrorIntegral.m,
    sq (exp _),mul_assoc,← exp_add,← exp_add]
  congr 2
  ring

end C1.Frame
namespace C1
theorem uniform_small : UniformSmall := by
  refine ⟨BL.kappa/2,exp BL.kappa,half_pos BL.kappa_pos,exp_pos _,?_⟩
  filter_upwards [eventually_gt_atTop 0] with d hd n hn F
  have : NeZero d := ⟨hd.ne'⟩
  exact F.pinned_small

theorem uniform_winners : UniformWinners := uniform_winners_of_small uniform_small
end C1
