import C1.FlipEvent
import C1.PairExclusion

/-! The fraction of samples surviving either test, conditional on an
ordered pair of indices. No independence of the remaining rows is used. -/
noncomputable section
open MeasureTheory Matrix Real Finset
namespace C1.Frame
open ErrorIntegral
variable {d n : ℕ} (F : Frame d n)

lemma pairMass_weight (i j : Fin n) : F.pairMass i j = F.w i * F.compressedWeight i j := by
  unfold pairMass compressedWeight
  have he : F.correlation i j ^ 2 = F.ov i j := rfl
  rw [he,mul_assoc]

lemma pair_used (i j : Fin n) (S : Sets n) (hi : i ∈ S) (hj : j ∈ S.erase i)
    (hp : 0 < Volume.prob F.v F.w S) : F.correlation i j < 1 := by
  obtain ⟨hji,hj⟩ := mem_erase.mp hj
  have h : 0 < F.pairMass i j := by
    change 0 < F.w i * F.w j * (1 - ‖star (F.v i) ⬝ᵥ F.v j‖^2)
    rw [← Volume.pair _ _ F.unit F.tight i j (Ne.symm hji)]
    refine hp.trans_le ?_
    have hx : (if i ∈ S ∧ j ∈ S then Volume.prob F.v F.w S else 0) =
        Volume.prob F.v F.w S := if_pos ⟨hi,hj⟩
    refine hx.symm.le.trans (single_le_sum (f := fun T =>
      if i ∈ T ∧ j ∈ T then Volume.prob F.v F.w T else 0) ?_ (mem_univ S))
    intro T _
    split <;> first | exact Volume.prob_nonneg _ _ F.pos _ | exact le_rfl
  have h' := pos_of_mul_pos_right (show 0 < F.w i*F.w j*(1-F.correlation i j^2) from h)
    (mul_nonneg (F.pos _).le (F.pos _).le)
  nlinarith

variable [NeZero n]

def survival (i j : Fin n) (z : ℂ) (g : Vec d) :=
  ∑ S, F.pairLaw i j S * (F.survive i z S).indicator (fun _ => (1:ℝ)) g

lemma survival_meas (i j : Fin n) (z : ℂ) : Measurable (F.survival i j z) :=
  Finset.measurable_fun_sum _ (fun S _ =>
    measurable_const.mul (measurable_const.indicator (F.survive_meas _ _ S)))

lemma survival_bounds {i j : Fin n} (h : F.correlation i j < 1) (z : ℂ) (g : Vec d) :
    0 ≤ F.survival i j z g ∧ F.survival i j z g ≤ 1 := by
  constructor
  · refine sum_nonneg fun S _ => mul_nonneg (F.pairLaw_nn h S) ?_
    simp [Set.indicator]; split <;> simp
  · refine le_trans ?_ (F.pairLaw_total h).le
    refine sum_le_sum fun S _ => mul_le_of_le_one_right (F.pairLaw_nn h S) ?_
    simp [Set.indicator]; split <;> simp

lemma survival_int {i j : Fin n} (h : F.correlation i j < 1) (z : ℂ) {f : Vec d → Vec d}
    (hm : Measurable f) : Integrable (fun g => F.survival i j z (f g)) (gaussian d) := by
  refine Integrable.of_bound ((F.survival_meas i j z).comp hm).aestronglyMeasurable 1
    (ae_of_all _ fun g => ?_)
  obtain ⟨hl,hu⟩ := F.survival_bounds h z (f g)
  rw [Real.norm_eq_abs,abs_of_nonneg hl]
  exact hu

end C1.Frame
