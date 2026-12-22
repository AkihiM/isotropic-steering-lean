import C1.FaceWinner
import C1.ErrorIntegralRotation
import C1.RadiusBound

/-! The signed density in §7 can also be recovered pointwise on every
positive radius. The tie rule can break rotational symmetry only on null sets. -/
noncomputable section
open MeasureTheory Matrix Real Set
open scoped ComplexConjugate
namespace C1.Frame
variable {d n : ℕ} [NeZero n] (F : Frame d n) (B : Fin n → Mat d)

lemma measurable_pinnedY (i : Fin n) : Measurable (F.pinnedY B i) := by
  unfold pinnedY pinnedMean sampleMean
  refine Finset.measurable_fun_sum _ fun S _ => Measurable.const_mul ?_ _
  have hu : Measurable (fun p : ℂ × Vec d => pin (F.v i) p.1 p.2) := by
    unfold pin dotProduct; fun_prop
  have h : Measurable (fun p : ℂ × Vec d =>
      F.onWin i (quad (B i)) S (pin (F.v i) p.1 p.2)) :=
    Measurable.ite (measurableSet_eq_fun ((F.winner_measurable S).comp hu) measurable_const)
      ((show Measurable (quad (B i)) by unfold quad mulVec dotProduct; fun_prop).comp hu)
      measurable_const
  exact h.stronglyMeasurable.integral_prod_right'.measurable

omit [NeZero n] in
lemma phase_quad (A : Mat d) (u : Vec d) {a : ℂ} (ha : ‖a‖ = 1) :
    quad A (a • u) = quad A u := by
  rw [quad,star_smul,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    ← mul_assoc, Complex.star_def,mul_comm (conj a) a,Complex.mul_conj,Complex.normSq_eq_norm_sq,ha,one_pow,
    Complex.ofReal_one,one_mul]
  rfl

lemma pinned_rotate [NeZero d] (i : Fin n) (z : ℂ) {a : ℂ} (ha : ‖a‖ = 1) :
    F.pinnedY B i (a*z) = F.pinnedY B i z := by
  unfold pinnedY pinnedMean sampleMean
  refine Finset.sum_congr rfl fun S _ => ?_
  rcases (Volume.prob_nonneg F.v F.w F.pos S).eq_or_lt with h|h
  · simp [← h]
  let f (b : ℂ) (g : Vec d) := (F.face i (‖b‖^2) b S).indicator
    (fun u => quad (B i) (pin (F.v i) b u)) g
  have he (b) : (∫ g, F.onWin i (quad (B i)) S (pin (F.v i) b g) ∂gaussian d) =
      ∫ g, f b g ∂gaussian d := by
    apply integral_congr_ae
    filter_upwards [F.face_eq i b S h] with g hg
    change (g ∈ F.face i (‖b‖^2) b S ↔ F.winner S (pin (F.v i) b g) = i) at hg
    simp only [f,Set.indicator,onWin,hg]
  rw [he,he,← integral_rotate (f (a*z)) ha]
  refine congrArg (fun r => Volume.prob F.v F.w S * r) (integral_congr_ae (.of_forall fun g => ?_))
  have hp : pin (F.v i) (a*z) (a • g) = a • pin (F.v i) z g := by
    rw [pin_formula,pin_formula,mulVec_smul,smul_add,smul_smul]
  have hx (j) : F.X (a • pin (F.v i) z g) j = F.X (pin (F.v i) z g) j := by
    simp only [X,dotProduct_smul,smul_eq_mul,norm_mul,ha,one_mul]
  simp only [f,Set.indicator,face,mem_ofPred_eq,hp,hx,norm_mul,ha,one_mul,phase_quad _ _ ha]
  split
  · exact (ite_eq_left (by assumption)).symm
  · exact (ite_eq_right (by assumption)).symm

theorem radial_pinned [NeZero d] (i : Fin n) (z : ℂ) :
    F.pinnedY B i (↑(√(‖z‖^2))) = F.pinnedY B i z := by
  rw [Real.sqrt_sq (norm_nonneg _)]
  by_cases hz : z = 0
  · simp [hz]
  have ha : ‖z / (‖z‖:ℂ)‖ = 1 := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hz)]
  have h := F.pinned_rotate B i (‖z‖:ℂ) ha
  rw [div_mul_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr hz)] at h
  exact h.symm

end C1.Frame
