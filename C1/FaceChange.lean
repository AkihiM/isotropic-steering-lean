import C1.Field
import C1.FlipResult

/-! The scalar term of the face integral survives sign reversal, the
linear term does not. Control the price of restoring the centered test. -/
noncomputable section
open MeasureTheory Matrix Real Finset
namespace C1.Frame
open ErrorIntegral Tie
variable {d n : ℕ} (F : Frame d n)

lemma clean_field (T : Mat d) (i : Fin n) (z : ℂ) (x : ℝ) :
    F.cleanMean i x (F.faceFn T i z) =
      ‖z‖^2 * quad T (F.v i) * F.cleanProb i x := by
  let c := ‖z‖^2 * quad T (F.v i)
  have he (S) : (∫ g in F.cleanSet i x S, F.faceFn T i z g ∂gaussian d) =
      c * ∫ _ in F.cleanSet i x S, (1:ℝ) ∂gaussian d := by
    simp_rw [F.faceFn_eq]
    rw [integral_add (integrable_const _) (lin_int _).integrableOn,F.clean_linear_zero,add_zero,
      setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,mul_one,mul_comm c]
  simp only [cleanProb,cleanMean,he,mul_left_comm (Volume.prob _ _ _) c,← mul_sum,← mul_div_assoc]
  rfl

variable [NeZero d] [NeZero n]

lemma field_change (T : Mat d) (i : Fin n) (z : ℂ) :
    (∫ g, ∑ S, F.changeValue i z (F.faceFn T i z) S g ∂gaussian d) / F.w i =
      F.faceAmount T i (‖z‖^2) z / F.w i -
        ‖z‖^2 * quad T (F.v i) * F.cleanProb i (‖z‖^2) := by
  have hf := F.faceFn_int T i z
  have hi (S) : Integrable (F.changeValue i z (F.faceFn T i z) S) (gaussian d) :=
    ((hf.indicator (F.winSet_meas _ _ _)).sub
      (hf.indicator (F.clean_meas _ _ _))).const_mul _
  rw [integral_finsetSum _ (fun S _ => hi S),← F.clean_field T i z,F.faceAmount_eq,
    cleanMean,← sub_div,← sum_sub_distrib]
  refine congrArg (fun r => r / F.w i) (sum_congr rfl fun S _ => ?_)
  unfold changeValue
  rw [integral_const_mul,integral_sub (hf.indicator (F.winSet_meas _ _ _))
    (hf.indicator (F.clean_meas _ _ _)),integral_indicator (F.clean_meas _ _ _),
    integral_indicator (F.winSet_meas _ _ _),mul_sub]
  rfl

lemma face_flip (hd : 2 ≤ d) (hL : 2 ≤ log d) (T : Mat d) {c C : ℝ}
    (hC : 0 < C) (h : F.FlipSmall c C) (i : Fin n) (z : ℂ) (hz : 0 < ‖z‖^2) :
    |F.faceAmount T i (‖z‖^2) z / F.w i - ‖z‖^2 * quad T (F.v i) * F.cleanProb i (‖z‖^2)| ≤
      720*C*flipConstant * (1+‖z‖^2)*len (T *ᵥ F.v i) * √(F.defect i) * core c d (‖z‖^2) := by
  have hn := len_nn (T *ᵥ F.v i)
  have hk : 0 < flipConstant := by linarith [flipConstant_ge]
  have hδ := delta_nonneg hd hz.le
  rw [← F.field_change,abs_div,abs_of_pos (F.pos i)]
  refine (F.weighted_sum hd hL hC h i z hz (by positivity) (F.faceFn_int T i z)
    (F.field_rms T i z)).trans ?_
  let m₀ := m d (‖z‖^2)
  have hm : 0 ≤ m₀ := by unfold m₀ m; positivity
  have h₁ : 1 + m₀ ≤ (1+m₀)^4 * (1+(1+‖z‖^2)/√(d:ℝ)) :=
    (le_self_pow₀ (by linarith) (by decide : (4:ℕ) ≠ 0)).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
  have hp := mul_le_mul_of_nonneg_left h₁ (show 0 ≤
    720*C*flipConstant*(1+‖z‖^2)*len (T *ᵥ F.v i)*√(F.defect i)*
      exp (-c*m₀)*delta d (‖z‖^2) by positivity)
  unfold core
  unfold m₀ at hp
  linarith only [hp]

end C1.Frame
