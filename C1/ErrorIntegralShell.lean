import C1.ErrorIntegralSmooth
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Smooth disk tests and their normalized radial boundary measures.
The approximation equals one up to the boundary, so the endpoint limits
require no assumption about atoms. -/

noncomputable section
open MeasureTheory Set Real Filter Finset
open scoped Topology
namespace C1.ErrorIntegral

def width (k : ℕ) : ℝ := 1 / ((k:ℝ)+1)
lemma width_pos (k : ℕ) : 0 < width k := by unfold width; positivity
lemma width_le (k : ℕ) : width k ≤ 1 := by
  rw [width, div_le_iff₀ (by positivity : 0 < (k:ℝ)+1)]
  simp

lemma width_limit : Tendsto width atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

def mollifier := deriv smoothTransition

@[fun_prop] lemma mollifier_cont : Continuous mollifier :=
  (@smoothTransition.contDiff 1).continuous_deriv (by simp)

lemma mollifier_nonneg (x : ℝ) : 0 ≤ mollifier x := smoothTransition.monotone.deriv_nonneg

lemma mollifier_zero {x : ℝ} (h : x ∉ Icc (0:ℝ) 1) : mollifier x = 0 := by
  rcases not_and_or.mp h with hx | hx
  · have he : smoothTransition =ᶠ[𝓝 x] fun _ => 0 :=
      (gt_mem_nhds (not_le.mp hx)).mono fun _ hu => smoothTransition.zero_of_nonpos hu.le
    exact he.deriv_eq.trans (deriv_const _ _)
  · have he : smoothTransition =ᶠ[𝓝 x] fun _ => 1 :=
      (lt_mem_nhds (not_le.mp hx)).mono fun _ hu => smoothTransition.one_of_one_le hu.le
    exact he.deriv_eq.trans (deriv_const _ _)

lemma mollifier_has (x : ℝ) : HasDerivAt smoothTransition (mollifier x) x :=
  ((@smoothTransition.contDiff 1).differentiable (by simp) x).hasDerivAt

lemma mollifier_integral : (∫ s in Ioc (0:ℝ) 1, mollifier s) = 1 := by
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => mollifier_has x)
      (mollifier_cont.intervalIntegrable _ _), smoothTransition.one, smoothTransition.zero, sub_zero]

lemma mollifier_cap : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖mollifier x‖ ≤ B := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (mollifier_cont.continuousOn (s := Icc (0:ℝ) 1))
  refine ⟨B,(norm_nonneg _).trans (hB 0 ⟨le_rfl,zero_le_one⟩), fun x => ?_⟩
  by_cases hx : x ∈ Icc (0:ℝ) 1
  · exact hB x hx
  rw [mollifier_zero hx, norm_zero]
  exact (norm_nonneg _).trans (hB 0 ⟨le_rfl,zero_le_one⟩)

def shell (x : ℝ) (k : ℕ) : Test where
  val s := 1 - smoothTransition ((s-x)/width k)
  slope s := -(mollifier ((s-x)/width k) / width k)
  K := 2 * mollifier_cap.choose / width k * √(x+width k)
  K0 := mul_nonneg (div_nonneg (mul_nonneg (by norm_num) mollifier_cap.choose_spec.1)
    (width_pos _).le) (sqrt_nonneg _)
  has s := by
    have h := (mollifier_has ((s-x)/width k)).comp s
      (((hasDerivAt_id' s).sub_const x).div_const (width k))
    simpa only [Function.comp_def, ← mul_div_assoc, mul_one] using! h.const_sub 1
  slope_cont := by fun_prop
  bound z := by
    exact (abs_of_nonneg (sub_nonneg.mpr (smoothTransition.le_one _))).trans_le
      (sub_le_self _ (smoothTransition.nonneg _))
  grad_bound z := by
    by_cases hz : (‖z‖^2 - x)/width k ∈ Icc (0:ℝ) 1
    · have hu : ‖z‖^2 ≤ x + width k := by
        linarith [(div_le_iff₀ (width_pos k)).mp hz.2]
      rw [norm_smul, norm_mul, norm_neg, norm_div, Real.norm_eq_abs (width k),
        abs_of_pos (width_pos k), Real.norm_eq_abs 2, abs_of_pos (by norm_num : (0:ℝ)<2),
        ← mul_div_assoc]
      exact mul_le_mul (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mollifier_cap.choose_spec.2 _) (by norm_num)) (width_pos _).le)
        (le_sqrt_of_sq_le hu) (norm_nonneg _) (div_nonneg
          (mul_nonneg (by norm_num) mollifier_cap.choose_spec.1) (width_pos _).le)
    rw [mollifier_zero hz, zero_div, neg_zero, mul_zero, zero_smul, norm_zero]
    exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) mollifier_cap.choose_spec.1)
      (width_pos _).le) (sqrt_nonneg _)

lemma shell_limit (x : ℝ) (z : ℂ) :
    Tendsto (fun k => (shell x k).disk z) atTop (𝓝 (if ‖z‖^2 ≤ x then 1 else 0)) := by
  apply tendsto_const_nhds.congr'
  by_cases hz : ‖z‖^2 ≤ x
  · refine .of_forall fun k => ?_
    simp [hz, Test.disk, shell, smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz) (width_pos k).le)]
  · filter_upwards [width_limit.eventually (gt_mem_nhds (sub_pos.mpr (not_le.mp hz)))] with k hk
    simp [hz, Test.disk, shell, smoothTransition.one_of_one_le
      ((le_div_iff₀ (width_pos k)).mpr (by simpa using hk.le))]

end C1.ErrorIntegral
