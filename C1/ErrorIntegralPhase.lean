import C1.ErrorIntegralDensity
import Mathlib.MeasureTheory.Integral.Prod

/-! Uniform integration of the pair density over the whole interpolation. -/
noncomputable section
open Real MeasureTheory Set
namespace C1.ErrorIntegral

def radial (u : ℝ) := (√u)⁻¹ * exp (-(1/4 : ℝ) * u)

lemma radial_nonneg (u : ℝ) : 0 ≤ radial u := by unfold radial; positivity

lemma radial_integrable : IntegrableOn radial (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow
    (show (-1:ℝ) < -(1/2) by norm_num) (show (0:ℝ) < 1 by norm_num)
    (show (0:ℝ) < 1/4 by norm_num)
  refine h.congr_fun ?_ measurableSet_Ioi
  intro u hu
  simp only [radial, Real.rpow_neg (mem_Ioi.mp hu).le, Real.sqrt_eq_rpow, Real.rpow_one]

lemma radial_on_segment {c x : ℝ} (hc : 0 ≤ c) (hc1 : c < 1) (hx : 0 < x) :
    IntegrableOn (fun r => x * radial (x * (1-r))) (Ioc 0 c) ∧
    (∫ r in Ioc 0 c, x * radial (x * (1-r))) ≤ ∫ t in Ioi 0, radial t := by
  have hx' : 0 < x * (1-c) := by exact mul_pos hx (by linarith)
  constructor
  · have ha : ContinuousOn (fun r => (x * radial (x * (1-r)))) (Icc 0 c) := by
      unfold radial
      apply continuousOn_const.mul
      apply ContinuousOn.mul _ (by fun_prop)
      apply ContinuousOn.inv₀ (by fun_prop)
      intro r hr
      exact (sqrt_pos.mpr (mul_pos hx (sub_pos.mpr (hr.2.trans_lt hc1)))).ne'
    exact (ha.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  · have hle : x * (1-c) ≤ x * (1-0) := mul_le_mul_of_nonneg_left
      (sub_le_sub_left hc 1) hx.le
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hc,
      intervalIntegral.integral_comp_sub_left (fun t => radial (x * t)) 1,
      ← smul_eq_mul, intervalIntegral.smul_integral_comp_mul_left,
      intervalIntegral.integral_of_le hle]
    exact setIntegral_mono_set radial_integrable (ae_of_all _ radial_nonneg)
      (Filter.Eventually.of_forall fun _ ht => hx'.trans ht.1)

def interpolationConst : ℝ := 2 * cap 1 (1/8) + √π/2 * (∫ u in Ioi 0, radial u)

theorem interpolationConst_pos : 0 < interpolationConst := by
  have hc := cap_pos 1 (by norm_num : 0 < (1/8:ℝ))
  have hi : 0 ≤ ∫ u in Ioi 0, radial u := integral_nonneg radial_nonneg
  unfold interpolationConst
  positivity

private lemma exponent {r c x : ℝ} (hrc : r ≤ c) (hx : 0 < x) :
    -x - x*(1-r)/2 ≤ -x + (-(1/8 : ℝ)*x*(1-c^2)) + (-(1/4 : ℝ)*(x*(1-r))) := by
  nlinarith only [mul_nonneg hx.le (sq_nonneg (1-c)), mul_le_mul_of_nonneg_left hrc hx.le]

lemma phase_bound {r c x : ℝ} (hr : 0 ≤ r) (hrc : r ≤ c) (hc : c < 1) (hx : 0 < x) :
    x * phase r x ≤ exp (-x) * exp (-(1/8 : ℝ)*x*(1-c^2)) *
      (2 * cap 1 (1/8) + √π/2 * (x * radial (x*(1-r)))) := by
  have ha := cap_pos 1 (by norm_num : 0 < (1/8:ℝ))
  have hb := radial_nonneg (x*(1-r))
  rcases le_total r (1/2) with h | h
  · have hxp : x * exp (-(1/8 : ℝ) * x) ≤ cap 1 (1/8) := by
      have ht := poly_exp 1 (by norm_num : (0:ℝ) < 1/8) hx.le
      rw [pow_one] at ht
      exact (mul_le_mul_of_nonneg_right (by linarith : x ≤ 1+x) (exp_pos _).le).trans ht
    have he : -4*x/3 ≤ -x + (-(1/8 : ℝ)*x*(1-c^2)) + (-(1/8 : ℝ)*x) := by
      nlinarith only [mul_nonneg hx.le (sq_nonneg c), hx]
    calc
      _ ≤ x * (2 * exp (-4*x/3)) := mul_le_mul_of_nonneg_left (phase_medium hx.le hr h) hx.le
      _ ≤ x * (2 * exp (-x + (-(1/8 : ℝ)*x*(1-c^2)) + (-(1/8 : ℝ)*x))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) zero_le_two) hx.le
      _ = exp (-x) * exp (-(1/8 : ℝ)*x*(1-c^2)) * (2 * (x * exp (-(1/8 : ℝ)*x))) := by
        rw [exp_add, exp_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hxp zero_le_two).trans
        (le_add_of_nonneg_right (by positivity))) (by positivity)
  · have h1 := phase_large hx h (hrc.trans_lt hc)
    have he := exp_le_exp.mpr (exponent hrc hx)
    calc
      _ ≤ x * (√π/2 * exp (-x - x*(1-r)/2) * (√(x*(1-r)))⁻¹) :=
        mul_le_mul_of_nonneg_left h1 hx.le
      _ ≤ x * (√π/2 * exp (-x + (-(1/8 : ℝ)*x*(1-c^2)) + (-(1/4 : ℝ)*(x*(1-r))))
          * (√(x*(1-r)))⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity)) hx.le
      _ = exp (-x) * exp (-(1/8 : ℝ)*x*(1-c^2)) * (√π/2 * (x * radial (x*(1-r)))) := by
        rw [exp_add, exp_add, radial]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)

theorem measurable_phase (x : ℝ) : Measurable (fun r => phase r x) := by
  have h : StronglyMeasurable (Function.uncurry (fun r θ => density r x θ)) := by
    apply Measurable.stronglyMeasurable
    simp only [density]
    fun_prop
  exact (h.integral_prod_right (ν := volume.restrict (Ioc (-π) π))).measurable.div_const _

theorem phase_integral {x c : ℝ} (hx : 0 < x) (hc : 0 ≤ c) (hc1 : c < 1) :
    IntegrableOn (fun r => x * phase r x) (Ioc 0 c) ∧
    (∫ r in Ioc 0 c, x * phase r x) ≤
      interpolationConst * exp (-x) * exp (-(1/8 : ℝ)*x*(1-c^2)) := by
  let K := exp (-x) * exp (-(1/8 : ℝ)*x*(1-c^2))
  let A := 2 * cap 1 (1/8)
  let B := √π/2
  let g := fun r => x * radial (x*(1-r))
  have hK : 0 ≤ K := by unfold K; positivity
  have hA : 0 ≤ A := mul_nonneg zero_le_two (cap_pos 1 (by norm_num)).le
  have hB : 0 ≤ B := by unfold B; positivity
  have he : IntegrableOn (fun _ => A) (Ioc 0 c) := integrableOn_const (by simp)
  have hg : IntegrableOn g (Ioc 0 c) := (radial_on_segment hc hc1 hx).1
  have hw : IntegrableOn (fun r => K * (A + B * g r)) (Ioc 0 c) :=
    (he.add (hg.const_mul B)).const_mul K
  have hl (r : ℝ) (hr : r ∈ Ioc 0 c) : 0 ≤ x * phase r x :=
    mul_nonneg hx.le (phase_nonneg hr.1.le (hr.2.trans_lt hc1) x)
  have hu (r : ℝ) (hr : r ∈ Ioc 0 c) : x * phase r x ≤ K * (A + B * g r) :=
    phase_bound hr.1.le hr.2 hc1 hx
  constructor
  · apply Integrable.mono' hw ((measurable_phase x).const_mul x).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (hl r hr)]
    exact hu r hr
  · refine (setIntegral_mono_of_nonneg hl hu hw).trans ?_
    rw [integral_const_mul, integral_add he (hg.const_mul B), integral_const_mul B g,
      setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hc, sub_zero]
    calc
      _ ≤ K * (A + B * ∫ u in Ioi 0, radial u) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_of_le_one_left hA hc1.le)
          (mul_le_mul_of_nonneg_left (radial_on_segment hc hc1 hx).2 hB)) hK
      _ = _ := by unfold interpolationConst K A B; ring

/-- The large-correlation integral in §6. In particular the constants work
for all 0 ≤ c < 1 without any uniform lower bound on 1-c. -/
theorem interpolation {x c : ℝ} (hx : 0 < x) (hc : 0 ≤ c) (hc1 : c < 1) :
    (∫ t in Ioc (0:ℝ) 1, c * x * phase (t*c) x) ≤
      interpolationConst * exp (-x) * exp (-(1/8 : ℝ)*x*(1-c^2)) := by
  simp_rw [mul_assoc c x]
  rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
    ← smul_eq_mul, intervalIntegral.smul_integral_comp_mul_right (fun r => x * phase r x) c,
    zero_mul, one_mul, intervalIntegral.integral_of_le hc]
  exact (phase_integral hx hc hc1).2

/-- After inserting the determinant factor, the large-pair estimate has the
same angular defect weight as in §3. -/
theorem weighted_large {d : ℕ} (hd : 2 ≤ d) {x c : ℝ} (hx : 0 < x)
    (hc : 1/2 ≤ c) (hc1 : c < 1) :
    (1-c^2) * (∫ t in Ioc (0:ℝ) 1, c * x * phase (t*c) x) ≤
    (4 * interpolationConst * (1 + cap 1 (1/8))) * exp (-x) *
      (c^2 * min 1 (log d * (1-c^2))) * delta d x := by
  have hc' : 0 ≤ c := by linarith
  have hw : 0 ≤ 1-c^2 := by nlinarith
  have hn := interpolationConst_pos
  have hL : 0 < log d := Real.log_pos (by exact_mod_cast show 1 < d by omega)
  have hδ := delta_nonneg hd hx.le
  have hcap := cap_pos 1 (show (0:ℝ) < 1/8 by norm_num)
  have hs : 0 ≤ min 1 (log d * (1-c^2)) := le_min zero_le_one (by positivity)
  have hi := large_absorb hd hx.le hw (by nlinarith) (show (0:ℝ) < 1/8 by norm_num)
  refine (mul_le_mul_of_nonneg_left (interpolation hx hc' hc1) hw).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hi (by positivity)).trans ?_
  calc
    _ ≤ 4*c^2 * (interpolationConst * exp (-x) *
        ((1 + cap 1 (1/8)) * min 1 (log d * (1-c^2)) * delta d x)) :=
      le_mul_of_one_le_left (by positivity) (by nlinarith)
    _ = _ := by ring
end C1.ErrorIntegral
