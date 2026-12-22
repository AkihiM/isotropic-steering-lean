import C1.ErrorIntegralPhase

/-! Project the two-phase boundary integral onto the cosine of the phase difference.
The angular average over the common phase can be included in the function h. -/
noncomputable section
open Real MeasureTheory Set
namespace C1.ErrorIntegral

def angular (x r : ℝ) (h : ℝ → ℝ) :=
  (∫ θ in Ioc (-π) π, cos θ * density r x θ * h θ) / (2*π)

def flux (x a : ℝ) (h : ℝ → ℝ → ℝ) :=
  (1-a^2) * |∫ t in Ioc (0:ℝ) 1, a*x * angular x (t*a) (h t)|

lemma density_integrable (r x : ℝ) : IntegrableOn (density r x) (Ioc (-π) π) := by
  have h : Continuous (density r x) := by unfold density; fun_prop
  exact (h.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

lemma angular_basic {r x M : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) {h : ℝ → ℝ}
    (hh : ∀ θ ∈ Ioc (-π) π, |h θ| ≤ M) :
    |angular x r h| ≤ M * phase r x := by
  rw [angular, phase, abs_div, abs_of_pos (by positivity : 0 < 2*π), ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← integral_const_mul]
  refine abs_integral_le_integral_abs.trans <| setIntegral_mono_of_nonneg
    (fun θ _ => abs_nonneg _) ?_ ((density_integrable r x).const_mul M)
  intro θ hθ
  have h0 := density_nonneg hr hr1 x θ
  rw [abs_mul, abs_mul, abs_of_nonneg h0, mul_comm M]
  exact mul_le_mul (mul_le_of_le_one_left h0 (abs_cos_le_one θ)) (hh θ hθ)
    (abs_nonneg _) h0

lemma angle_constant_cancel (z : ℝ) :
    (∫ θ in Ioc (-π) π, cos θ * z) = 0 := by
  rw [integral_mul_const, ← intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π),
    integral_cos]
  simp

lemma angular_centered {g : ℝ → ℝ} {z A : ℝ} (hA : 0 ≤ A)
    (hu : ∀ θ ∈ Ioc (-π) π, |g θ - cos θ * z| ≤ A) :
    |(∫ θ in Ioc (-π) π, g θ) / (2*π)| ≤ A := by
  rw [abs_div, abs_of_pos (by positivity : 0 < 2*π), div_le_iff₀ (by positivity : 0 < 2*π)]
  by_cases hg : IntegrableOn g (Ioc (-π) π)
  · have hz : IntegrableOn (fun θ => cos θ * z) (Ioc (-π) π) :=
      ((continuous_cos.mul continuous_const).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self
    rw [← sub_zero (∫ θ in Ioc (-π) π, g θ), ← angle_constant_cancel z, ← integral_sub hg hz]
    refine abs_integral_le_integral_abs.trans <| (setIntegral_mono_of_nonneg
      (fun θ _ => abs_nonneg _) hu (integrableOn_const (by simp))).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith [pi_pos])]
    ring
  · rw [integral_undef hg, abs_zero]
    positivity

def discrepancy (d : ℕ) (x A : ℝ) :=
  x * exp (-x) * √(d * A) + ((rho d x)⁻¹)^2 * A

theorem angular_small {d : ℕ} (hd : 2 ≤ d) {x r a M ε z : ℝ} (hx : 0 < x)
    (hr : 0 ≤ r) (hra : r ≤ a) (ha : a ≤ rho d x) (hM : 0 ≤ M) (hε : 0 ≤ ε)
    {h : ℝ → ℝ} (hh : ∀ θ ∈ Ioc (-π) π, |h θ| ≤ M)
    (hz : ∀ θ ∈ Ioc (-π) π, |h θ - z| ≤ M * ε) :
    |angular x r h| ≤ M * exp (-2*x) * (18*(1+x)*a + ε) := by
  have ha' := hr.trans hra
  apply angular_centered (z := exp (-2*x)*z) (by positivity)
  intro θ hθ
  rw [mul_assoc, ← mul_sub, abs_mul]
  apply le_trans (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _))
  calc
    _ = |(density r x θ - exp (-2*x))* h θ + exp (-2*x)*(h θ - z)| := by
      congr 1
      ring
    _ ≤ |density r x θ - exp (-2*x)| * |h θ| + exp (-2*x)*|h θ - z| := by
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_mul, abs_mul, abs_of_pos (exp_pos _)]
    _ ≤ 18*(1+x)*a*exp (-2*x)*M + exp (-2*x)*(M*ε) := by
      apply add_le_add _ (mul_le_mul_of_nonneg_left (hz θ hθ) (exp_pos _).le)
      exact mul_le_mul ((density_small hd hx.le hr (hra.trans ha) θ).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hra (by positivity))
          (exp_pos _).le)) (hh θ hθ) (abs_nonneg _) (by positivity)
    _ = _ := by ring

lemma abs_unit_average {f : ℝ → ℝ} {u : ℝ} (hf : ∀ t ∈ Ioc (0:ℝ) 1, |f t| ≤ u) :
    |∫ t in Ioc (0:ℝ) 1, f t| ≤ u := by
  refine abs_integral_le_integral_abs.trans <| (setIntegral_mono_of_nonneg
    (fun t _ => abs_nonneg _) hf (integrableOn_const (by simp))).trans_eq ?_
  simp

/-- Direct exploitation of the factor 1-a² for a ≥ 1/2. -/
lemma flux_large {d : ℕ} (hd : 2 ≤ d) {x a M : ℝ} (hx : 0 < x)
    (ha : 1/2 ≤ a) (ha1 : a < 1) (hM : 0 ≤ M) {h : ℝ → ℝ → ℝ}
    (hh : ∀ t ∈ Ioc (0:ℝ) 1, ∀ θ ∈ Ioc (-π) π, |h t θ| ≤ M) :
    flux x a h ≤ M * ((4 * interpolationConst * (1 + cap 1 (1/8))) * exp (-x) *
      (a^2 * min 1 (log d * (1-a^2))) * delta d x) := by
  have ha0 : 0 ≤ a := by linarith
  have hf : IntegrableOn (fun t => a*x*phase (t*a) x) (Ioc (0:ℝ) 1) := by
    have hm : Measurable (fun t => a*x*phase (t*a) x) :=
      ((measurable_phase x).comp (measurable_id.mul_const a)).const_mul _
    apply Integrable.of_bound hm.aestronglyMeasurable (a*x*(1-a^2)⁻¹)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 := mul_nonneg ht.1.le ha0
    have hta := mul_le_of_le_one_left ha0 ht.2
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
      (phase_nonneg ht0 (hta.trans_lt ha1) _))]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [phase, div_le_iff₀ (by positivity : 0 < 2*π)]
    have hden : 0 < 1-(t*a)^2 := by nlinarith
    have hden' : 0 < 1-a^2 := by nlinarith
    have hθ (θ : ℝ) : density (t*a) x θ ≤ (1-a^2)⁻¹ := by
      have hcos := sub_nonneg.mpr (cos_le_one θ)
      have hzero : -2*x/(1+t*a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      unfold density
      apply le_trans (mul_le_of_le_one_right (by positivity)
        (exp_le_one_iff.mpr ((sub_le_self _ (by positivity)).trans hzero)))
      exact (inv_le_inv₀ hden hden').mpr (by nlinarith)
    refine (setIntegral_mono_of_nonneg (fun θ _ => density_nonneg ht0 (hta.trans_lt ha1) _ θ)
      (fun θ _ => hθ θ) (integrableOn_const (by simp))).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith [pi_pos])]
    ring
  have hbound (t) (ht : t ∈ Ioc (0:ℝ) 1) :
      |a*x*angular x (t*a) (h t)| ≤ M * (a*x*phase (t*a) x) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ a*x), mul_left_comm M]
    exact mul_le_mul_of_nonneg_left (angular_basic (mul_nonneg ht.1.le ha0)
      ((mul_le_of_le_one_left ha0 ht.2).trans_lt ha1) (hh t ht)) (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (weighted_large hd hx ha ha1) hM)
  rw [mul_left_comm M, ← integral_const_mul]
  exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans
    (setIntegral_mono_of_nonneg (fun _ _ => abs_nonneg _) hbound (hf.const_mul M))) (by nlinarith)
end C1.ErrorIntegral
