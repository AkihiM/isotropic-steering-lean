import C1.ErrorIntegralArea

/-! Real polar coordinates turn the annular boundary integrals into a
fixed compact integral with radial coordinate in [0,1]. -/
noncomputable section
open Real MeasureTheory Set Filter
namespace C1.ErrorIntegral

def circle (x θ : ℝ) : ℂ := (√x:ℂ) * Complex.exp (θ*Complex.I)

@[fun_prop] lemma circle_cont : Continuous (fun p : ℝ × ℝ => circle p.1 p.2) := by
  unfold circle; fun_prop

lemma circle_norm (x θ : ℝ) : ‖circle x θ‖ = √x := by
  simp [circle, Complex.norm_exp_ofReal_mul_I, Real.norm_eq_abs]

def ringPoint (x : ℝ) (k : ℕ) (p : ℝ × ℝ) : ℂ :=
  circle (x + width k * p.1) p.2

def box := Icc (0:ℝ) 1 ×ˢ Icc (-π) π
def weight (p : ℝ × ℝ) := mollifier p.1 / (2*π)
def average (f : ℝ × ℝ → ℝ) := ∫ p in box, weight p * f p

lemma box_compact : IsCompact box := isCompact_Icc.prod isCompact_Icc
lemma box_meas : MeasurableSet box := box_compact.measurableSet

@[fun_prop] lemma weight_cont : Continuous weight := by unfold weight; fun_prop
@[fun_prop] lemma ringPoint_cont (x : ℝ) (k : ℕ) : Continuous (ringPoint x k) := by
  unfold ringPoint circle; fun_prop

lemma box_integral (f : ℝ × ℝ → ℝ) (hf : Continuous f) (a b : ℝ) :
    (∫ p in Icc a b ×ˢ Icc (-π) π, f p) =
      ∫ θ in Ioc (-π) π, ∫ r in Ioc a b, f (r,θ) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    ← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  apply integral_prod_symm
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

lemma average_angle {f : ℝ → ℝ} (hf : Continuous f) :
    average (fun p => f p.2) = (∫ θ in Ioc (-π) π, f θ) / (2*π) := by
  rw [average, box, box_integral _ (by fun_prop), ← integral_div]
  refine integral_congr_ae (.of_forall fun θ => ?_)
  simp only [weight, integral_mul_const, integral_div, mollifier_integral]
  ring

lemma radial_change {x : ℝ} (hx : 0 < x) (k : ℕ) (θ : ℝ)
    (f : ℂ → ℝ) (hf : Continuous f) :
    (∫ r in Ioc (√x) (√(x+width k)),
      r * (mollifier ((r^2-x)/width k) / width k / π *
        f ((r:ℂ) * Complex.exp (θ*Complex.I)))) =
      ∫ s in Ioc (0:ℝ) 1, weight (s,θ) * f (ringPoint x k (s,θ)) := by
  let H (r : ℝ) := (r^2-x)/width k
  let D (r : ℝ) := 2*r/width k
  let G (s : ℝ) := weight (s,θ) * f (ringPoint x k (s,θ))
  have hd (r : ℝ) : HasDerivAt H (D r) r := by
    simpa [H,D] using ((((hasDerivAt_id' r).pow 2).sub_const x).div_const (width k))
  have hw := width_pos k
  have hb : √x ≤ √(x+width k) := sqrt_le_sqrt (by linarith)
  have he := intervalIntegral.integral_comp_mul_deriv
    (a := √x) (b := √(x+width k)) (g := G) (fun r _ => hd r)
    (by unfold D; fun_prop) (by unfold G; fun_prop)
  have h0 : H (√x) = 0 := by simp [H, Real.sq_sqrt hx.le]
  have h1 : H (√(x+width k)) = 1 := by
    unfold H
    rw [Real.sq_sqrt (by positivity), add_sub_cancel_left, div_self hw.ne']
  rw [h0,h1,intervalIntegral.integral_of_le hb,intervalIntegral.integral_of_le zero_le_one] at he
  refine Eq.trans ?_ he
  refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
  have hr' := (Real.sqrt_nonneg _).trans hr.1.le
  have hu : x + width k * H r = r^2 := by
    unfold H
    rw [mul_div_cancel₀ _ hw.ne', add_sub_cancel]
  simp only [Function.comp_apply, G, weight, ringPoint, hu, circle, Real.sqrt_sq hr']
  unfold H D
  ring

lemma polar_restrict {x : ℝ} (hx : 0 < x) (k : ℕ) (f : ℂ → ℝ) :
    shellAverage x k f = ∫ p in Icc (√x) (√(x+width k)) ×ˢ Icc (-π) π,
      p.1 * (mollifier ((p.1^2-x)/width k) / width k / π *
        f ((p.1:ℂ)*Complex.exp (p.2*Complex.I))) := by
  let Φ (p : ℝ × ℝ) := p.1 * (mollifier ((p.1^2-x)/width k) / width k / π *
      f ((p.1:ℂ)*Complex.exp (p.2*Complex.I)))
  have he : shellAverage x k f =
      ∫ p in Ioi (0:ℝ) ×ˢ Ioo (-π) π, Φ p := by
    rw [shellAverage, ← Complex.integral_comp_polarCoord_symm, polarCoord_target]
    simp only [Φ, shellDensity, Complex.norm_polarCoord_symm, sq_abs, smul_eq_mul]
    simp only [Complex.polarCoord_symm_apply, Complex.exp_ofReal_mul_I]
  have hw := width_pos k
  let U := Icc (√x) (√(x+width k)) ×ˢ Ioo (-π) π
  have he' : (∫ p in U, Φ p) = ∫ p in Ioi (0:ℝ) ×ˢ Ioo (-π) π, Φ p := by
    have hs : U ⊆ Ioi (0:ℝ) ×ˢ Ioo (-π) π := fun p hp => ⟨(sqrt_pos.mpr hx).trans_le hp.1.1, hp.2⟩
    have hu : MeasurableSet U := measurableSet_Icc.prod measurableSet_Ioo
    suffices h : (∫ p in U, Φ p ∂volume.restrict (Ioi (0:ℝ) ×ˢ Ioo (-π) π)) =
        ∫ p in Ioi (0:ℝ) ×ˢ Ioo (-π) π, Φ p by
      rwa [Measure.restrict_restrict hu, inter_eq_self_of_subset_left hs] at h
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp h
    have h0 : 0 ≤ p.1 := (mem_Ioi.mp hp.1).le
    have hz : (p.1^2-x)/width k ∉ Icc (0:ℝ) 1 := by
      intro ha
      apply h
      have hb := (le_div_iff₀ hw).mp ha.1
      have hc := (div_le_iff₀ hw).mp ha.2
      exact ⟨⟨(Real.sqrt_le_iff.mpr ⟨h0, by linarith⟩), le_sqrt_of_sq_le (by linarith)⟩, hp.2⟩
    simp [Φ, mollifier_zero hz]
  rw [he, ← he']
  unfold U
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
    Measure.restrict_congr_set (Ioo_ae_eq_Ioc.trans Ioc_ae_eq_Icc)]

theorem shell_average {x : ℝ} (hx : 0 < x) (k : ℕ) {f : ℂ → ℝ} (hf : Continuous f) :
    shellAverage x k f = average (fun p => f (ringPoint x k p)) := by
  rw [polar_restrict hx, box_integral _ (by fun_prop), average, box, box_integral _ (by fun_prop)]
  exact integral_congr_ae (.of_forall fun θ => radial_change hx k θ f hf)

end C1.ErrorIntegral
