import C1.PairPolar

/-! From a signed lower bound at every point of a strip to a bound
on the integral of the two nonnegative rewards. -/
noncomputable section
open MeasureTheory Set Real
open scoped ENNReal
namespace C1.Tie

lemma signed_integral {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : Integrable f μ) {g : Ω → ℝ≥0∞}
    (h : ∀ᵐ x ∂μ, ENNReal.ofReal (f x) ≤ g x) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, g x ∂μ := by
  have hp : Integrable (fun x => max (f x) 0) μ := hf.sup (integrable_zero _ _ _)
  have he := ofReal_integral_eq_lintegral_ofReal hp (ae_of_all _ fun x => le_max_right _ _)
  have hh := integral_mono hf hp (fun x => le_max_left _ _)
  refine (ENNReal.ofReal_le_ofReal hh).trans (he.le.trans (lintegral_mono_ae ?_))
  filter_upwards [h] with x hx
  simpa using hx

lemma coord_integral (f : ℂ → ℝ) (r : ℝ) :
    (∫ α in theta, f (coord r α)) = (2 * π) * circleAverage f 0 (√r) := by
  have he := circleAverage_eq_integral_add (f := f) (c := 0) (R := √r) (-π)
  rw [intervalIntegral.integral_comp_add_right (fun θ => f (circleMap 0 (√r) θ)),
    zero_add,show 2*π + -π = π by ring,intervalIntegral.integral_of_le (by linarith [pi_pos]),
    smul_eq_mul] at he
  rw [he,mul_inv_cancel_left₀ (by positivity),integral_Ioc_eq_integral_Ioo]
  rfl

lemma angle_integral {f : ℂ → ℂ → ℝ} (hf : Continuous f.uncurry) (r C : ℝ) :
    (∫ α in theta, ∫ β in theta, f (coord r α) (coord r β) - C) =
      (2 * π)^2 * (angles f (√r) - C) := by
  have hi (a : ℂ) : IntegrableOn (fun β => f a (coord r β)) theta := by
    have hc := hf.comp (show Continuous (fun β => (a,coord r β)) by unfold coord circleMap; fun_prop)
    exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hc : IntegrableOn (fun α => circleAverage (f (coord r α)) 0 (√r)) theta := by
    have ht := (continuous_inner hf (√r)).comp (show Continuous (coord r) by
      unfold coord circleMap; fun_prop)
    exact (ht.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hC (t : ℝ) : IntegrableOn (fun _ => t) theta := integrableOn_const (by
    unfold theta; exact measure_Ioo_lt_top.ne)
  have hθ : volume.real theta = 2 * π := by
    rw [theta,Real.volume_real_Ioo, max_eq_left (by linarith [pi_pos])]; ring
  have he (a : ℂ) : (∫ β in theta, f a (coord r β) - C) =
      (2*π)*circleAverage (f a) 0 (√r) - (2*π)*C := by
    rw [integral_sub (hi a) (hC C),coord_integral,setIntegral_const,hθ,smul_eq_mul]
  simp_rw [he]
  rw [integral_sub (hc.const_mul (2*π)) (hC _),integral_const_mul,
    coord_integral (fun a => circleAverage (f a) 0 (√r)),setIntegral_const,hθ,smul_eq_mul]
  unfold angles
  ring

lemma angle_lower {f : ℂ → ℂ → ℝ} (hf : Continuous f.uncurry) (r C : ℝ)
    {g : ℝ → ℝ → ℝ≥0∞} (h : ∀ α β, ENNReal.ofReal (f (coord r α) (coord r β) - C) ≤ g α β) :
    ENNReal.ofReal ((2 * π)^2 * (angles f (√r) - C)) ≤
      ∫⁻ α in theta, ∫⁻ β in theta, g α β := by
  have hi (a : ℂ) : IntegrableOn (fun β => f a (coord r β)) theta := by
    have hc := hf.comp (show Continuous (fun β => (a,coord r β)) by unfold coord circleMap; fun_prop)
    exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hc : IntegrableOn (fun α => circleAverage (f (coord r α)) 0 (√r)) theta := by
    have ht := (continuous_inner hf (√r)).comp (show Continuous (coord r) by
      unfold coord circleMap; fun_prop)
    exact (ht.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hC (t : ℝ) : IntegrableOn (fun _ => t) theta := integrableOn_const (by
    unfold theta; exact measure_Ioo_lt_top.ne)
  have he (a : ℂ) : (∫ β in theta, f a (coord r β) - C) =
      (2*π)*circleAverage (f a) 0 (√r) - volume.real theta*C := by
    rw [integral_sub (hi a) (hC C),coord_integral,setIntegral_const,smul_eq_mul]
  have hj : IntegrableOn (fun α => ∫ β in theta, f (coord r α) (coord r β) - C) theta := by
    simp_rw [he]
    exact (hc.const_mul _).sub (hC _)
  rw [← angle_integral hf r C]
  let μ := volume.restrict theta
  refine signed_integral (μ := μ) (f := fun α => ∫ β in theta, f (coord r α) (coord r β) - C)
    (g := fun α => ∫⁻ β in theta, g α β) hj ?_
  refine ae_of_all μ fun α => ?_
  exact signed_integral (μ := μ) (f := fun β => f (coord r α) (coord r β) - C)
    (g := g α) ((hi _).sub (hC _)) (ae_of_all μ (h α))

lemma signed_strip {x w C : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ w) (hw' : w ≤ 1)
    {f : ℂ → ℂ → ℝ} (hf : Continuous f.uncurry)
    {g : ℂ → ℂ → ℝ≥0∞} (hg : Measurable g.uncurry)
    (h : ∀ r ∈ Ioc x (x+1), ∀ t ∈ Ioc 0 w, ∀ α β,
      ENNReal.ofReal (f (coord r α) (coord r β) - C) ≤ combined g r t α β) :
    ENNReal.ofReal (w * ((2 * π)^2 * ((∫ r in x..x+1, angles f (√r)) - C))) ≤
      8 * area x g := by
  let u := fun r => angles f (√r)
  have hc : Continuous u := (continuous_angles hf).comp continuous_sqrt
  have hu : IntegrableOn u (Ioc x (x+1)) := hc.integrableOn_Ioc
  have hk : IntegrableOn (fun _ => C) (Ioc x (x+1)) := integrableOn_const measure_Ioc_lt_top.ne
  have ht : IntegrableOn (fun r => w * ((2*π)^2 * (u r-C))) (Ioc x (x+1)) :=
    ((hu.sub hk).const_mul _).const_mul _
  have he : w * ((2 * π)^2 * ((∫ r in x..x+1, angles f (√r)) - C)) =
      ∫ r in Ioc x (x+1), w * ((2*π)^2 * (u r-C)) := by
    rw [intervalIntegral.integral_of_le (by linarith),integral_const_mul,integral_const_mul,
      integral_sub hu hk,setIntegral_const,Real.volume_real_Ioc_of_le (by linarith),smul_eq_mul]
    unfold u
    ring
  rw [he]
  refine le_trans ?_ (combined_le hx hw' hg)
  refine signed_integral ht ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := x) (b := x+1))] with r hr
  have hw₀ : volume.real (Ioc (0:ℝ) w) = w := by
    rw [Real.volume_real_Ioc_of_le hw,sub_zero]
  conv_lhs => rw [← hw₀,← smul_eq_mul,← setIntegral_const]
  refine signed_integral (μ := volume.restrict (Ioc 0 w))
    (f := fun _ => (2*π)^2 * (u r - C)) (integrableOn_const measure_Ioc_lt_top.ne) ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := w))] with t ht
  exact angle_lower hf r C (h r hr t ht)
end C1.Tie
