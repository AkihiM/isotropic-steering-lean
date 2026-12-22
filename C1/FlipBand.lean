import C1.FlipSum
import C1.RadialLaw

/-! A closed annulus includes any possible tie. Large correlations only
need a one-sided tail. Include the full quadratic cost 1+|U|² here, so
the same conditional L² argument works for both ranges. -/
noncomputable section
open MeasureTheory Set Real
namespace C1.ErrorIntegral
variable {d : ℕ}

def bandSet (d : ℕ) (x a : ℝ) :=
  if a ≤ rho d x then Icc ((1-4*a)*x) ((1+8*a)*x) else Ici (x*(1-a^2)/4)

lemma bandSet_meas (d : ℕ) (x a : ℝ) : MeasurableSet (bandSet d x a) := by
  unfold bandSet; split <;> measurability

def bandCost (d : ℕ) (x a : ℝ) := (bandSet d x a).indicator (fun t => 1+t)

lemma bandCost_meas (d : ℕ) (x a : ℝ) : Measurable (bandCost d x a) :=
  Measurable.indicator (by fun_prop) (bandSet_meas _ _ _)

lemma bandCost_int (d : ℕ) (x a : ℝ) :
    Integrable (fun z : ℂ => bandCost d x a (‖z‖^2)) gaussianLine := by
  refine (((integrable_const 1).add integrable_gaussianLine_norm_sq).indicator
    (show MeasurableSet ((fun z : ℂ => ‖z‖^2) ⁻¹' (bandSet d x a))
      from (show Measurable (fun z : ℂ => ‖z‖^2) by fun_prop) (bandSet_meas _ _ _))).congr (ae_of_all _ fun z => ?_)
  simp [bandCost,indicator]; rfl

lemma exp_linear_pos_integrable :
    IntegrableOn (fun t : ℝ => exp (-t)*(1+t)) (Ioi 0) :=
  (gaussianLine_radial_int (f := fun t => 1+t) (by fun_prop)).mp
    ((integrable_const _).add integrable_gaussianLine_norm_sq)

lemma band_small {x a : ℝ} (hx : 0 < x) (ha : 0 ≤ a) (ha' : (1+x)*a ≤ 1/10) :
    (∫ t in Icc ((1-4*a)*x) ((1+8*a)*x), exp (-t)*(1+t)) ≤
      72 * ((1+x)*a*x*exp (-x)) := by
  let s := Icc ((1-4*a)*x) ((1+8*a)*x)
  have hs : s ⊆ Ioi 0 := fun t h => lt_of_lt_of_le
    (mul_pos (by nlinarith : 0 < 1-4*a) hx) h.1
  have h (t) (ht : t ∈ s) : exp (-t)*(1+t) ≤ (3*exp (-x))*(2*(1+x)) := by
    obtain ⟨hl,hu⟩ := ht
    have he : exp (-t) ≤ 3*exp (-x) := by
      calc
        _ ≤ exp (1 + -x) := exp_le_exp.mpr (by nlinarith)
        _ ≤ _ := by
          rw [exp_add]
          exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp (Real.abs_exp_sub_one_le (by norm_num : |(1:ℝ)| ≤ 1))).2,abs_one (α := ℝ)]) (exp_pos _).le
    have ht' : 0 < t := hs ⟨hl,hu⟩
    exact mul_le_mul he (by nlinarith) (by linarith) (by positivity)
  refine (setIntegral_mono_on (exp_linear_pos_integrable.mono_set hs)
    integrableOn_const measurableSet_Icc h).trans_eq ?_
  rw [setIntegral_const,Real.volume_real_Icc,max_eq_left (by nlinarith),smul_eq_mul]
  ring

lemma band_large {u : ℝ} (hu : 0 ≤ u) :
    (∫ t in Ici u, exp (-t)*(1+t)) ≤ 72 * exp (-u/2) := by
  rw [integral_Ici_eq_integral_Ioi]
  have hh (t) (ht : t ∈ Ioi u) : exp (-t)*(1+t) ≤ cap 1 (1/2)*exp (-(1/2)*t) := by
    simpa only [tail,abs_of_nonneg (hu.trans (le_of_lt ht)),pow_one] using poly_tail 1 t
  refine (setIntegral_mono_on (exp_linear_pos_integrable.mono_set (Ioi_subset_Ioi hu))
    ((integrableOn_exp_mul_Ioi (by norm_num : -(1/2:ℝ) < 0) u).const_mul _)
    measurableSet_Ioi hh).trans ?_
  rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num : -(1/2:ℝ) < 0),
    show -(1/2 : ℝ)*u = -u/2 by ring]
  norm_num [cap]; linarith [exp_pos (-u/2)]

theorem band_integral (hd : 2 ≤ d) {x a : ℝ} (hx : 0 < x) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    (∫ z : ℂ, bandCost d x a (‖z‖^2) ∂gaussianLine) ≤ 72 * flipRate d x a := by
  rw [integral_gaussian_radius (bandCost_meas _ _ _)]
  have he (t : ℝ) : exp (-t) * bandCost d x a t =
      (bandSet d x a).indicator (fun r => exp (-r)*(1+r)) t := by
    simp [bandCost,indicator]
  simp_rw [he]
  rw [setIntegral_indicator (bandSet_meas _ _ _)]
  unfold bandSet flipRate
  split
  next h =>
    have hb := (mul_le_mul_of_nonneg_left h
      (by linarith : 0 ≤ 1+x)).trans (rho_range hd hx.le).2
    have hh : Icc ((1-4*a)*x) ((1+8*a)*x) ⊆ Ioi 0 := fun t ht => lt_of_lt_of_le
      (mul_pos (by nlinarith : 0 < 1-4*a) hx) ht.1
    rw [inter_eq_self_of_subset_right hh]
    exact band_small hx ha hb
  next =>
    have hu := div_nonneg (mul_nonneg hx.le (show 0 ≤ 1-a^2 by nlinarith))
      (show (0:ℝ) ≤ 4 by norm_num)
    rw [setIntegral_congr_set (show Ioi (0:ℝ) ∩ Ici (x*(1-a^2)/4) =ᵐ[volume]
      Ici (x*(1-a^2)/4) from by
        filter_upwards [Ioi_ae_eq_Ici (μ := (volume : Measure ℝ)) (a := 0)] with t ht
        simp only [Set.mem_inter_iff,ht, and_iff_right_iff_imp]
        exact fun ht' => hu.trans ht')]
    refine (band_large hu).trans_eq ?_
    congr 2; ring

end C1.ErrorIntegral
