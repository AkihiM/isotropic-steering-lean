import C1.GaussianDefs
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
The exponential tails, the exact extremal mean of the coordinates, and
the second moments in §2. The layer cake calculation integrates the derivative
of (1 - exp(-x))^(k+1)/(k+1) on the positive half-line.
-/

noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal

namespace C1

theorem integral_gaussian_density :
    (∫ z : ℂ, exp (-(‖z‖ ^ 2)) / π) = 1 := by
  rw [integral_div]
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := ℂ) (b := 1) zero_lt_one
  norm_num [Complex.finrank_real_complex] at h
  rw [h, div_self pi_ne_zero]

instance gaussianLine_prob : IsProbabilityMeasure gaussianLine where
  measure_univ := by
    rw [gaussianLine, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one integral_gaussian_density)
        (.of_forall fun _ => by dsimp; positivity),
      integral_gaussian_density, ENNReal.ofReal_one]

instance gaussian_prob (d : ℕ) : IsProbabilityMeasure (gaussian d) := by
  unfold gaussian
  infer_instance

private theorem radial_tail (t : ℝ) (ht : 0 ≤ t) :
    (∫ y in Ioi (Real.sqrt t), y * exp (-(y ^ 2))) = exp (-t) / 2 := by
  let g : ℝ → ℝ := fun y => -exp (-(y ^ 2)) / 2
  have hD : ∀ x ∈ Ici (Real.sqrt t), HasDerivAt g (x * exp (-(x ^ 2))) x := by
    intro x _
    convert (((((hasDerivAt_id' x).pow 2).neg).exp).neg).div_const 2 using 1
    norm_num
    ring
  have hlim : Tendsto g atTop (𝓝 0) := by
    have h := tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))
    simpa [g, Function.comp_def] using h.neg.div_const 2
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hD _ hlim]
  · simp [g, Real.sq_sqrt ht, neg_div]
  · intro x hx
    exact mul_nonneg ((Real.sqrt_nonneg _).trans (le_of_lt hx)) (exp_pos _).le

theorem gaussianLine_tail {t : ℝ} (ht : 0 ≤ t) :
    gaussianLine {z : ℂ | t < ‖z‖ ^ 2} = ENNReal.ofReal (exp (-t)) := by
  have hs : MeasurableSet {z : ℂ | t < ‖z‖ ^ 2} := by measurability
  rw [gaussianLine, withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal
      (integrable_of_integral_eq_one integral_gaussian_density).integrableOn
      (.of_forall fun _ => by dsimp; positivity)]
  congr 1
  let F : ℝ → ℝ := (Ioi (Real.sqrt t)).indicator fun y => exp (-(y ^ 2)) / π
  have hF : {z : ℂ | t < ‖z‖ ^ 2}.indicator (fun z => exp (-(‖z‖ ^ 2)) / π) =
      fun z : ℂ => F ‖z‖ := by
    ext z
    simp only [F, indicator, mem_setOf_eq, mem_Ioi, Real.sqrt_lt ht (norm_nonneg z)]
  rw [← integral_indicator hs, hF, integral_fun_norm_addHaar volume F,
    Measure.real, Complex.volume_ball, Complex.finrank_real_complex]
  have hr : (∫ y in Ioi (0 : ℝ), y ^ (2 - 1 : ℕ) • F y) =
      (∫ y in Ioi (Real.sqrt t), y * exp (-(y ^ 2))) / π := by
    simp only [show (2 - 1 : ℕ) = 1 by rfl, pow_one, smul_eq_mul, F,
      ← indicator_mul_right (Ioi (Real.sqrt t)) (fun y : ℝ => y)]
    rw [setIntegral_indicator measurableSet_Ioi,
      inter_eq_self_of_subset_right (Ioi_subset_Ioi (Real.sqrt_nonneg _))]
    simp_rw [← mul_div_assoc]
    rw [integral_div]
  rw [hr, radial_tail t ht]
  norm_num [nsmul_eq_mul, NNReal.coe_real_pi]
  field_simp

theorem gaussianLine_cdf {t : ℝ} (ht : 0 ≤ t) :
    gaussianLine {z : ℂ | ‖z‖ ^ 2 ≤ t} = ENNReal.ofReal (1 - exp (-t)) := by
  rw [show {z : ℂ | ‖z‖ ^ 2 ≤ t} = {z : ℂ | t < ‖z‖ ^ 2}ᶜ by ext; simp,
    prob_compl_eq_one_sub (by measurability), gaussianLine_tail ht,
    ENNReal.ofReal_sub _ (exp_pos _).le, ENNReal.ofReal_one]

theorem integral_gaussianLine_norm_sq :
    (∫ z : ℂ, ‖z‖ ^ 2 ∂gaussianLine) = 1 := by
  have hn : 0 ≤ᵐ[gaussianLine] (fun z => ‖z‖ ^ 2) :=
    .of_forall fun _ => sq_nonneg _
  rw [integral_eq_lintegral_of_nonneg_ae hn (by fun_prop),
    lintegral_eq_lintegral_meas_lt _ hn (by fun_prop)]
  have ht : (∫⁻ t in Ioi (0 : ℝ), gaussianLine {z | t < ‖z‖ ^ 2}) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (exp (-t)) :=
    setLIntegral_congr_fun measurableSet_Ioi fun _ ht => gaussianLine_tail (le_of_lt ht)
  rw [ht, ← integral_eq_lintegral_of_nonneg_ae
    (f := fun t => exp (-t)) (.of_forall fun _ => (exp_pos _).le) (by fun_prop)]
  simpa using integral_exp_neg_Ioi (0 : ℝ)

theorem integrable_gaussianLine_norm_sq :
    Integrable (fun z : ℂ => ‖z‖ ^ 2) gaussianLine :=
  integrable_of_integral_eq_one integral_gaussianLine_norm_sq

theorem integrable_gaussian_coord {d : ℕ} (i : Fin d) :
    Integrable (fun g => ‖g i‖ ^ 2) (gaussian d) :=
  integrable_comp_eval (μ := fun _ : Fin d => gaussianLine) (i := i)
    integrable_gaussianLine_norm_sq

theorem integral_gaussian_coord {d : ℕ} (i : Fin d) :
    (∫ g, ‖g i‖ ^ 2 ∂gaussian d) = 1 := by
  rw [gaussian, integral_comp_eval (μ := fun _ : Fin d => gaussianLine) (i := i)
    integrable_gaussianLine_norm_sq.aestronglyMeasurable]
  exact integral_gaussianLine_norm_sq

private theorem integral_geom_term (k : ℕ) :
    (∫ x in Ioi (0 : ℝ), (1 - exp (-x)) ^ k * exp (-x)) = ((k : ℝ) + 1)⁻¹ := by
  let G : ℝ → ℝ := fun x => (1 - exp (-x)) ^ (k+1) / (k + 1 : ℝ)
  have hD : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt G ((1 - exp (-x)) ^ k * exp (-x)) x := by
    intro x _
    convert (((hasDerivAt_id' x).neg.exp.const_sub 1).pow (k+1)).div_const (k + 1 : ℝ) using 1
    push_cast
    simp only [Pi.neg_apply, Nat.add_sub_cancel, mul_neg, mul_one, neg_neg]
    field_simp
  have hlim : Tendsto G atTop (𝓝 ((k : ℝ) + 1)⁻¹) := by
    have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_exp_neg_atTop_nhds_zero
    simpa [G, one_div] using (ht.pow (k+1)).div_const (k + 1 : ℝ)
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hD _ hlim]
  · simp [G]
  · intro x hx
    have hx' : 0 ≤ 1 - exp (-x) := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (le_of_lt hx)))
    exact mul_nonneg (pow_nonneg hx' _) (exp_pos _).le

theorem integral_exp_max_tail (d : ℕ) :
    (∫ x in Ioi (0 : ℝ), 1 - (1 - exp (-x)) ^ d) = H d := by
  have he (x : ℝ) :
      1 - (1 - exp (-x)) ^ d = ∑ k ∈ Finset.range d, (1 - exp (-x)) ^ k * exp (-x) := by
    rw [← Finset.sum_mul, ← geom_sum_mul_neg (1 - exp (-x)) d, sub_sub_cancel]
  simp_rw [he]
  rw [integral_finsetSum]
  · simp_rw [integral_geom_term]
    exact Finset.sum_range (fun k => ((k : ℝ) + 1)⁻¹)
  · intro k _
    apply Integrable.of_integral_ne_zero
    rw [integral_geom_term]
    positivity

theorem gaussian_max_cdf (d : ℕ) [NeZero d] {t : ℝ} (ht : 0 ≤ t) :
    gaussian d {g | Finset.univ.sup' Finset.univ_nonempty (fun i : Fin d => ‖g i‖ ^ 2) ≤ t} =
      ENNReal.ofReal ((1 - exp (-t)) ^ d) := by
  have h : {g : Vec d | Finset.univ.sup' Finset.univ_nonempty (fun i : Fin d => ‖g i‖ ^ 2) ≤ t} =
      Set.univ.pi (fun _ : Fin d => {z : ℂ | ‖z‖ ^ 2 ≤ t}) := by
    ext g
    simp [Set.mem_pi, Finset.sup'_le_iff]
  have hpos : 0 ≤ 1 - exp (-t) := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr ht))
  rw [h, gaussian, Measure.pi_pi, ENNReal.ofReal_pow hpos]
  simp [gaussianLine_cdf ht]

theorem gaussian_max_integrable (d : ℕ) [NeZero d] :
    Integrable (fun g => Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin d => ‖g i‖ ^ 2)) (gaussian d) := by
  have hc : Continuous (fun g : Vec d => Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin d => ‖g i‖ ^ 2)) :=
    Continuous.finset_sup'_apply (f := fun i (g : Vec d) => ‖g i‖ ^ 2)
      Finset.univ_nonempty fun _ _ => by fun_prop
  apply Integrable.mono' (integrable_finsetSum Finset.univ
    (fun i _ => integrable_gaussian_coord (d := d) i)) hc.aestronglyMeasurable
  filter_upwards with g
  rw [Real.norm_of_nonneg ((sq_nonneg ‖g 0‖).trans (Finset.le_sup'
    (fun i => ‖g i‖ ^ 2) (Finset.mem_univ 0)))]
  exact Finset.sup'_le _ _ fun i hi =>
    Finset.single_le_sum (f := fun i => ‖g i‖ ^ 2) (fun _ _ => sq_nonneg _) hi

/-- The exact maximum of d independent mean-one exponentials. -/
theorem gaussian_max_mean (d : ℕ) [NeZero d] :
    (∫ g, Finset.univ.sup' Finset.univ_nonempty (fun i : Fin d => ‖g i‖ ^ 2) ∂gaussian d) =
      H d := by
  rw [(gaussian_max_integrable d).integral_eq_integral_meas_lt
    (.of_forall fun g => (sq_nonneg ‖g 0‖).trans (Finset.le_sup'
      (fun i => ‖g i‖ ^ 2) (Finset.mem_univ 0))), ← integral_exp_max_tail]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro t ht
  have hc : Continuous (fun g : Vec d => Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin d => ‖g i‖ ^ 2)) :=
    Continuous.finset_sup'_apply (f := fun i (g : Vec d) => ‖g i‖ ^ 2)
      Finset.univ_nonempty fun _ _ => by fun_prop
  have hp : 0 ≤ 1 - exp (-t) := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (le_of_lt ht)))
  dsimp only
  rw [Measure.real, show {g : Vec d | t < Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin d => ‖g i‖ ^ 2)} =
      {g : Vec d | Finset.univ.sup' Finset.univ_nonempty (fun i : Fin d => ‖g i‖ ^ 2) ≤ t}ᶜ
        by ext; simp,
      prob_compl_eq_one_sub (measurableSet_le hc.measurable measurable_const),
      gaussian_max_cdf d (le_of_lt ht), ENNReal.toReal_sub_of_le (by
        rw [ENNReal.ofReal_le_one]
        exact pow_le_one₀ hp (sub_le_self _ (exp_pos _).le)) ENNReal.one_ne_top,
      ENNReal.toReal_one, ENNReal.toReal_ofReal (pow_nonneg hp _)]

end C1

