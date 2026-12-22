import C1.GaussianQuadratic

/-!
The size-biased Gaussian gives the sphere law without a separate independence
lemma for direction and radius. This realizes the parent of §2. Reweight the
Gaussian by |g|²/d, then project radially. The result is unitary invariant and
integrates every homogeneous quadratic score (including finite maxima) exactly.
-/

noncomputable section
open MeasureTheory Matrix Set
open scoped ENNReal
namespace C1

variable {d : ℕ}

private lemma mass_mbl : Measurable (mass (d := d)) := by
  unfold mass
  fun_prop

private lemma mass_nn (g : Vec d) : 0 ≤ mass g := by
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

private lemma mass_zero (g : Vec d) (hg : mass g = 0) : g = 0 := by
  funext i
  have hi : ‖g i‖ ^ 2 ≤ mass g :=
    Finset.single_le_sum (f := fun j => ‖g j‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  simpa using (hi.trans_eq hg).antisymm (sq_nonneg _)

private lemma mass_scale (g : Vec d) (r : ℝ) :
    mass ((r : ℂ) • g) = r ^ 2 * mass g := by
  simp [mass, Finset.mul_sum, norm_mul, mul_pow, Complex.norm_real]

variable [NeZero d]

/-- The choice on the zero vector is immaterial for the weighted law. -/
def gaussianRay (g : Vec d) : Sphere d :=
  ⟨if mass g = 0 then Pi.single 0 1 else (((Real.sqrt (mass g))⁻¹ : ℝ) : ℂ) • g, by
    split
    · simp [mass, Pi.single_apply, apply_ite norm, ite_pow]
    · rename_i h
      rw [mass_scale, inv_pow, Real.sq_sqrt (mass_nn g), inv_mul_cancel₀ h]⟩

theorem measurable_gaussianRay : Measurable (gaussianRay (d := d)) := by
  have hm := mass_mbl (d := d)
  apply Measurable.subtype_mk
  exact Measurable.ite (measurableSet_eq_fun hm measurable_const)
    measurable_const (by fun_prop)

def biasedGaussian (d : ℕ) : Measure (Vec d) :=
  (gaussian d).withDensity fun g => ENNReal.ofReal (mass g / d)

instance biasedGaussian_prob (d : ℕ) [NeZero d] : IsProbabilityMeasure (biasedGaussian d) where
  measure_univ := by
    rw [biasedGaussian, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal ((integrable_mass d).div_const (d : ℝ))
        (.of_forall fun g => div_nonneg (mass_nn g) (by positivity)),
      integral_div, integral_mass, div_self (Nat.cast_ne_zero.mpr (NeZero.ne d) : (d : ℝ) ≠ 0), ENNReal.ofReal_one]

def gaussianSphere (d : ℕ) [NeZero d] : Measure (Sphere d) :=
  (biasedGaussian d).map gaussianRay

instance gaussianSphere_prob (d : ℕ) [NeZero d] : IsProbabilityMeasure (gaussianSphere d) :=
  by unfold gaussianSphere; infer_instance

theorem gaussianSphere_integral (f : Sphere d → ℝ) (hf : Measurable f) :
    (∫ ψ, f ψ ∂gaussianSphere d) =
      ∫ g, (mass g / d) * f (gaussianRay g) ∂gaussian d := by
  have hm := mass_mbl (d := d)
  rw [gaussianSphere, integral_map measurable_gaussianRay.aemeasurable hf.aestronglyMeasurable,
    biasedGaussian, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [smul_eq_mul, ENNReal.toReal_ofReal (div_nonneg (mass_nn _) (Nat.cast_nonneg d))]

theorem gaussianSphere_uniform (d : ℕ) [NeZero d] : Uniform (gaussianSphere d) := by
  refine ⟨inferInstance, fun U hU => ?_⟩
  have hu := gaussian_unitary U hU
  have hmeas : Measurable (fun ψ : Sphere d => U.mulVec ψ.val) :=
    hu.measurable.comp measurable_subtypeVal
  ext s hs
  let f : Vec d → ℝ := s.indicator 1
  have hf : Measurable f := measurable_one.indicator hs
  have hm := mass_mbl (d := d)
  have ht := integral_map (μ := gaussian d) hu.measurable.aemeasurable
    (f := fun g => mass g / d * f (gaussianRay g).val) (by
      have := measurable_gaussianRay (d := d)
      fun_prop)
  rw [hu.map_eq] at ht
  rw [← measureReal_eq_measureReal_iff, ← integral_indicator_one hs, ← integral_indicator_one hs,
    integral_map hmeas.aemeasurable hf.aestronglyMeasurable,
    integral_map measurable_subtypeVal.aemeasurable hf.aestronglyMeasurable,
    gaussianSphere_integral (fun ψ : Sphere d => f (U.mulVec ψ.val)) (hf.comp hmeas),
    gaussianSphere_integral (fun ψ : Sphere d => f ψ.val) (hf.comp measurable_subtypeVal), ht]
  apply integral_congr_ae
  filter_upwards with g
  have hmU : mass (U.mulVec g) = mass g := gaussian_unitary_sumsq U hU g
  by_cases h : mass g = 0
  · simp [hmU, h]
  · simp [Function.comp_def, gaussianRay, hmU, h, Matrix.mulVec_smul]

/-- Includes the nonsmooth support function, since only measurability and
positive homogeneity of degree two are used. -/
theorem gaussianSphere_homogeneous (f : Vec d → ℝ) (hf : Measurable f)
    (hscale : ∀ (r : ℝ), 0 ≤ r → ∀ g : Vec d, f ((r : ℂ) • g) = r ^ 2 * f g) :
    (∫ ψ, f ψ.val ∂gaussianSphere d) = (∫ g, f g ∂gaussian d) / d := by
  rw [gaussianSphere_integral (fun ψ : Sphere d => f ψ.val) (hf.comp measurable_subtypeVal), ← integral_div]
  apply integral_congr_ae
  filter_upwards with g
  by_cases h : mass g = 0
  · have hz : f 0 = 0 := by simpa using hscale 0 le_rfl 0
    simp [h, mass_zero g h, hz, mass]
  · simp only [Function.comp_def, gaussianRay, if_neg h, hscale _ (inv_nonneg.mpr (Real.sqrt_nonneg (mass g))),
      inv_pow, Real.sq_sqrt (mass_nn g)]
    field_simp

theorem compact_gaussianSphere (d : ℕ) : CompactSpace (Sphere d) := by
  have hc : Continuous (mass (d := d)) := by unfold mass; fun_prop
  apply (isCompact_iff_compactSpace (s := {g : Vec d | mass g = 1})).mp
  refine (isCompact_closedBall (0 : Vec d) 1).of_isClosed_subset (isClosed_eq hc continuous_const) ?_
  intro g hg
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have hi : ‖g i‖ ^ 2 ≤ mass g :=
    Finset.single_le_sum (f := fun j => ‖g j‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  change mass g = 1 at hg
  nlinarith

private theorem gaussian_scale_quad (A : Mat d) (r : ℝ) (g : Vec d) :
    quad A ((r : ℂ) • g) = r ^ 2 * quad A g := by
  simp only [quad, mulVec_smul, star_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    Complex.star_def, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  ring

theorem gaussianSphere_quad (A : Mat d) :
    (∫ ψ, quad A ψ.val ∂gaussianSphere d) = tr A / d := by
  have hf : Measurable (quad A) := by unfold quad mulVec dotProduct; fun_prop
  rw [gaussianSphere_homogeneous _ hf (fun r _ g => gaussian_scale_quad A r g), integral_quad]

theorem gaussianSphere_peak {n : ℕ} [NeZero n] (A : Fin n → Mat d) :
    (∫ ψ, Finset.univ.sup' Finset.univ_nonempty (fun i => quad (A i) ψ.val) ∂gaussianSphere d) =
    (∫ g, Finset.univ.sup' Finset.univ_nonempty (fun i => quad (A i) g) ∂gaussian d) / d := by
  let f : Vec d → ℝ := fun g => Finset.univ.sup' Finset.univ_nonempty (fun i => quad (A i) g)
  have hf : Continuous f :=
    Continuous.finset_sup'_apply (f := fun i (g : Vec d) => quad (A i) g)
      Finset.univ_nonempty fun _ _ => by unfold quad mulVec dotProduct; fun_prop
  apply gaussianSphere_homogeneous f hf.measurable
  intro r _ g
  unfold f
  simp_rw [gaussian_scale_quad]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i hi => ?_
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j => quad (A j) g) hi) (sq_nonneg r)
  · obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j => quad (A j) g)
    rw [he]
    exact Finset.le_sup' (fun j => r ^ 2 * quad (A j) g) hi

end C1

