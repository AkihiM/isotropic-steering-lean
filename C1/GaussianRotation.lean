import C1.Gaussian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
Joint density, rotation invariance, standardization of arbitrary orthonormal
coordinates, and covariance. The real determinant factor drops out by total
mass one. This avoids a separate realification formula for complex determinants.
-/

noncomputable section
open MeasureTheory Matrix Real Set
open scoped ENNReal
namespace C1

variable {d : ℕ}

theorem gaussian_density (d : ℕ) :
    gaussian d = volume.withDensity (fun g : Vec d =>
      ENNReal.ofReal (exp (-(∑ i, ‖g i‖ ^ 2)) / π ^ d)) := by
  let f : ℂ → ℝ := fun z => exp (-(‖z‖ ^ 2)) / π
  have hf : Integrable f volume := integrable_of_integral_eq_one integral_gaussian_density
  have hpos (z : ℂ) : 0 ≤ f z := by dsimp [f]; positivity
  have hprod (g : Vec d) : exp (-(∑ i, ‖g i‖ ^ 2)) / π ^ d = ∏ i, f (g i) := by
    simp [f, Finset.prod_div_distrib, ← Real.exp_sum]
  unfold gaussian
  refine Measure.pi_eq ?_
  intro s hs
  have hi : Integrable (fun g : Vec d => ∏ i, f (g i))
      (Measure.pi (fun i : Fin d => (volume : Measure ℂ).restrict (s i))) :=
    Integrable.fintype_prod (f := fun _ => f) (fun i => hf.integrableOn)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), show (volume : Measure (Vec d)) =
      Measure.pi (fun _ : Fin d => (volume : Measure ℂ)) by rfl, Measure.restrict_pi_pi]
  simp_rw [hprod]
  rw [← ofReal_integral_eq_lintegral_ofReal hi
        (.of_forall fun g => Finset.prod_nonneg fun _ _ => hpos _),
      integral_fintype_prod_eq_prod (fun _ : Fin d => f),
      ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg hpos)]
  refine Finset.prod_congr rfl ?_
  intro i _
  rw [ofReal_integral_eq_lintegral_ofReal hf.integrableOn (.of_forall hpos), gaussianLine,
      withDensity_apply _ (hs i)]

/-- Every real-linear automorphism preserving the squared Euclidean length
preserves the complex Gaussian law. -/
theorem gaussian_linear (T : Vec d ≃ₗ[ℝ] Vec d)
    (hT : ∀ g, ∑ i, ‖T g i‖ ^ 2 = ∑ i, ‖g i‖ ^ 2) :
    MeasurePreserving T (gaussian d) (gaussian d) := by
  have hm : Measurable T := T.toLinearMap.continuous_of_finiteDimensional.measurable
  refine ⟨hm, ?_⟩
  let c := ENNReal.ofReal |(LinearMap.det T.toLinearMap)⁻¹|
  have hc : Measure.map T volume = c • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume T.isUnit_det'.ne_zero
  let f : Vec d → ℝ≥0∞ := fun g => ENNReal.ofReal (exp (-(∑ i, ‖g i‖ ^ 2)) / π ^ d)
  have hf : Measurable f := by unfold f; fun_prop
  have hp : Measure.map T (gaussian d) = c • gaussian d := by
    rw [gaussian_density]
    ext s hs
    rw [Measure.map_apply hm hs, Measure.smul_apply, withDensity_apply _ hs,
        withDensity_apply _ (hm hs), ← setLIntegral_smul_measure, ← hc, setLIntegral_map hs hf hm]
    simp only [f, hT]
  have h1 := congrArg (fun μ : Measure (Vec d) => μ Set.univ) hp
  simp [Measure.map_apply hm, Measure.smul_apply] at h1
  rw [hp, ← h1, one_smul]

theorem gaussian_unitary_sumsq (U : Matrix (Fin d) (Fin d) ℂ) (h : Uᴴ * U = 1) (g : Vec d) :
    ∑ i, ‖(U.mulVec g) i‖ ^ 2 = ∑ i, ‖g i‖ ^ 2 := by
  have hv (x : Vec d) : (↑(∑ i, ‖x i‖ ^ 2) : ℂ) = star x ⬝ᵥ x := by
    simp [dotProduct, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
      Complex.star_def]
  rw [← Complex.ofReal_inj, hv, hv, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h, one_mulVec]

theorem gaussian_unitary (U : Matrix (Fin d) (Fin d) ℂ) (h : Uᴴ * U = 1) :
    MeasurePreserving U.mulVec (gaussian d) (gaussian d) := by
  let T : Vec d ≃ₗ[ℂ] Vec d :=
    { U.mulVecLin with
      invFun := Uᴴ.mulVec
      left_inv := fun g => by
        change Uᴴ.mulVec (U.mulVec g) = g
        rw [mulVec_mulVec, h, one_mulVec]
      right_inv := fun g => by
        change U.mulVec (Uᴴ.mulVec g) = g
        rw [mulVec_mulVec, mul_eq_one_comm.mp h, one_mulVec] }
  exact gaussian_linear (T.restrictScalars ℝ) (gaussian_unitary_sumsq U h)

/-- Maximum in any orthonormal coordinate system. -/
theorem gaussian_unitary_max [NeZero d] (U : Matrix (Fin d) (Fin d) ℂ) (h : Uᴴ * U = 1) :
    (∫ g, Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin d => ‖(U.mulVec g) i‖ ^ 2) ∂gaussian d) = H d := by
  have hu := gaussian_unitary U h
  have hm := (gaussian_max_integrable d).aestronglyMeasurable
  rw [← integral_map hu.measurable.aemeasurable (show AEStronglyMeasurable
    (fun g : Vec d => Finset.univ.sup' Finset.univ_nonempty (fun i : Fin d => ‖g i‖ ^ 2))
      ((gaussian d).map U.mulVec) from hu.map_eq.symm ▸ hm), hu.map_eq, gaussian_max_mean]

theorem integrable_gaussian_cov (i j : Fin d) :
    Integrable (fun g => star (g i) * g j) (gaussian d) := by
  apply Integrable.mono' ((integrable_gaussian_coord i).add (integrable_gaussian_coord j))
    (by fun_prop)
  filter_upwards with g
  simp only [Pi.add_apply, norm_mul, norm_star]
  nlinarith [sq_nonneg (‖g i‖ - ‖g j‖), sq_nonneg ‖g i‖, sq_nonneg ‖g j‖]

private def gaussianFlip (i : Fin d) : Vec d ≃ₗ[ℝ] Vec d where
  toFun g j := if j = i then -g j else g j
  invFun g j := if j = i then -g j else g j
  left_inv g := by funext j; by_cases h : j = i <;> simp [h]
  right_inv g := by funext j; by_cases h : j = i <;> simp [h]
  map_add' x y := by funext j; by_cases h : j = i <;> simp [h, add_comm]
  map_smul' a x := by funext j; by_cases h : j = i <;> simp [h]

private theorem gaussianFlip_apply (i : Fin d) (g : Vec d) (j : Fin d) :
    gaussianFlip i g j = if j = i then -g j else g j := rfl

private theorem gaussianFlip_preserving (i : Fin d) :
    MeasurePreserving (gaussianFlip i) (gaussian d) (gaussian d) := by
  apply gaussian_linear
  intro g
  apply Finset.sum_congr rfl
  intro j _
  rw [gaussianFlip_apply]
  split <;> simp

theorem integral_gaussian_cov (i j : Fin d) :
    (∫ g, star (g i) * g j ∂gaussian d) = if i = j then 1 else 0 := by
  split
  · subst j
    simp_rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq, integral_complex_ofReal, integral_gaussian_coord,
      Complex.ofReal_one]
  · rename_i hij
    have hp := gaussianFlip_preserving i
    have hc := integral_map (μ := gaussian d) hp.measurable.aemeasurable
      (f := fun g : Vec d => star (g i) * g j) (by fun_prop)
    simp only [hp.map_eq, gaussianFlip_apply, if_true, if_neg (Ne.symm hij), star_neg,
      neg_mul, integral_neg] at hc
    linear_combination hc / 2

theorem integrable_gaussian_first (i : Fin d) :
    Integrable (fun g => g i) (gaussian d) := by
  apply Integrable.mono' ((integrable_gaussian_coord i).add (integrable_const (1 : ℝ)))
    ((measurable_pi_apply i).aestronglyMeasurable)
  filter_upwards with g
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖g i‖ - 1 / 2)]

theorem integral_gaussian_first (i : Fin d) : (∫ g, g i ∂gaussian d) = 0 := by
  have hp := gaussianFlip_preserving i
  have hc := integral_map (μ := gaussian d) hp.measurable.aemeasurable (f := fun g : Vec d => g i)
    ((measurable_pi_apply i).aestronglyMeasurable)
  simp only [hp.map_eq, gaussianFlip_apply, if_true, integral_neg] at hc
  linear_combination hc / 2

end C1

