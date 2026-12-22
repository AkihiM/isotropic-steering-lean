import C1.ProjectionLaw

/-! Integrating the conditional winner bounds over the pinned coordinate.
The squared radius has exactly the exponential law of mean one. -/
noncomputable section
open MeasureTheory Real Set
namespace C1

theorem gaussianLine_sq_map :
    Measure.map (fun z : ℂ => ‖z‖^2) gaussianLine =
      (volume.restrict (Ioi 0)).withDensity (fun x : ℝ => ENNReal.ofReal (exp (-x))) := by
  refine Measure.ext_of_Iic _ _ fun a => ?_
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic,withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic,inter_comm,Ioi_inter_Iic]
  change gaussianLine {z : ℂ | ‖z‖^2 ≤ a} = _
  rcases le_total 0 a with ha|ha
  · have hi := (integrableOn_exp_neg_Ioi 0).mono_set (show Ioc 0 a ⊆ Ioi 0 from fun x h => h.1)
    rw [gaussianLine_cdf ha,← ofReal_integral_eq_lintegral_ofReal hi
      (.of_forall fun x => (exp_pos _).le),← Ioi_sdiff_Ioi,
      setIntegral_sdiff measurableSet_Ioi (integrableOn_exp_neg_Ioi 0) (Ioi_subset_Ioi ha),
      integral_exp_neg_Ioi,integral_exp_neg_Ioi,neg_zero,exp_zero]
  · rcases ha.eq_or_lt with rfl|ha'
    · rw [gaussianLine_cdf le_rfl]; simp
    have he : {z : ℂ | ‖z‖^2 ≤ a} = ∅ :=
      eq_empty_of_forall_notMem (fun z h => (not_lt.mpr h) (ha'.trans_le (sq_nonneg _)))
    simp [he,Ioc_eq_empty_of_le ha]

lemma gaussianLine_radial_int {f : ℝ → ℝ} (hf : Measurable f) :
    Integrable (fun z : ℂ => f (‖z‖^2)) gaussianLine ↔
      IntegrableOn (fun x => exp (-x) * f x) (Ioi 0) := by
  change Integrable (f ∘ (fun z : ℂ => ‖z‖^2)) gaussianLine ↔ _
  rw [← integrable_map_measure hf.aestronglyMeasurable (by fun_prop),gaussianLine_sq_map,
    integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp)]
  simp only [ENNReal.toReal_ofReal (exp_pos _).le,smul_eq_mul,IntegrableOn]

lemma integral_gaussian_radius {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ z : ℂ, f (‖z‖^2) ∂gaussianLine) = ∫ x in Ioi 0, exp (-x) * f x := by
  rw [← integral_map (by fun_prop : AEMeasurable (fun z : ℂ => ‖z‖^2) gaussianLine)
    hf.aestronglyMeasurable, gaussianLine_sq_map,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  simp only [ENNReal.toReal_ofReal (exp_pos _).le,smul_eq_mul]


theorem measurePreserving_gaussian_radius :
    MeasurePreserving (fun z : ℂ => ‖z‖^2) gaussianLine
      ((volume.restrict (Ioi (0:ℝ))).withDensity fun x => ENNReal.ofReal (Real.exp (-x))) :=
  ⟨by fun_prop,gaussianLine_sq_map⟩

end C1
