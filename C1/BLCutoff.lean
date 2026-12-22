import C1.BL
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Dual

/-! A smooth majorant of the disk test. Comparing z and -z suffices
for a uniform lower bound on the failure mass over all translations. -/
noncomputable section
open Matrix MeasureTheory Real Finset Filter InnerProductSpace
namespace C1.BL

lemma smooth_test {c : ℂ} (b : ContDiffBump c) :
    ∃ T : Test, ∀ z, T.f z = (1+b z)/2 := by
  have hd : ContDiff ℝ 1 (b : ℂ → ℝ) := b.contDiff (n := 1)
  have hc := hd.continuous_fderiv (by norm_num)
  obtain ⟨C,hC⟩ := hc.bounded_above_of_compact_support (b.hasCompactSupport.fderiv ℝ)
  let D (z) := (1/2 : ℝ) • (toDual ℝ ℂ).symm (fderiv ℝ (b : ℂ → ℝ) z)
  have hm : Continuous D := (continuous_const (y := (1/2:ℝ))).smul ((toDual ℝ ℂ).symm.continuous.comp hc)
  have hn (z) : ‖D z‖ ≤ C/2 := by
    unfold D
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2),
      LinearIsometryEquiv.norm_map]
    linarith [hC z]
  have hdiff {γ : ℝ → ℂ} {v : ℂ} {t : ℝ} (hγ : HasDerivAt γ v t) :
      HasDerivAt (fun s => (1+b (γ s))/2) (R (D (γ t)) v) t := by
    have h := (hd.differentiable (by norm_num) (γ t)).hasFDerivAt.comp_hasDerivAt t hγ
    rw [show R (D (γ t)) v = (fderiv ℝ (b : ℂ → ℝ) (γ t) v)/2 by
      unfold D
      rw [R_scale,← R_inner,toDual_symm_apply]; ring]
    exact (h.const_add _).div_const _
  refine ⟨⟨fun z => (1+b z)/2,D,C/2,?_,hm.measurable,1/2,by norm_num,?_,?_,hn,hdiff⟩,fun _ => rfl⟩
  · have := hd.continuous
    fun_prop
  · intro z; linarith [b.nonneg (x := z)]
  · intro z; linarith [b.le_one (x := z)]

lemma neg_law : MeasurePreserving (fun z : ℂ => -z) gaussianLine gaussianLine := by
  refine ⟨by fun_prop,?_⟩
  rw [gaussianLine]
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs,withDensity_apply _ hs,
    withDensity_apply _ (measurable_neg hs)]
  have he := setLIntegral_map (μ := (volume : Measure ℂ)) (g := fun z => -z) hs
    (show Measurable (fun z : ℂ => ENNReal.ofReal (exp (-(‖z‖^2))/π)) by fun_prop)
    (by fun_prop)
  simpa using he.symm

lemma Test.int (T : Test) : Integrable T.f gaussianLine :=
  Integrable.of_bound T.meas.aestronglyMeasurable _ (ae_of_all _ T.norm_le)

lemma Test.mean_pos (T : Test) : 0 < ∫ z, T.f z ∂gaussianLine := by
  have h := integral_mono (integrable_const T.floor) T.int T.lower
  simp only [integral_const,probReal_univ,one_smul] at h
  exact T.pos.trans_le h

lemma Test.mean_le (T : Test) : (∫ z, T.f z ∂gaussianLine) ≤ 1 := by
  simpa using integral_mono T.int (integrable_const (1:ℝ)) T.upper

lemma Test.neg_integral (T : Test) :
    (∫ z, T.f (-z) ∂gaussianLine) = ∫ z, T.f z ∂gaussianLine := by
  rw [← integral_map neg_law.measurable.aemeasurable T.meas.aestronglyMeasurable,neg_law.map_eq]

lemma cutoff (c : ℂ) {x : ℝ} (hx : 0 ≤ x) :
    ∃ T : Test, (∀ z, 1/2 ≤ T.f z) ∧ (∀ z, ‖z-c‖^2 ≤ x → T.f z = 1) ∧
      log (∫ z, T.f z ∂gaussianLine) ≤ -(exp (-(x+2))/4) := by
  let b : ContDiffBump c := ⟨√(x+1),√(x+2),by positivity,by
    exact sqrt_lt_sqrt (by positivity) (by linarith)⟩
  obtain ⟨T,hT⟩ := smooth_test b
  refine ⟨T,?_,?_,?_⟩
  · intro z; rw [hT]; linarith [b.nonneg (x := z)]
  · intro z hz
    have hm : z ∈ Metric.closedBall c b.rIn := by
      rw [Metric.mem_closedBall,dist_eq_norm]
      exact le_sqrt_of_sq_le (hz.trans (by linarith : x ≤ x+1))
    rw [hT,b.one_of_mem_closedBall hm]
    norm_num
  have he (z : ℂ) (hz : √(x+2) ≤ ‖z-c‖) : T.f z = 1/2 := by
    rw [hT,b.zero_of_le_dist (by rw [dist_eq_norm]; exact hz),add_zero]
  have hset : MeasurableSet {z : ℂ | x+2 < ‖z‖^2} := by measurability
  let I (z : ℂ) := if x+2 < ‖z‖^2 then (1:ℝ) else 0
  have hi : Integrable I gaussianLine := (integrable_const _).indicator hset
  have hI : (∫ z, I z ∂gaussianLine) = exp (-(x+2)) := by
    have hh : (∫ z, I z ∂gaussianLine) = gaussianLine.real {z | x+2 < ‖z‖^2} :=
      integral_indicator_one hset
    rw [hh,Measure.real,gaussianLine_tail (by positivity),ENNReal.toReal_ofReal (exp_pos _).le]
  have hs (z) : T.f z + T.f (-z) ≤ 2 - (1/2)*I z := by
    unfold I
    split
    next hz =>
      have hh : √(x+2) ≤ ‖z‖ := sqrt_le_iff.mpr ⟨norm_nonneg _,hz.le⟩
      have hn : 2*‖z‖ ≤ ‖z-c‖ + ‖-z-c‖ := by
        have h := norm_sub_le (z-c) (-z-c)
        rw [show z-c-(-z-c) = (2:ℂ)*z by ring,norm_mul,Complex.norm_ofNat] at h
        exact h
      by_cases hm : √(x+2) ≤ ‖z-c‖
      · linarith [he z hm,T.upper (-z)]
      · linarith [he (-z) (by linarith),T.upper z]
    · linarith [T.upper z,T.upper (-z)]
  have hn : Integrable (fun z => T.f (-z)) gaussianLine :=
    neg_law.integrable_comp_of_integrable T.int
  have ha : Integrable (fun z => T.f z + T.f (-z)) gaussianLine := T.int.add hn
  have hb : Integrable (fun z => 2 - (1/2)*I z) gaussianLine :=
    (integrable_const _).sub (hi.const_mul _)
  have h := integral_mono ha hb hs
  rw [integral_add T.int hn,integral_sub (integrable_const _) (hi.const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul,hI,T.neg_integral] at h
  linarith [log_le_sub_one_of_pos T.mean_pos]

end C1.BL
