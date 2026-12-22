import C1.BLCutoff
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! Approximate measurable factors in [0,1] by positive, smooth factors.
An angle parametrization keeps the approximation uniformly in [0,1]. -/
noncomputable section
open Matrix MeasureTheory Real Finset Filter InnerProductSpace
open scoped ContDiff Topology
namespace C1.BL

lemma smooth_perturbation (f : ℂ → ℝ) (hd : ContDiff ℝ 1 f) (hs : HasCompactSupport f)
    (h₀ : ∀ z, 0 ≤ f z) (h₁ : ∀ z, f z ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : Test, ∀ z, T.f z = (f z + δ)/(1+δ) := by
  have hc := hd.continuous_fderiv (by norm_num)
  obtain ⟨C,hC⟩ := hc.bounded_above_of_compact_support (hs.fderiv ℝ)
  let D (z) := (1+δ)⁻¹ • (toDual ℝ ℂ).symm (fderiv ℝ f z)
  have hm : Continuous D :=
    (continuous_const (y := (1+δ)⁻¹)).smul ((toDual ℝ ℂ).symm.continuous.comp hc)
  have hn (z) : ‖D z‖ ≤ (1+δ)⁻¹*C := by
    unfold D
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (1+δ)⁻¹),
      LinearIsometryEquiv.norm_map]
    exact mul_le_mul_of_nonneg_left (hC z) (by positivity)
  have hdiff {γ : ℝ → ℂ} {v : ℂ} {t : ℝ} (hγ : HasDerivAt γ v t) :
      HasDerivAt (fun s => (f (γ s)+δ)/(1+δ)) (R (D (γ t)) v) t := by
    have h := (hd.differentiable (by norm_num) (γ t)).hasFDerivAt.comp_hasDerivAt t hγ
    rw [show R (D (γ t)) v = (fderiv ℝ f (γ t) v)/(1+δ) by
      unfold D
      rw [R_scale,← R_inner,toDual_symm_apply]; ring]
    exact (h.add_const _).div_const _
  refine ⟨⟨fun z => (f z+δ)/(1+δ),D,(1+δ)⁻¹*C,?_,hm.measurable,δ/(1+δ),by positivity,
    ?_,?_,hn,hdiff⟩,fun _ => rfl⟩
  · have := hd.continuous
    fun_prop
  · intro z
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (h₀ z)) (by positivity)
  · intro z
    exact (div_le_one (by positivity : 0 < 1+δ)).mpr (add_le_add (h₁ z) le_rfl)

lemma smooth_ae {f : ℂ → ℝ} (hf : Integrable f gaussianLine) :
    ∃ g : ℕ → ℂ → ℝ, (∀ k, HasCompactSupport (g k)) ∧ (∀ k, ContDiff ℝ 1 (g k)) ∧
      ∀ᵐ z ∂gaussianLine, Tendsto (fun k => g k z) atTop (𝓝 (f z)) := by
  have h := memLp_one_iff_integrable.mpr hf
  choose g hs hd he using fun k : ℕ => h.exist_eLpNorm_sub_le (by simp) le_rfl
    (by positivity : (0:ℝ) < 1/(k+1:ℝ))
  have hl : Tendsto (fun k => eLpNorm (g k-f) 1 gaussianLine) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun k : ℕ => ENNReal.ofReal (1/(k+1:ℝ))) atTop (𝓝 0) by
        simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      (fun _ => bot_le)
    intro k
    dsimp only
    rw [eLpNorm_sub_comm]
    exact he k
  obtain ⟨p,_,hp⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hl).exists_seq_tendsto_ae
  exact ⟨g ∘ p,fun k => hs _,fun k => (hd _).of_le (by simp),hp⟩

theorem approximate {f : ℂ → ℝ} (hf : Measurable f)
    (h₀ : ∀ z, 0 ≤ f z) (h₁ : ∀ z, f z ≤ 1) :
    ∃ T : ℕ → Test, ∀ᵐ z ∂gaussianLine, Tendsto (fun k => (T k).f z) atTop (𝓝 (f z)) := by
  let a (z) := arcsin (√(f z))
  have ha : Integrable a gaussianLine := by
    refine Integrable.of_bound (continuous_arcsin.measurable.comp
      (continuous_sqrt.measurable.comp hf)).aestronglyMeasurable (π/2) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs]
    exact abs_le.mpr (arcsin_mem_Icc _)
  obtain ⟨g,hs,hd,ht⟩ := smooth_ae ha
  have hb (k) : HasCompactSupport (fun z => sin (g k z)^2) := by
    apply (hs k).mono
    intro z hz
    change sin (g k z)^2 ≠ 0 at hz
    intro h
    simp [h] at hz
  choose T he using fun k : ℕ => smooth_perturbation _ ((hd k).sin.pow 2) (hb k)
    (fun _ => sq_nonneg _) (fun _ => sin_sq_le_one _)
    (by positivity : (0:ℝ) < 1/(k+1:ℝ))
  refine ⟨T,?_⟩
  filter_upwards [ht] with z hz
  have hp := ((continuous_sin.tendsto _).comp hz).pow 2
  have h : sin (a z)^2 = f z := by
    rw [show a z = _ from rfl,sin_arcsin (by linarith [sqrt_nonneg (f z)])
      (sqrt_le_one.mpr (h₁ z)),sq_sqrt (h₀ z)]
  have hδ := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  simpa only [he,Function.comp_apply,h,Pi.div_apply,add_zero,div_one] using!
    (hp.add hδ).div ((tendsto_const_nhds (x := (1:ℝ))).add hδ) (by norm_num)

end C1.BL

