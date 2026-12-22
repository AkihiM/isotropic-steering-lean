import C1.BLApprox
import C1.ProjectionLaw
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Gaussian Brascamp–Lieb for all bounded, nonnegative, measurable factors.
Weights equal to zero are allowed, with the convention x^0 = 1 even at zero. -/
noncomputable section
open Matrix MeasureTheory Real Finset Filter
open scoped Topology
namespace C1.BL
variable {d n : ℕ}

lemma power_product (f w : Fin n → ℝ) (hf : ∀ i, 0 < f i) :
    ∏ i, f i ^ w i = exp (∑ i, w i * log (f i)) := by
  rw [exp_sum]
  exact prod_congr rfl fun i _ => by rw [rpow_def_of_pos (hf i),mul_comm]

lemma Family.zero_angle (F : Family d n) (g : Vec d) :
    (∏ i, (F.T i).f (score (F.v i) g) ^ F.w i) = F.J 0 g := by
  rw [power_product _ _ (fun i => (F.T i).pos.trans_le ((F.T i).lower _))]
  simp [J,total,Test.P,mix]

theorem Family.product_bound (F : Family d n) :
    (∫ g, ∏ i, (F.T i).f (score (F.v i) g) ^ F.w i ∂gaussian d) ≤
      ∏ i, (∫ z, (F.T i).f z ∂gaussianLine) ^ F.w i := by
  have h (g) := power_product (fun i => (F.T i).f (score (F.v i) g)) F.w
    (fun i => (F.T i).pos.trans_le ((F.T i).lower _))
  simp_rw [h]
  rw [power_product _ _ (fun i => (F.T i).mean_pos)]
  exact F.inequality

lemma Test.mean_limit (f : ℂ → ℝ) (T : ℕ → Test)
    (ht : ∀ᵐ z ∂gaussianLine, Tendsto (fun k => (T k).f z) atTop (𝓝 (f z))) :
    Tendsto (fun k => ∫ z, (T k).f z ∂gaussianLine) atTop
      (𝓝 (∫ z, f z ∂gaussianLine)) :=
  tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun k => (T k).meas.aestronglyMeasurable) (integrable_const _)
    (fun k => ae_of_all _ (T k).norm_le) ht

theorem unit_interval (v : Fin n → Vec d) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, w i ≠ 0 → mass (v i) = 1)
    (hb : ∀ g : Vec d, ∑ i, w i * ‖score (v i) g‖^2 ≤ mass g)
    (f : Fin n → ℂ → ℝ) (hm : ∀ i, Measurable (f i)) (h₀ : ∀ i z, 0 ≤ f i z)
    (h₁ : ∀ i z, f i z ≤ 1) :
    (∫ g, ∏ i, f i (score (v i) g) ^ w i ∂gaussian d) ≤
      ∏ i, (∫ z, f i z ∂gaussianLine) ^ w i := by
  choose T ht using fun i => approximate (hm i) (h₀ i) (h₁ i)
  let F (k : ℕ) : Family d n := ⟨v,w,hw,hu,hb,fun i => T i k⟩
  have hp (i) : ∀ᵐ g ∂gaussian d, Tendsto (fun k => (T i k).f (score (v i) g) ^ w i) atTop
      (𝓝 (f i (score (v i) g) ^ w i)) := by
    by_cases hi : w i = 0
    · simp [hi]
    have h : MeasurePreserving (score (v i)) (gaussian d) gaussianLine := measure_inner (hu i hi)
    filter_upwards [h.quasiMeasurePreserving.ae (ht i)] with g hg
    exact ((Real.continuous_rpow_const (hw i)).tendsto _).comp hg
  have hl : Tendsto (fun k => ∫ g, (F k).J 0 g ∂gaussian d) atTop
      (𝓝 (∫ g, ∏ i, f i (score (v i) g) ^ w i ∂gaussian d)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
    · exact fun k => ((F k).J_meas _).aestronglyMeasurable
    · exact integrable_const _
    · exact fun k => ae_of_all _ fun g => by
        rw [Real.norm_eq_abs,abs_of_pos ((F k).J_pos _ _)]
        exact (F k).J_le _ _
    filter_upwards [ae_all_iff.mpr hp] with g hg
    simp_rw [← Family.zero_angle]
    exact tendsto_finsetProd _ fun i _ => hg i
  have hr : Tendsto (fun k => ∏ i, (∫ z, (T i k).f z ∂gaussianLine) ^ w i) atTop
      (𝓝 (∏ i, (∫ z, f i z ∂gaussianLine) ^ w i)) :=
    tendsto_finsetProd _ fun i _ => ((Real.continuous_rpow_const (hw i)).tendsto _).comp
      (Test.mean_limit _ _ (ht i))
  refine le_of_tendsto_of_tendsto' hl hr fun k => ?_
  have h := (F k).product_bound
  simp_rw [Family.zero_angle] at h
  exact h

/-- Equation (BL) of §3. The Bessel bound suffices in place of exact tightness. -/
theorem gaussian_inequality (v : Fin n → Vec d) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, w i ≠ 0 → mass (v i) = 1)
    (hb : ∀ g : Vec d, ∑ i, w i * ‖score (v i) g‖^2 ≤ mass g)
    (f : Fin n → ℂ → ℝ) (hm : ∀ i, Measurable (f i)) (h₀ : ∀ i z, 0 ≤ f i z)
    (h₁ : ∀ i, ∃ M, ∀ z, f i z ≤ M) :
    (∫ g, ∏ i, f i (score (v i) g) ^ w i ∂gaussian d) ≤
      ∏ i, (∫ z, f i z ∂gaussianLine) ^ w i := by
  choose M hM using h₁
  let c (i) := max (M i) 1
  have hc (i) : 0 < c i := lt_max_of_lt_right zero_lt_one
  have hp : 0 < ∏ i, c i ^ w i := prod_pos fun i _ => rpow_pos_of_pos (hc i) _
  have h := unit_interval v w hw hu hb (fun i z => f i z / c i)
    (fun i => (hm i).div_const _) (fun i z => div_nonneg (h₀ _ _) (hc _).le)
    (fun i z => (div_le_one (hc i)).mpr ((hM i z).trans (le_max_left _ _)))
  have hn (i) : 0 ≤ ∫ z, f i z ∂gaussianLine := integral_nonneg (h₀ i)
  simp_rw [integral_div,Real.div_rpow (h₀ _ _) (hc _).le,Real.div_rpow (hn _) (hc _).le,
    prod_div_distrib,integral_div] at h
  exact (div_le_div_iff_of_pos_right hp).mp h

lemma gaussian_integrable (v : Fin n → Vec d) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (f : Fin n → ℂ → ℝ) (hm : ∀ i, Measurable (f i)) (h₀ : ∀ i z, 0 ≤ f i z)
    (h₁ : ∀ i, ∃ M, ∀ z, f i z ≤ M) :
    Integrable (fun g => ∏ i, f i (score (v i) g) ^ w i) (gaussian d) ∧
      ∀ i, Integrable (f i) gaussianLine := by
  choose M hM using h₁
  constructor
  · refine Integrable.of_bound ?_ (∏ i, M i ^ w i) (ae_of_all _ fun g => ?_)
    · exact (Finset.measurable_fun_prod _ fun i _ =>
        (Real.continuous_rpow_const (hw i)).measurable.comp
          ((hm i).comp (score_meas (v i)))).aestronglyMeasurable
    · have h (i) : 0 ≤ f i (score (v i) g) ^ w i := rpow_nonneg (h₀ i _) _
      rw [Real.norm_eq_abs,abs_of_nonneg (prod_nonneg fun i _ => h i)]
      exact prod_le_prod₀ (fun i _ => h i) fun i _ => rpow_le_rpow (h₀ i _) (hM i _) (hw i)
  · intro i
    refine Integrable.of_bound (hm i).aestronglyMeasurable (M i) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (h₀ i z)]
    exact hM i z

theorem gaussian_tight (v : Fin n → Vec d) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, mass (v i) = 1)
    (ht : ∑ i, (w i : ℂ) • proj (v i) = 1)
    (f : Fin n → ℂ → ℝ) (hm : ∀ i, Measurable (f i)) (h₀ : ∀ i z, 0 ≤ f i z)
    (h₁ : ∀ i, ∃ M, ∀ z, f i z ≤ M) :
    (∫ g, ∏ i, f i (star (v i) ⬝ᵥ g) ^ w i ∂gaussian d) ≤
      ∏ i, (∫ z, f i z ∂gaussianLine) ^ w i := by
  refine gaussian_inequality v w hw (fun i _ => hu i) (fun g => ?_) f hm h₀ h₁
  rw [← quad_one g,← ht,quad_sum]
  simp only [quad_smul,quad_proj,score,le_refl]

end C1.BL

