import C1.PairIntegral

/-! Second moments for the strip proof. The rotated difference of two
independent copies is square-integrable by direct conditioning. Applying
Jensen to one copy yields a dimension-free bound, without assuming a
fourth-moment formula. -/
noncomputable section
open MeasureTheory Matrix Real
namespace C1.Tie
variable {d : ℕ}

lemma lin_sq (v g : Vec d) : lin v g ^ 2 ≤ quad (proj v) g := by
  rw [quad_proj,lin, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _

private lemma bilinear (A : Mat d) :
    Integrable (fun p : Vec d × Vec d => quad (proj (A *ᵥ p.1)) p.2)
      ((gaussian d).prod (gaussian d)) ∧
    (∫ p : Vec d × Vec d, quad (proj (A *ᵥ p.1)) p.2
      ∂(gaussian d).prod (gaussian d)) = hs A ^ 2 := by
  let f := fun p : Vec d × Vec d => quad (proj (A *ᵥ p.1)) p.2
  have h : Integrable f ((gaussian d).prod (gaussian d)) := by
    have hm : Measurable f := by simp only [f,quad_proj]; unfold mulVec dotProduct; fun_prop
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun x => integrable_quad (proj (A *ᵥ x)), ?_⟩
    have hnorm (x y : Vec d) : ‖f (x,y)‖ = quad (proj (A *ᵥ x)) y := by
      simp only [f, quad_proj, Real.norm_eq_abs]
      exact abs_of_nonneg (sq_nonneg _)
    simp_rw [hnorm, integral_quad, tr_proj, mass_mul]
    exact integrable_quad _
  refine ⟨h, ?_⟩
  rw [integral_prod _ h]
  simp_rw [f, integral_quad, tr_proj, mass_mul, integral_quad, hs_sq_trace]

theorem independent_difference (A : Mat d) (hA : A.IsHermitian) :
    Integrable (fun p : Vec d × Vec d => (quad A p.1 - quad A p.2)^2)
      ((gaussian d).prod (gaussian d)) ∧
    (∫ p : Vec d × Vec d, (quad A p.1 - quad A p.2)^2 ∂(gaussian d).prod (gaussian d))
      ≤ 4 * hs A ^ 2 := by
  let f := fun p : Vec d × Vec d => (quad A p.1 - quad A p.2)^2
  let μ := (gaussian d).prod (gaussian d)
  obtain ⟨T,hT,hrot⟩ := pair_rotation d
  have hm : Measurable f := by unfold f quad mulVec dotProduct; fun_prop
  have he (p : Vec d × Vec d) : (f ∘ T) p ≤ 4 * quad (proj (A *ᵥ p.1)) p.2 := by
    simp only [Function.comp_apply,f,hrot A hA]
    linarith only [lin_sq (A *ᵥ p.1) p.2]
  have hi := (bilinear A).1.const_mul (4:ℝ)
  have ht : Integrable (f ∘ T) μ := by
    refine hi.mono' (hm.comp hT.measurable).aestronglyMeasurable ?_
    filter_upwards with p
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ (f ∘ T) p from sq_nonneg _)]
    exact he p
  refine ⟨(hT.integrable_comp hm.aestronglyMeasurable).mp ht, ?_⟩
  have h₀ : (∫ p, f p ∂μ) = ∫ p, (f ∘ T) p ∂μ := by
    have hh : AEStronglyMeasurable f (μ.map T) := hm.aestronglyMeasurable
    have he' := integral_map hT.measurable.aemeasurable hh
    rw [hT.map_eq] at he'
    exact he'
  refine h₀.le.trans ((integral_mono ht hi he).trans_eq ?_)
  rw [integral_const_mul,(bilinear A).2]

lemma scalar_sq_jensen {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Integrable f μ) (h2 : Integrable (fun x => f x ^ 2) μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by
  let c := ∫ x, f x ∂μ
  have h := integral_mono ((hf.const_mul (2*c)).sub (integrable_const (c^2))) h2
    (fun x => show 2*c*f x - c^2 ≤ f x^2 by linarith [sq_nonneg (f x - c)])
  simp only [Pi.sub_apply,integral_sub (hf.const_mul _) (integrable_const _),integral_const_mul,
    integral_const,probReal_univ,one_smul] at h
  unfold c at h
  linarith only [h]

theorem centered_sq (A : Mat d) (hA : A.IsHermitian) :
    Integrable (fun g => (quad A g - tr A)^2) (gaussian d) ∧
      (∫ g, (quad A g - tr A)^2 ∂gaussian d) ≤ 4 * hs A^2 := by
  obtain ⟨hi,h⟩ := independent_difference A hA
  have hb : ∀ᵐ x ∂gaussian d, (quad A x - tr A)^2 ≤
      ∫ y, (quad A x - quad A y)^2 ∂gaussian d := by
    filter_upwards [hi.prod_right_ae] with x hx
    have ht : Integrable (fun y => quad A x - quad A y) (gaussian d) :=
      (integrable_const _).sub (integrable_quad _)
    have hl := scalar_sq_jensen ht hx
    rw [integral_sub (integrable_const _) (integrable_quad A), integral_const,
      probReal_univ,one_smul,integral_quad] at hl
    exact hl
  have hs : Integrable (fun g => (quad A g - tr A)^2) (gaussian d) := by
    refine hi.integral_prod_left.mono' (by unfold quad mulVec dotProduct; fun_prop) ?_
    filter_upwards [hb] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hx
  exact ⟨hs,(integral_mono_ae hs hi.integral_prod_left hb).trans ((integral_prod _ hi).symm.le.trans h)⟩

end C1.Tie
