import C1.PairTieEstimate
import C1.GaussianHaar

/-! Lower absolute moments of real projections of a circular complex
Gaussian. The normalization constant is independent of dimension. -/
noncomputable section
open MeasureTheory Matrix Finset
namespace C1.Tie
variable {d : ℕ}

def firstMoment := ∫ z : ℂ, |z.re| ∂gaussianLine

lemma firstMoment_pos : 0 < firstMoment := by
  have hi : Integrable (fun z : ℂ => |z.re|) gaussianLine := by
    refine ((integrable_gaussianLine_norm_sq.add (integrable_const 1)).mono' (by fun_prop) ?_)
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_abs]
    exact (Complex.abs_re_le_norm _).trans (by dsimp; nlinarith [sq_nonneg (‖z‖ - 1/2)])
  have hh : (volume : Measure ℂ) ≪ gaussianLine := by
    apply withDensity_absolutelyContinuous' (by fun_prop)
    exact ae_of_all _ fun z => (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  refine lt_of_le_of_ne (integral_nonneg fun _ => abs_nonneg _) fun hz => ?_
  have h := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) hi).mp hz.symm
  have he := Measure.eq_of_ae_eq (hh.ae_eq h) (by fun_prop) continuous_zero
  have he1 := congrFun he 1
  simp at he1

def lin (v g : Vec d) : ℝ := (star v ⬝ᵥ g).re

lemma lin_int (v : Vec d) : Integrable (lin v) (gaussian d) := by
  apply Complex.reCLM.integrable_comp
  exact integrable_finsetSum _ fun i _ => (integrable_gaussian_first i).const_mul _

lemma lin_mean (v : Vec d) : (∫ g, lin v g ∂gaussian d) = 0 := by
  have h : Integrable (fun g : Vec d => star v ⬝ᵥ g) (gaussian d) :=
    integrable_finsetSum _ fun i _ => (integrable_gaussian_first i).const_mul _
  change (∫ g, Complex.reCLM (star v ⬝ᵥ g) ∂gaussian d) = _
  rw [Complex.reCLM.integral_comp_comm h]
  simp only [dotProduct]
  rw [integral_finsetSum _ fun i _ => (integrable_gaussian_first i).const_mul _]
  simp [integral_const_mul, integral_gaussian_first]

variable [NeZero d]

lemma unit_lin (v : Vec d) (hv : mass v = 1) :
    (∫ g, |lin v g| ∂gaussian d) = firstMoment := by
  obtain ⟨U,hU⟩ := basis_first ⟨v,hv⟩
  change U.val *ᵥ Pi.single 0 1 = v at hU
  rw [Matrix.mulVec_single_one] at hU
  have hV := gaussian_unitary U.valᴴ (by
    rw [conjTranspose_conjTranspose]; exact U.property.2)
  have hf := integral_map (μ := gaussian d) hV.measurable.aemeasurable
    (f := fun g : Vec d => |(g 0).re|) (by apply Measurable.aestronglyMeasurable; fun_prop)
  rw [hV.map_eq, gaussian, integral_comp_eval (μ := fun _ : Fin d => gaussianLine)
    (i := (0 : Fin d)) (f := fun z => |z.re|) (by apply Measurable.aestronglyMeasurable; fun_prop)] at hf
  rw [← hU]
  exact hf.symm

theorem lin_abs (v : Vec d) :
    (∫ g, |lin v g| ∂gaussian d) = Real.sqrt (mass v) * firstMoment := by
  let x := gaussianRay v
  let a := Real.sqrt (mass v)
  have he : v = (a : ℂ) • x.val := by
    by_cases h : mass v = 0
    · simp [a, mass_eq_zero.mp h, mass]
    have ha := (Real.sqrt_pos_of_pos ((mass_nonneg v).lt_of_ne (Ne.symm h))).ne'
    simp [x, a, gaussianRay, h, smul_smul, ha]
  have hl (g : Vec d) : lin v g = a * lin x.val g := by
    conv_lhs => rw [he]
    simp [lin, star_smul, smul_dotProduct]
  simp_rw [hl, abs_mul, abs_of_nonneg (show 0 ≤ a from Real.sqrt_nonneg _),
    integral_const_mul, unit_lin _ x.property]
  rfl

lemma lin_row (A : Mat d) (i : Fin d) :
    (∫ g, |((A *ᵥ g) i).re| ∂gaussian d) =
      Real.sqrt (mass (A i)) * firstMoment := by
  have h := lin_abs (star (A i))
  simpa only [lin, star_star, mass, Pi.star_apply, norm_star] using! h

omit [NeZero d] in
lemma length_int (A : Mat d) :
    Integrable (fun g => Real.sqrt (mass (A *ᵥ g))) (gaussian d) := by
  have h : Integrable (fun g => mass (A *ᵥ g)) (gaussian d) := by
    simp_rw [mass_mul]; exact integrable_quad _
  refine (h.add (integrable_const 1)).mono' (by apply Measurable.aestronglyMeasurable; unfold mass mulVec dotProduct; fun_prop) ?_
  filter_upwards with g
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  simp only [Pi.add_apply]
  nlinarith only [Real.sq_sqrt (mass_nonneg (A *ᵥ g)),
    sq_nonneg (Real.sqrt (mass (A *ᵥ g)) - 1/2)]

theorem mean_length (A : Mat d) :
    hs A * firstMoment ≤ ∫ g, Real.sqrt (mass (A *ᵥ g)) ∂gaussian d := by
  let u := fun i => Real.sqrt (mass (A i))
  let f := fun i (g : Vec d) => |((A *ᵥ g) i).re|
  have hi (i) : Integrable (f i) (gaussian d) := by
    simpa only [lin, star_star] using! (lin_int (star (A i))).abs
  have he : ∑ i, u i ^ 2 = hs A ^ 2 := by
    simp only [u, Real.sq_sqrt (mass_nonneg _), hs, Real.sq_sqrt (sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => sq_nonneg _)]
    rfl
  have hi' (g) : ∑ i, u i * f i g ≤ hs A * Real.sqrt (mass (A *ᵥ g)) := by
    have hh := sum_mul_sq_le_sq_mul_sq univ u (fun i => f i g)
    rw [he] at hh
    have hc : ∑ i, f i g ^ 2 ≤ mass (A *ᵥ g) :=
      sum_le_sum fun i _ => pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _
    apply le_of_sq_le_sq _ (mul_nonneg (hs_nn _) (Real.sqrt_nonneg _))
    rw [mul_pow, Real.sq_sqrt (mass_nonneg _)]
    exact hh.trans (mul_le_mul_of_nonneg_left hc (sq_nonneg _))
  have hl := integral_mono (integrable_finsetSum univ (fun i _ => (hi i).const_mul (u i)))
    ((length_int A).const_mul (hs A)) hi'
  rw [integral_finsetSum _ (fun i _ => (hi i).const_mul (u i)), integral_const_mul] at hl
  have ht (i) : (∫ g, u i * f i g ∂gaussian d) = u i ^ 2 * firstMoment := by
    rw [integral_const_mul]
    have he' : (∫ g, f i g ∂gaussian d) = u i * firstMoment := lin_row A i
    rw [he', sq, mul_assoc]
  simp_rw [ht, ← sum_mul, he, sq, mul_assoc] at hl
  rcases (hs_nn A).eq_or_lt with hz | hp
  · rw [← hz, zero_mul]
    exact integral_nonneg fun _ => Real.sqrt_nonneg _
  · exact (mul_le_mul_iff_right₀ hp).mp hl
end C1.Tie
