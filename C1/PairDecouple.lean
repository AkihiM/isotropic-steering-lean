import C1.PairGaussian

/-! A dimension-free lower bound on a Gaussian absolute quadratic moment.
Decouple by an orthogonal transformation of two independent Gaussian
vectors. This avoids a fourth-moment input in the proof of (tie). -/
noncomputable section
open MeasureTheory Matrix Real
open scoped ENNReal
namespace C1.Tie

variable {d : ℕ}

private def a : ℝ := Real.sqrt 2 / 2
private lemma a_sq : a ^ 2 = 1 / 2 := by
  rw [a, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

private def rot (x : Vec d × Vec d) : Vec d × Vec d :=
  ((a : ℂ) • (x.1 + x.2), (a : ℂ) • (x.1 - x.2))

private lemma rot_rot (x : Vec d × Vec d) : rot (rot x) = x := by
  have ha : (a : ℂ) ^ 2 = 1 / 2 := by rw [← Complex.ofReal_pow, a_sq]; norm_num
  ext k : 2
  · simp only [rot, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply]
    linear_combination (2 * x.1 k) * ha
  · simp only [rot, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply]
    linear_combination (2 * x.2 k) * ha

private def rotEquiv (d : ℕ) : (Vec d × Vec d) ≃ₗ[ℝ] (Vec d × Vec d) where
  toFun := rot
  invFun := rot
  left_inv := rot_rot
  right_inv := rot_rot
  map_add' x y := by
    ext k : 2 <;> simp only [rot, Prod.fst_add, Prod.snd_add, Pi.smul_apply, smul_eq_mul,
      Pi.add_apply, Pi.sub_apply] <;> ring
  map_smul' r x := by
    ext k : 2 <;> simp only [rot, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, Pi.smul_apply,
      Pi.add_apply, Pi.sub_apply, Complex.real_smul, smul_eq_mul] <;> ring

lemma qscale (A : Mat d) (v : Vec d) (c : ℝ) :
    quad A ((c : ℂ) • v) = c ^ 2 * quad A v := by
  simp only [quad, star_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    Complex.star_def, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma qplus (A : Mat d) (hA : A.IsHermitian) (v w : Vec d) :
    quad A (v + w) = quad A v + quad A w + 2 * lin (A *ᵥ v) w := by
  have h : star (A *ᵥ v) ⬝ᵥ w = star v ⬝ᵥ (A *ᵥ w) := by
    rw [star_mulVec, ← dotProduct_mulVec, hA.eq]
  simp only [quad, Matrix.mulVec_add, star_add, dotProduct_add, add_dotProduct, lin, h,
    reverse_inner w (A *ᵥ v), Complex.conj_re, Complex.add_re]
  ring

lemma qminus (A : Mat d) (hA : A.IsHermitian) (v w : Vec d) :
    quad A (v - w) = quad A v + quad A w - 2 * lin (A *ᵥ v) w := by
  rw [sub_eq_add_neg, qplus A hA]
  simp [quad, lin, sub_eq_add_neg, Matrix.mulVec_neg]

private lemma rot_preserves (x : Vec d × Vec d) :
    mass (rot x).1 + mass (rot x).2 = mass x.1 + mass x.2 := by
  simp only [rot, ← quad_one, qscale, a_sq, qplus _ isHermitian_one, qminus _ isHermitian_one]
  ring

private lemma rot_quad (A : Mat d) (hA : A.IsHermitian) (x : Vec d × Vec d) :
    quad A (rot x).1 - quad A (rot x).2 = 2 * lin (A *ᵥ x.1) x.2 := by
  simp only [rot, qscale, a_sq, qplus A hA, qminus A hA]
  ring

private def doubleLaw (d : ℕ) := (gaussian d).prod (gaussian d)
private def joint (x : Vec d × Vec d) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(mass x.1 + mass x.2)) / (π ^ d * π ^ d))

private theorem joint_eq (d : ℕ) :
    doubleLaw d = volume.withDensity (joint (d := d)) := by
  rw [doubleLaw, gaussian_density, prod_withDensity (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  simp only [joint, mass, neg_add, Real.exp_add, ← div_mul_div_comm]
  rw [ENNReal.ofReal_mul (by positivity)]

private theorem rot_measure (d : ℕ) :
    MeasurePreserving (rot (d := d)) (doubleLaw d) (doubleLaw d) := by
  let T := rotEquiv d
  have hm : Measurable (rot (d := d)) := T.toLinearMap.continuous_of_finiteDimensional.measurable
  refine ⟨hm, ?_⟩
  let c := ENNReal.ofReal |(LinearMap.det T.toLinearMap)⁻¹|
  have : (volume : Measure (Vec d × Vec d)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (Vec d)) (volume : Measure (Vec d))
  have hc : Measure.map (rot (d := d)) volume = c • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume T.isUnit_det'.ne_zero
  have hf : Measurable (joint (d := d)) := by unfold joint mass; fun_prop
  have hp : Measure.map (rot (d := d)) (doubleLaw d) = c • doubleLaw d := by
    rw [joint_eq]
    ext s hs
    rw [Measure.map_apply hm hs, smul_apply, withDensity_apply _ hs,
      withDensity_apply _ (hm hs), ← setLIntegral_smul_measure, ← hc, setLIntegral_map hs hf hm]
    simp only [joint, rot_preserves]
  have h1 := congrArg (fun μ : Measure (Vec d × Vec d) => μ Set.univ) hp
  simp [Measure.map_apply hm, doubleLaw] at h1
  rw [hp, ← h1, one_smul]

private theorem decouple [NeZero d] (A : Mat d) (hA : A.IsHermitian) :
    (∫ x, (∫ y, |quad A x - quad A y| ∂gaussian d) ∂gaussian d) =
      2 * (∫ g, Real.sqrt (mass (A *ᵥ g)) ∂gaussian d) * firstMoment := by
  let Z := fun x : Vec d × Vec d => |quad A x.1 - quad A x.2|
  have hz : Integrable Z ((gaussian d).prod (gaussian d)) :=
    (((integrable_quad A).comp_fst _).sub ((integrable_quad A).comp_snd _)).abs
  have hR := rot_measure d
  have hrot : (∫ x, Z x ∂doubleLaw d) = ∫ x, Z (rot x) ∂doubleLaw d := by
    have hm : AEStronglyMeasurable Z ((doubleLaw d).map rot) := by
      rw [hR.map_eq]; exact hz.aestronglyMeasurable
    rw [← integral_map hR.measurable.aemeasurable hm, hR.map_eq]
  have he (x y : Vec d) : (Z ∘ rot) (x,y) = 2 * |lin (A *ᵥ x) y| := by
    simp only [Function.comp_apply, Z, rot_quad A hA, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hzr : Integrable (Z ∘ rot) ((gaussian d).prod (gaussian d)) :=
    hR.integrable_comp_of_integrable hz
  refine (integral_prod Z hz).symm.trans (hrot.trans ((integral_prod _ hzr).trans ?_))
  simp_rw [he, integral_const_mul, lin_abs, integral_mul_const]
  ring

theorem decoupled_hs [NeZero d] (A : Mat d) (hA : A.IsHermitian) (t : ℝ) :
    hs A * firstMoment ^ 2 ≤ ∫ g, |quad A g + t| ∂gaussian d := by
  let f := fun g => quad A g + t
  have hi : Integrable f (gaussian d) := (integrable_quad A).add (integrable_const t)
  have hm := decouple A hA
  let J := ∫ g, |f g| ∂gaussian d
  have hu : (∫ x, (∫ y, |quad A x - quad A y| ∂gaussian d) ∂gaussian d) ≤ 2 * J := by
    have h₀ : Integrable (fun x => ∫ y, |quad A x - quad A y| ∂gaussian d) (gaussian d) :=
      (Integrable.abs (((integrable_quad A).comp_fst (gaussian d)).sub
        ((integrable_quad A).comp_snd _))).integral_prod_left
    refine (integral_mono h₀ (hi.abs.add (integrable_const J)) ?_).trans_eq ?_
    · intro x
      have hx := (integrable_const (μ := gaussian d) (quad A x)).sub (integrable_quad A)
      refine (integral_mono hx.abs ((integrable_const |f x|).add hi.abs) (fun y => ?_)).trans_eq ?_
      · simpa only [f, Pi.add_apply, Pi.sub_apply, add_sub_add_right_eq_sub] using abs_sub (f x) (f y)
      · simp only [Pi.add_apply, integral_add (integrable_const _) hi.abs]
        simp [J]
    · simp only [Pi.add_apply, integral_add hi.abs (integrable_const J)]
      simp [J, two_mul]
  rw [hm] at hu
  have hl := mul_le_mul_of_nonneg_right (mean_length A) firstMoment_pos.le
  change _ ≤ J
  linarith only [hl,hu]

lemma firstMoment_le : firstMoment ≤ 1 := by
  have h : Integrable (fun z : ℂ => |z.re|) gaussianLine := by
    refine (integrable_gaussianLine_norm_sq.add (integrable_const 1)).mono' (by fun_prop) ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_abs]
    exact (Complex.abs_re_le_norm _).trans (by dsimp; nlinarith [sq_nonneg (‖z‖ - 1/2)])
  have hbound := integral_mono (h.const_mul 2)
    (integrable_gaussianLine_norm_sq.add (integrable_const 1))
    (fun z => show 2 * |Complex.re z| ≤ ‖z‖ ^ 2 + 1 from by
      nlinarith [Complex.abs_re_le_norm z, sq_nonneg (‖z‖ - 1)])
  simp only [Pi.add_apply, integral_const_mul, integral_add integrable_gaussianLine_norm_sq
    (integrable_const _), integral_gaussianLine_norm_sq, integral_const,
    probReal_univ, one_smul] at hbound
  unfold firstMoment
  linarith

lemma mean_length_le (A : Mat d) :
    (∫ g, Real.sqrt (mass (A *ᵥ g)) ∂gaussian d) ≤ hs A := by
  have hp : Integrable (fun g => mass (A *ᵥ g)) (gaussian d) := by
    simp_rw [mass_mul]; exact integrable_quad _
  have he : (∫ g, mass (A *ᵥ g) ∂gaussian d) = hs A ^ 2 := by
    simp_rw [mass_mul, integral_quad, hs_sq_trace]
  rcases (hs_nn A).eq_or_lt with h | h
  · have h₀ := (integral_eq_zero_iff_of_nonneg (fun _ => mass_nonneg _) hp).mp
      (by rw [he, ← h]; norm_num)
    rw [← h, ← integral_zero (μ := gaussian d) (G := ℝ)]
    exact integral_mono_ae (length_int A) (integrable_const (0:ℝ)) (by
      filter_upwards [h₀] with g hg
      exact (Real.sqrt_eq_zero_of_nonpos (le_of_eq hg)).le)
  have hbound := integral_mono ((length_int A).const_mul (2 * hs A))
    (hp.add (integrable_const (hs A ^ 2)))
    (fun g => show 2 * hs A * Real.sqrt (mass (A *ᵥ g)) ≤ mass (A *ᵥ g) + hs A ^ 2 from by
      nlinarith only [sq_nonneg (Real.sqrt (mass (A *ᵥ g)) - hs A),
        Real.sq_sqrt (mass_nonneg (A *ᵥ g))])
  simp only [Pi.add_apply, integral_const_mul, integral_add hp (integrable_const _),
    he, integral_const, probReal_univ, one_smul] at hbound
  apply (mul_le_mul_iff_right₀ h).mp
  linarith

theorem centered_abs_le [NeZero d] (A : Mat d) (hA : A.IsHermitian) :
    (∫ g, |quad A g - tr A| ∂gaussian d) ≤ 2 * hs A := by
  have h₀ : Integrable (fun x => ∫ y, |quad A x - quad A y| ∂gaussian d) (gaussian d) :=
    (Integrable.abs (((integrable_quad A).comp_fst (gaussian d)).sub
      ((integrable_quad A).comp_snd _))).integral_prod_left
  refine (integral_mono ((integrable_quad A).sub (integrable_const _)).abs h₀ ?_).trans ?_
  · intro x
    have hx : |∫ y, quad A x - quad A y ∂gaussian d| ≤
        ∫ y, |quad A x - quad A y| ∂gaussian d := abs_integral_le_integral_abs
    rw [integral_sub (integrable_const _) (integrable_quad A), integral_quad] at hx
    simpa using hx
  · rw [decouple A hA]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (mean_length_le A) (by norm_num))
      firstMoment_le firstMoment_pos.le (mul_nonneg (by norm_num) (hs_nn A))).trans_eq (mul_one _)
end C1.Tie

namespace C1.Tie

/-- A Gaussian rotation on the product space converts a difference of
quadratic forms into twice a real bilinear form. -/
theorem pair_rotation (d : ℕ) :
    ∃ T : Vec d × Vec d → Vec d × Vec d,
      MeasurePreserving T ((gaussian d).prod (gaussian d)) ((gaussian d).prod (gaussian d)) ∧
      ∀ A : Mat d, A.IsHermitian → ∀ x,
        quad A (T x).1 - quad A (T x).2 = 2 * lin (A *ᵥ x.1) x.2 :=
  ⟨rot, rot_measure d, rot_quad⟩

end C1.Tie
