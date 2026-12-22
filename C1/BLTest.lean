import C1.BLStein

/-! Smoothing a positive bounded test on a complex line by Gaussian rotation. -/
noncomputable section
open Matrix MeasureTheory Real Finset Filter
open scoped ComplexConjugate Topology
namespace C1.BL
variable {d : ℕ}

lemma R_swap (a b : ℂ) : R a b = R b a := by rw [R_def,R_def]; ring
lemma R_smul (a b : ℂ) (s : ℝ) : R a (s • b) = s * R a b := by
  simp only [R_def, Complex.real_smul,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im]; ring
lemma R_scale (a b : ℂ) (s : ℝ) : R (s • a) b = s * R a b := by
  rw [R_swap,R_smul,R_swap]
lemma R_meas : Measurable (fun p : ℂ × ℂ => R p.1 p.2) := by unfold R; fun_prop
lemma R_integral {f : ℂ → ℂ} (hf : Integrable f gaussianLine) (a : ℂ) :
    (∫ z, R (f z) a ∂gaussianLine) = R (∫ z, f z ∂gaussianLine) a := by
  simp_rw [R_swap _ a,R]
  rw [← integral_const_mul]
  exact integral_re (hf.const_mul _)

lemma norm_int : Integrable (fun z : ℂ => ‖z‖) gaussianLine := by
  refine (integrable_gaussianLine_norm_sq.add (integrable_const 1)).mono' (by fun_prop) ?_
  filter_upwards with z
  rw [norm_norm,Pi.add_apply]
  nlinarith [sq_nonneg (‖z‖-1/2)]

lemma score_int (v : Vec d) : Integrable (score v) (gaussian d) := by
  unfold score dotProduct
  exact integrable_finsetSum univ fun i _ => (integrable_gaussian_first i).const_mul (star v i)

lemma score_meas (v : Vec d) : Measurable (score v) := by unfold score dotProduct; fun_prop

def mix (t : ℝ) (u z : ℂ) := cos t • u + sin t • z
def speed (t : ℝ) (u z : ℂ) := -sin t • u + cos t • z
lemma speed_bound (t : ℝ) (u z : ℂ) : ‖speed t u z‖ ≤ ‖u‖ + ‖z‖ := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, norm_neg, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_sin_le_one _)
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_cos_le_one _)

structure Test where
  f : ℂ → ℝ
  grad : ℂ → ℂ
  K : ℝ
  meas : Measurable f
  gm : Measurable grad
  floor : ℝ
  pos : 0 < floor
  lower : ∀ u, floor ≤ f u
  upper : ∀ u, f u ≤ 1
  bound : ∀ u, ‖grad u‖ ≤ K
  chain : ∀ {γ : ℝ → ℂ} {v : ℂ} {t : ℝ}, HasDerivAt γ v t →
    HasDerivAt (fun s => f (γ s)) (R (grad (γ t)) v) t

namespace Test
variable (T : Test)
def P (t : ℝ) (u : ℂ) := ∫ z, T.f (mix t u z) ∂gaussianLine
def D (t : ℝ) (u : ℂ) := ∫ z, T.grad (mix t u z) ∂gaussianLine
def slope (t : ℝ) (u : ℂ) := ∫ z, R (T.grad (mix t u z)) (speed t u z) ∂gaussianLine
def rate (t : ℝ) (u : ℂ) := T.slope t u / T.P t u
def field (t : ℝ) (u : ℂ) := (T.P t u)⁻¹ • T.D t u

lemma K_nonneg : 0 ≤ T.K := (norm_nonneg _).trans (T.bound 0)

lemma norm_le (u : ℂ) : ‖T.f u‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (T.pos.le.trans (T.lower u))]
  exact T.upper _

lemma P_int (t : ℝ) (u : ℂ) : Integrable (fun z => T.f (mix t u z)) gaussianLine :=
  Integrable.of_bound (T.meas.comp (by unfold mix; fun_prop)).aestronglyMeasurable 1
    (ae_of_all _ fun z => T.norm_le _)

lemma D_int (t : ℝ) (u : ℂ) : Integrable (fun z => T.grad (mix t u z)) gaussianLine :=
  Integrable.of_bound (T.gm.comp (by unfold mix; fun_prop)).aestronglyMeasurable T.K
    (ae_of_all _ fun z => T.bound _)

lemma P_lower (t : ℝ) (u : ℂ) : T.floor ≤ T.P t u := by
  simpa [P] using integral_mono (integrable_const T.floor) (T.P_int t u)
    (fun z => T.lower _)
lemma P_pos (t : ℝ) (u : ℂ) : 0 < T.P t u :=
  lt_of_lt_of_le T.pos (T.P_lower t u)
lemma P_upper (t : ℝ) (u : ℂ) : T.P t u ≤ 1 := by
  simpa [P] using integral_mono (T.P_int t u) (integrable_const (1:ℝ))
    (fun z => T.upper _)
lemma inv_bound (t : ℝ) (u : ℂ) : (T.P t u)⁻¹ ≤ T.floor⁻¹ :=
  by simpa only [one_div] using one_div_le_one_div_of_le T.pos (T.P_lower t u)
lemma D_bound (t : ℝ) (u : ℂ) : ‖T.D t u‖ ≤ T.K := by
  unfold D
  exact (norm_integral_le_of_norm_le_const (ae_of_all _ fun z => T.bound _)).trans_eq
    (by rw [probReal_univ,mul_one])
lemma field_bound (t : ℝ) (u : ℂ) : ‖T.field t u‖ ≤ T.floor⁻¹*T.K := by
  rw [field,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (T.P_pos _ _))]
  exact mul_le_mul (T.inv_bound _ _) (T.D_bound _ _) (norm_nonneg _) (inv_nonneg.mpr T.pos.le)
lemma field_eq (t : ℝ) (u : ℂ) : T.P t u • T.field t u = T.D t u := by
  rw [field,smul_smul,mul_inv_cancel₀ (T.P_pos _ _).ne',one_smul]

lemma P_meas (t : ℝ) : Measurable (T.P t) := by
  have hm : Measurable (fun p : ℂ × ℂ => T.f (mix t p.1 p.2)) :=
    T.meas.comp (by unfold mix; fun_prop)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable
lemma D_meas (t : ℝ) : Measurable (T.D t) := by
  have hm : Measurable (fun p : ℂ × ℂ => T.grad (mix t p.1 p.2)) :=
    T.gm.comp (by unfold mix; fun_prop)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable
lemma slope_meas (t : ℝ) : Measurable (T.slope t) := by
  have hm : Measurable (fun p : ℂ × ℂ =>
      R (T.grad (mix t p.1 p.2)) (speed t p.1 p.2)) := by
    have := T.gm
    unfold mix speed R
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'.measurable
lemma rate_meas (t : ℝ) : Measurable (T.rate t) := (T.slope_meas t).div (T.P_meas t)
lemma field_meas (t : ℝ) : Measurable (T.field t) := (T.P_meas t).inv.smul (T.D_meas t)

lemma slope_majorant (t : ℝ) (u z : ℂ) :
    ‖R (T.grad (mix t u z)) (speed t u z)‖ ≤ T.K * (‖u‖ + ‖z‖) := by
  rw [Real.norm_eq_abs]
  exact (R_bound _ _).trans (mul_le_mul (T.bound _) (speed_bound _ _ _) (norm_nonneg _)
    T.K_nonneg)

lemma time (u : ℂ) (t : ℝ) :
    Integrable (fun z => R (T.grad (mix t u z)) (speed t u z)) gaussianLine ∧
    HasDerivAt (fun s => T.P s u) (T.slope t u) t := by
  let F (s : ℝ) z := T.f (mix s u z)
  let G (s : ℝ) z := R (T.grad (mix s u z)) (speed s u z)
  have hm : Measurable (G t) := by have := T.gm; unfold G R mix speed; fun_prop
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (bound := fun z => T.K * (‖u‖ + ‖z‖)) Filter.univ_mem
    (.of_forall fun s => (T.P_int s u).aestronglyMeasurable) (T.P_int t u)
    hm.aestronglyMeasurable (ae_of_all _ fun z s _ => T.slope_majorant s u z)
    (((integrable_const _).add norm_int).const_mul _) (ae_of_all _ fun z s _ => ?_)
  exact T.chain (((hasDerivAt_cos s).smul_const u).add ((hasDerivAt_sin s).smul_const z))

lemma space (u v : ℂ) (t : ℝ) :
    HasDerivAt (fun h : ℝ => T.P t (u + h • v)) (cos t * R (T.D t u) v) 0 := by
  let F (h : ℝ) z := T.f (mix t (u + h • v) z)
  let G (h : ℝ) z := R (T.grad (mix t (u + h • v) z)) (cos t • v)
  have hm : Measurable (G 0) := by have := T.gm; unfold G R mix; fun_prop
  have he : (∫ z, G 0 z ∂gaussianLine) = cos t * R (T.D t u) v := by
    simp only [G,zero_smul,add_zero,R_smul,integral_const_mul,R_integral (T.D_int t u),D]
  rw [← he]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (bound := fun _ => T.K * ‖cos t • v‖) Filter.univ_mem
    (.of_forall fun h => (T.P_int t _).aestronglyMeasurable) (T.P_int t _)
    hm.aestronglyMeasurable (ae_of_all _ fun z h _ => ?_)
    (integrable_const _) (ae_of_all _ fun z h _ => ?_)).2
  · rw [Real.norm_eq_abs]
    exact (R_bound _ _).trans (mul_le_mul_of_nonneg_right (T.bound _) (norm_nonneg _))
  · apply T.chain (γ := fun r : ℝ => mix t (u + r • v) z)
    simpa only [mix,one_smul,zero_smul,add_zero] using!
      (((hasDerivAt_const h (cos t)).smul (((hasDerivAt_id' h).smul_const v).const_add u)).add_const
        (sin t • z))

end Test
end C1.BL
