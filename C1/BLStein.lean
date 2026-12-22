import C1.ProjectionLaw
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Gaussian integration by parts on the ambient space with one extra
complex variable. Only the derivative along the specified direction is needed. -/
noncomputable section
open Matrix MeasureTheory Real Finset
open scoped ComplexConjugate
namespace C1.BL
variable {d : ℕ}

def R (a b : ℂ) : ℝ := (conj a * b).re

lemma R_def (a b : ℂ) : R a b = a.re*b.re + a.im*b.im := by
  simp [R,Complex.mul_re]

lemma R_inner (a b : ℂ) : inner ℝ a b = R a b := by
  rw [R,mul_comm]
  rfl

lemma R_bound (a b : ℂ) : |R a b| ≤ ‖a‖*‖b‖ := by
  rw [← R_inner]
  exact abs_real_inner_le_norm _ _

lemma norm_sq_deriv (a b : ℂ) :
    HasDerivAt (fun h : ℝ => ‖a + h • b‖^2) (2*R a b) 0 := by
  simpa only [id_eq,zero_smul,add_zero,one_smul,R_inner] using
    (((hasDerivAt_id' (0:ℝ)).smul_const b).const_add a).norm_sq

def score (v g : Vec d) := star v ⬝ᵥ g
def pair (x y : Vec d × ℂ) : ℝ := (score x.1 y.1).re + R x.2 y.2
def density (p : Vec d × ℂ) := exp (-(mass p.1 + ‖p.2‖^2)) / (π^d*π)

lemma density_meas : Measurable (density (d := d)) := by unfold density mass; fun_prop
lemma density_pos (p : Vec d × ℂ) : 0 < density p := by unfold density; positivity

lemma density_line (x v : Vec d × ℂ) :
    HasLineDerivAt ℝ density (-2 * pair v x * density x) x v := by
  have hh : HasDerivAt (fun h : ℝ => mass (x.1 + h • v.1)) (2*(score v.1 x.1).re) 0 := by
    have he : 2*(score v.1 x.1).re = ∑ i, 2*R (x.1 i) (v.1 i) := by
      simp only [score,dotProduct,Pi.star_apply,Complex.star_def,Complex.re_sum,mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← R, R_def,R_def]
      ring
    rw [he]
    exact HasDerivAt.fun_sum (u := univ) (A := fun i (h : ℝ) => ‖x.1 i + h • v.1 i‖^2)
      fun i _ => norm_sq_deriv _ _
  have hz := norm_sq_deriv x.2 v.2
  have he := ((hh.add hz).neg.exp).div_const (π^d*π)
  simp only [Pi.neg_apply,Pi.add_apply,zero_smul,add_zero] at he
  rw [show -2 * pair v x * density x =
      exp (-(mass x.1 + ‖x.2‖^2)) * -(2*(score v.1 x.1).re+2*R x.2 v.2) / (π^d*π) by
      unfold density pair
      rw [R_def v.2 x.2,R_def]
      ring]
  exact he

lemma joint (d : ℕ) : (gaussian d).prod gaussianLine =
    volume.withDensity (fun p : Vec d × ℂ => ENNReal.ofReal (density p)) := by
  rw [gaussian_density,gaussianLine,prod_withDensity (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  rw [density,mass,neg_add,exp_add,← div_mul_div_comm, ENNReal.ofReal_mul (by positivity)]

lemma joint_int {f : Vec d × ℂ → ℝ} :
    Integrable f ((gaussian d).prod gaussianLine) ↔
      Integrable (fun p => f p * density p) volume := by
  rw [joint,integrable_withDensity_iff (density_meas.ennreal_ofReal) (by simp)]
  simp only [ENNReal.toReal_ofReal (density_pos _).le]

lemma joint_integral (f : Vec d × ℂ → ℝ) :
    (∫ p, f p ∂(gaussian d).prod gaussianLine) = ∫ p, f p * density p := by
  rw [joint,integral_withDensity_eq_integral_toReal_smul density_meas.ennreal_ofReal (by simp)]
  simp only [ENNReal.toReal_ofReal (density_pos _).le,smul_eq_mul,mul_comm]

theorem stein {f g : Vec d × ℂ → ℝ} {v : Vec d × ℂ}
    (hf : Integrable f ((gaussian d).prod gaussianLine))
    (hg : Integrable g ((gaussian d).prod gaussianLine))
    (hv : Integrable (fun p => f p * pair v p) ((gaussian d).prod gaussianLine))
    (h : ∀ p, HasLineDerivAt ℝ f (g p) p v) :
    (∫ p, f p * pair v p ∂(gaussian d).prod gaussianLine) =
      (∫ p, g p ∂(gaussian d).prod gaussianLine) / 2 := by
  let D (p) := -2 * pair v p * density p
  have he : (fun p => f p * D p) = fun p => -2*(f p * pair v p * density p) := by
    funext p; unfold D; ring
  have hi : Integrable (fun p => f p * D p) volume := by
    rw [he]
    exact (joint_int.mp hv).const_mul _
  have : (volume : Measure (Vec d × ℂ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (Vec d)) (volume : Measure ℂ)
  have hl : (∫ p, f p * D p) = -∫ p, g p * density p :=
    integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (B := ContinuousLinearMap.mul ℝ ℝ) (f := f) (g := density) (g' := D) (f' := g)
      (v := v) (joint_int.mp hg) hi (joint_int.mp hf) (fun p _ => h p)
      (fun p _ => density_line p v)
  rw [he,integral_const_mul] at hl
  rw [joint_integral,joint_integral]
  linarith only [hl]

end C1.BL
