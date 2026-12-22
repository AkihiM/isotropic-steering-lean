import C1.ErrorIntegralLaw
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Gaussian integration by parts in the ambient vector space

For the interpolation derivative we differentiate along a direction orthogonal
to the column being varied. The active disk's radial derivative is constant
along this line, so only a first derivative is needed for each test.
-/

noncomputable section
open Real MeasureTheory Matrix Finset
namespace C1.ErrorIntegral
variable {q : ℕ}

lemma square_deriv {f : ℝ → ℂ} {z : ℂ} {t : ℝ} (h : HasDerivAt f z t) :
    HasDerivAt (fun y => ‖f y‖^2) (2 * (star (f t) * z).re) t := by
  convert h.norm_sq using 2
  rw [mul_comm]
  rfl

lemma mass_line (g v : Vec q) :
    HasLineDerivAt ℝ mass (2 * (star v ⬝ᵥ g).re) g v := by
  have hd (i : Fin q) : HasDerivAt (fun y : ℝ => g i + y • v i) (v i) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const (v i)).const_add (g i))
  have he (i : Fin q) := square_deriv (hd i)
  have hm := HasDerivAt.fun_sum (u := univ) fun i _ => he i
  simp only [zero_smul, add_zero, ← Finset.mul_sum, ← Complex.re_sum] at hm
  rw [reverse_inner, Complex.conj_re]
  exact hm

def normalDensity (g : Vec q) : ℝ := exp (-mass g) / π ^ q

lemma normalDensity_line (g v : Vec q) : HasLineDerivAt ℝ normalDensity
    (-(normalDensity g * (2 * (star v ⬝ᵥ g).re))) g v := by
  have h := mass_line g v
  unfold HasLineDerivAt at *
  convert (h.neg.exp.div_const (π ^ q)) using 1
  all_goals simp only [normalDensity, zero_smul, add_zero, Pi.neg_apply]
  ring

lemma normalDensity_measurable : Measurable (normalDensity (q := q)) := by
  unfold normalDensity mass
  fun_prop

lemma normalDensity_pos (g : Vec q) : 0 < normalDensity g := by
  unfold normalDensity
  positivity

lemma density_int {f : Vec q → ℝ} (hf : Integrable f (gaussian q)) :
    Integrable (fun g => normalDensity g * f g) := by
  have hm : Measurable (fun g : Vec q => ENNReal.ofReal (normalDensity g)) :=
    normalDensity_measurable.ennreal_ofReal
  rw [gaussian_density] at hf
  simpa only [ENNReal.toReal_ofReal (normalDensity_pos _).le, smul_eq_mul] using
    (integrable_withDensity_iff_integrable_smul' hm
      (.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hf

lemma normal_integral (f : Vec q → ℝ) :
    (∫ g, f g ∂gaussian q) = ∫ g, normalDensity g * f g := by
  have hm : Measurable (fun g : Vec q => ENNReal.ofReal (normalDensity g)) :=
    normalDensity_measurable.ennreal_ofReal
  rw [gaussian_density]
  simpa only [ENNReal.toReal_ofReal (normalDensity_pos _).le, smul_eq_mul] using!
    integral_withDensity_eq_integral_toReal_smul (μ := volume) hm
      (.of_forall fun _ => ENNReal.ofReal_lt_top) f

theorem stein (v : Vec q) {f f' : Vec q → ℝ}
    (hf : Integrable f (gaussian q)) (hf' : Integrable f' (gaussian q))
    (hm : Integrable (fun g => (2 * (star v ⬝ᵥ g).re) * f g) (gaussian q))
    (hd : ∀ g, HasLineDerivAt ℝ f (f' g) g v) :
    (∫ g, (2 * (star v ⬝ᵥ g).re) * f g ∂gaussian q) = ∫ g, f' g ∂gaussian q := by
  let h (g : Vec q) := -(normalDensity g * (2 * (star v ⬝ᵥ g).re))
  have hh : Integrable (fun g => h g * f g) := by
    simpa only [h, neg_mul, mul_assoc] using! (density_int hm).neg
  have he := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := volume) (v := v) (B := ContinuousLinearMap.mul ℝ ℝ)
    (f := normalDensity) (f' := h) (g := f) (g' := f')
    hh (density_int hf') (density_int hf)
    (fun g _ => normalDensity_line g v) (fun g _ => hd g)
  change (∫ g, normalDensity g * f' g) = - ∫ g, h g * f g at he
  rw [normal_integral, normal_integral f', he]
  simp only [h, neg_mul, mul_assoc, integral_neg, neg_neg]

/-- Real part of the Hermitian pairing on a complex coordinate. -/
def pairing (z w : ℂ) := (star z * w).re

lemma abs_pairing (z w : ℂ) : |pairing z w| ≤ ‖z‖ * ‖w‖ := by
  simpa only [pairing, norm_mul, norm_star] using Complex.abs_re_le_norm (star z * w)

lemma pairing_expand (z w : ℂ) : pairing z w = z.re*w.re + z.im*w.im := by
  simp [pairing, Complex.mul_re]

/-- A bounded radial test with bounded gradient. -/
structure Test where
  val : ℝ → ℝ
  slope : ℝ → ℝ
  K : ℝ
  K0 : 0 ≤ K
  has : ∀ x, HasDerivAt val (slope x) x
  slope_cont : Continuous slope
  bound : ∀ z : ℂ, |val (‖z‖^2)| ≤ 1
  grad_bound : ∀ z : ℂ, ‖(2*slope (‖z‖^2) : ℝ) • z‖ ≤ K

namespace Test
variable (T : Test)

def disk (z : ℂ) := T.val (‖z‖^2)
def grad (z : ℂ) := (2*T.slope (‖z‖^2) : ℝ) • z

@[fun_prop] lemma cont_disk : Continuous T.disk :=
  (continuous_iff_continuousAt.mpr fun x => (T.has x).continuousAt).comp (by fun_prop :
    Continuous (fun z : ℂ => ‖z‖^2))

@[fun_prop] lemma cont_grad : Continuous T.grad := by
  unfold grad
  have := T.slope_cont
  fun_prop

lemma disk_deriv {f : ℝ → ℂ} {z : ℂ} {t : ℝ} (h : HasDerivAt f z t) :
    HasDerivAt (fun y => T.disk (f y)) (pairing (T.grad (f t)) z) t := by
  refine (T.has _).comp t (square_deriv h) |>.congr_deriv ?_
  simp [pairing, grad, Complex.real_smul, mul_assoc]
  ring

variable {n : ℕ}

def prodTest (S : Finset (Fin n)) (p : Fin n → ℂ) := ∏ l ∈ S, T.disk (p l)

@[fun_prop] lemma cont_prodTest (S : Finset (Fin n)) : Continuous (T.prodTest S) := by
  unfold prodTest
  fun_prop

lemma prod_le (S : Finset (Fin n)) (p : Fin n → ℂ) : |T.prodTest S p| ≤ 1 := by
  rw [prodTest, Finset.abs_prod]
  exact (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun l _ => T.bound (p l))).trans_eq (prod_const_one)

lemma prod_deriv (S : Finset (Fin n)) {p : ℝ → Fin n → ℂ} {p' : Fin n → ℂ} {t : ℝ}
    (h : ∀ i, HasDerivAt (fun r => p r i) (p' i) t) :
    HasDerivAt (fun r => T.prodTest S (p r))
      (∑ i ∈ S, T.prodTest (S.erase i) (p t) * pairing (T.grad (p t i)) (p' i)) t :=
  HasDerivAt.fun_finsetProd (fun i _ => T.disk_deriv (h i))

def probe (V : Fin n → Vec q) (g : Vec q) (i : Fin n) := star (V i) ⬝ᵥ g

@[fun_prop] lemma probe_cont (V : Fin n → Vec q) : Continuous (probe V) := by
  unfold probe dotProduct
  fun_prop

lemma prod_line (S : Finset (Fin n)) (V : Fin n → Vec q) (g v : Vec q) :
    HasLineDerivAt ℝ (fun u => T.prodTest S (probe V u))
      (∑ i ∈ S, T.prodTest (S.erase i) (probe V g) *
        pairing (T.grad (probe V g i)) (probe V v i)) g v := by
  let p (r : ℝ) := probe V (g + r • v)
  have hp (i : Fin n) : HasDerivAt (fun r => p r i) (probe V v i) 0 := by
    simp only [p, probe, dotProduct_add, dotProduct_smul]
    simpa only [one_smul] using
      (((hasDerivAt_id' (0:ℝ)).smul_const (star (V i) ⬝ᵥ v)).const_add (star (V i) ⬝ᵥ g))
  have he := T.prod_deriv S hp
  rw [show p 0 = probe V g by simp [p]] at he
  exact he

end Test

lemma int_linear (v : Vec q) : Integrable (fun g => ‖star v ⬝ᵥ g‖) (gaussian q) := by
  have hi : Integrable (fun g => ‖star v ⬝ᵥ g‖^2) (gaussian q) := by
    simpa only [← quad_proj] using! integrable_quad (proj v)
  exact (hi.add (integrable_const 1)).mono' (by apply Continuous.aestronglyMeasurable; unfold dotProduct; fun_prop)
    (.of_forall fun g => by
      simp only [Real.norm_eq_abs, abs_norm, Pi.add_apply]
      nlinarith [sq_nonneg (‖star v ⬝ᵥ g‖ - 1)])

end C1.ErrorIntegral
