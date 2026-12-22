import C1.ErrorIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Elementary two-coordinate density estimates for §§6–7. -/
noncomputable section
open Real MeasureTheory Set
namespace C1.ErrorIntegral

def rho (d : ℕ) (x : ℝ) : ℝ := (10 * (1 + log d + x)^4)⁻¹

/-- The density (density) in the coordinates of the two squared radii and phases. -/
def density (r x θ : ℝ) : ℝ :=
  (1 - r^2)⁻¹ * exp (-2*x / (1+r) - 2*r*x*(1-cos θ)/(1-r^2))

lemma density_nonneg {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (x θ : ℝ) :
    0 ≤ density r x θ := by
  have : 0 < 1 - r^2 := by nlinarith
  unfold density
  positivity

lemma density_exp {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (x θ : ℝ) :
    density r x θ =
      (1-r^2)⁻¹ * exp (2*r*x*(cos θ-r)/(1-r^2)) * exp (-2*x) := by
  have h : 0 < 1 - r^2 := by nlinarith
  rw [density, mul_assoc ((1-r^2)⁻¹) (exp _) _, ← exp_add]
  congr 2
  have hr' : 0 < 1 + r := by positivity
  field_simp
  ring

lemma rho_range {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    0 < rho d x ∧ (1 + x) * rho d x ≤ 1/10 := by
  have hL : 0 < log d := Real.log_pos (by exact_mod_cast show 1 < d by omega)
  have h1 : 1 ≤ 1 + log d + x := by linarith
  have h4 : 1 + log d + x ≤ (1 + log d + x) ^ 4 := by
    simpa only [pow_one] using pow_le_pow_right₀ h1 (show (1:ℕ) ≤ 4 by decide)
  unfold rho
  refine ⟨by positivity, ?_⟩
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity : 0 < 10 * (1 + log d + x)^4) (by norm_num)]
  linarith

/-- Small correlations. This pointwise estimate is uniform in the phase. -/
theorem density_small {d : ℕ} (hd : 2 ≤ d) {x r : ℝ} (hx : 0 ≤ x)
    (hr : 0 ≤ r) (hρ : r ≤ rho d x) (θ : ℝ) :
    |density r x θ - exp (-2*x)| ≤ 18 * (1+x) * r * exp (-2*x) := by
  have h := (mul_le_mul_of_nonneg_left hρ (by positivity : 0 ≤ 1+x)).trans (rho_range hd hx).2
  have hrh : r ≤ 1/2 := by nlinarith
  have h34 : (3:ℝ)/4 ≤ 1 - r^2 := by nlinarith
  have hden : 0 < 1 - r^2 := by linarith
  let u := 2*r*x*(cos θ-r)/(1-r^2)
  have hu : |u| ≤ 4*r*x := by
    have hcos : |cos θ - r| ≤ (3:ℝ)/2 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg hr]; linarith [abs_cos_le_one θ]
    unfold u
    rw [abs_div, abs_mul, abs_of_nonneg hden.le, abs_of_nonneg (by positivity : 0 ≤ 2*r*x),
      div_le_iff₀ hden]
    calc
      _ ≤ 2*r*x*(3/2) := mul_le_mul_of_nonneg_left hcos (by positivity)
      _ = 4*r*x*(3/4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h34 (by positivity)
  have hu1 : |u| ≤ 1 := by linarith
  have he := (Real.abs_exp_sub_one_le hu1).trans (mul_le_mul_of_nonneg_left hu zero_le_two)
  have hsum : |exp u - (1-r^2)| ≤ 8*r*x + r := by
    refine (abs_sub_le _ 1 _).trans ?_
    rw [sub_sub_cancel, abs_of_nonneg (sq_nonneg r)]
    nlinarith
  have htotal : |(1-r^2)⁻¹ * exp u - 1| ≤ 18*(1+x)*r := by
    rw [inv_mul_eq_div, div_sub_one hden.ne', abs_div, abs_of_pos hden, div_le_iff₀ hden]
    refine hsum.trans ?_
    have a := mul_le_mul_of_nonneg_left h34 (by positivity : 0 ≤ 18*(1+x)*r)
    nlinarith
  rw [density_exp hr (by linarith) x θ, ← sub_one_mul, abs_mul, abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_right htotal (exp_pos _).le

/-- Intermediate (and smaller) correlations. -/
theorem density_medium {r x : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) (hr1 : r ≤ 1/2) (θ : ℝ) :
    density r x θ ≤ 2 * exp (-4*x/3) := by
  have h34 : (3:ℝ)/4 ≤ 1-r^2 := by nlinarith
  have hden : 0 < 1-r^2 := by linarith
  have hi : (1-r^2)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ hden]; linarith
  have hn := sub_nonneg.mpr (cos_le_one θ)
  apply mul_le_mul hi _ (exp_pos _).le zero_le_two
  rw [exp_le_exp]
  apply le_trans (sub_le_self _ (by positivity))
  rw [div_le_iff₀ (by positivity : 0 < 1 + r)]
  nlinarith

lemma delta_base {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    (log d)⁻¹ + (1 + x)⁻¹ ≤ delta d x := by
  have hL : 0 < log d := Real.log_pos (by exact_mod_cast show 1 < d by omega)
  exact le_add_of_nonneg_right (by positivity)

lemma delta_tail {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    (1 + log d + x)^20 * exp (-x/100) ≤ delta d x := by
  have hL : 0 < log d := Real.log_pos (by exact_mod_cast show 1 < d by omega)
  exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity :
    0 ≤ (√(d : ℝ))⁻¹)) (by positivity)) (le_add_of_nonneg_left (by positivity))

lemma delta_root {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    (1 + log d + x)^20 * (√(d : ℝ))⁻¹ ≤ delta d x := by
  have hL : 0 < log d := Real.log_pos (by exact_mod_cast show 1 < d by omega)
  exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (exp_pos (-x/100)).le) (by positivity)) (le_add_of_nonneg_left (by positivity))

theorem medium_absorb {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    x * (rho d x)⁻¹ * exp (-x/3) ≤ 10 * delta d x := by
  have hL : 0 < log d := Real.log_pos (by exact_mod_cast show 1 < d by omega)
  let s := 1 + log d + x
  have h1 : 1 ≤ s := by unfold s; linarith
  have hpow : x * s^4 ≤ s^20 := by
    calc
      _ ≤ s * s^4 := mul_le_mul_of_nonneg_right (by unfold s; linarith) (by positivity)
      _ = s^5 := (pow_succ' s 4).symm
      _ ≤ _ := pow_le_pow_right₀ h1 (by decide)
  rw [rho, inv_inv, mul_left_comm x, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul hpow
    (Real.exp_le_exp.mpr (by linarith : -x/3 ≤ -x/100)) (exp_pos _).le
    (by positivity)).trans (delta_tail hd hx)) (by norm_num)

/-- The soft truncation in the large-correlation contribution. -/
theorem large_absorb {d : ℕ} (hd : 2 ≤ d) {x w a : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ w)
    (hw1 : w ≤ 1) (ha : 0 < a) :
    w * exp (-a*x*w) ≤ (1 + cap 1 a) * min 1 (log d * w) * delta d x := by
  have hL : 0 < log d := Real.log_pos (by exact_mod_cast show 1 < d by omega)
  have hcap := cap_pos 1 ha
  have hδ := delta_nonneg hd hx
  rcases le_total (log d * w) 1 with hl|hl
  · rw [min_eq_right hl]
    have he : exp (-a*x*w) ≤ 1 := exp_le_one_iff.mpr (by
      rw [neg_mul, neg_mul]; exact neg_nonpos.mpr (by positivity))
    have hl' := (le_add_of_nonneg_right (by positivity :
      0 ≤ (1+x)⁻¹)).trans (delta_base hd hx)
    calc
      _ ≤ w := mul_le_of_le_one_right hw he
      _ = 1 * (log d * w) * (log d)⁻¹ := by field_simp
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hcap.le) (by positivity)) hl' (by positivity) (by positivity)
  · rw [min_eq_left hl, mul_one]
    have hl' := (le_add_of_nonneg_left (by positivity :
      0 ≤ (log d)⁻¹)).trans (delta_base hd hx)
    apply le_trans _ (mul_le_mul_of_nonneg_left hl' (by positivity : 0 ≤ 1 + cap 1 a))
    rw [le_mul_inv_iff₀ (by positivity : 0 < 1 + x)]
    have hh := poly_exp 1 ha (mul_nonneg hx hw)
    rw [pow_one, ← mul_assoc] at hh
    calc
      _ = (w*(1+x)) * exp (-a*x*w) := by ring
      _ ≤ (1 + x*w) * exp (-a*x*w) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (exp_pos _).le
      _ ≤ _ := hh.trans (le_add_of_nonneg_left zero_le_one)

/-- Average with respect to a uniform phase difference. -/
def phase (r x : ℝ) : ℝ := (∫ θ in Ioc (-π) π, density r x θ) / (2*π)

lemma phase_nonneg {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (x : ℝ) :
    0 ≤ phase r x := div_nonneg (integral_nonneg (density_nonneg hr hr1 x)) (by positivity)

lemma phase_medium {x r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) (hrh : r ≤ 1/2) :
    phase r x ≤ 2 * exp (-4*x/3) := by
  have h := setIntegral_mono_of_nonneg (μ := volume) (s := Ioc (-π) π)
    (fun θ _ => density_nonneg hr (by linarith) x θ) (fun θ _ => density_medium hx hr hrh θ)
    (integrableOn_const (by simp))
  rw [phase, div_le_iff₀ (by positivity : 0 < 2*π)]
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith [Real.pi_pos])] at h
  convert h using 1
  ring

private lemma exp_large {r x θ : ℝ} (hr : 1/2 ≤ r) (hr1 : r < 1) (hx : 0 < x)
    (hθ : |θ| ≤ π) :
    -2*x/(1+r) - 2*r*x*(1-cos θ)/(1-r^2) ≤
      (-x - x*(1-r)/2) + (-(x / (π^2 * (1-r))) * θ^2) := by
  have h1 : 0 < 1+r := by linarith
  have h2 : 0 < 1-r := by linarith
  have hr' : 0 ≤ r := by linarith
  have h0 : 0 < 1-r^2 := by nlinarith
  have h3 : -2*x/(1+r) ≤ -x - x*(1-r)/2 := by
    rw [div_le_iff₀ h1]
    nlinarith only [mul_nonneg hx.le (sq_nonneg (1-r))]
  have h4 : x/(π^2 * (1-r)) * θ^2 ≤ 2*r*x*(1-cos θ)/(1-r^2) := by
    rw [le_div_iff₀ h0]
    calc
      _ = (1+r)*x*(θ^2/π^2) := by
        rw [show 1-r^2 = (1-r)*(1+r) by ring]
        field_simp
      _ ≤ (4*r)*x*(θ^2/π^2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hx.le) (by positivity)
      _ = 2*r*x*(2/π^2 * θ^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by linarith only [cos_le_one_sub_mul_cos_sq hθ]) (by positivity)
  rw [neg_mul (x/(π^2 * (1-r))), ← sub_eq_add_neg]
  exact sub_le_sub h3 h4

/-- Large correlations. The factor (1-r) from integrating over angle
cancels one factor in the denominator of the density. -/
theorem phase_large {x r : ℝ} (hx : 0 < x) (hr : 1/2 ≤ r) (hr1 : r < 1) :
    phase r x ≤ (√π/2) * exp (-x - x*(1-r)/2) * (√(x*(1-r)))⁻¹ := by
  have hr' : 0 ≤ r := by linarith
  have h2 : 0 < 1-r := by linarith
  have h0 : 0 < 1-r^2 := by nlinarith
  let b := x / (π^2 * (1-r))
  let a := (1-r)⁻¹ * exp (-x - x*(1-r)/2)
  have hb : 0 < b := by unfold b; positivity
  have ha : 0 ≤ a := by unfold a; positivity
  have hangle (θ : ℝ) (hθ : θ ∈ Ioc (-π) π) :
      density r x θ ≤ a * exp (-b * θ^2) := by
    unfold density a b
    rw [mul_assoc ((1-r)⁻¹), ← exp_add]
    apply mul_le_mul _ (exp_le_exp.mpr (exp_large hr hr1 hx (abs_le.mpr ⟨hθ.1.le,hθ.2⟩)))
      (exp_pos _).le (by positivity)
    exact (inv_le_inv₀ h0 h2).mpr (by nlinarith)
  have hInt : Integrable (fun θ : ℝ => a * exp (-b * θ^2)) :=
    (integrable_exp_neg_mul_sq hb).const_mul a
  have h := (setIntegral_mono_of_nonneg (fun θ _ => density_nonneg hr' hr1 x θ)
    hangle hInt.integrableOn).trans (setIntegral_le_integral hInt
      (ae_of_all _ fun _ => mul_nonneg ha (exp_pos _).le))
  rw [integral_const_mul, integral_gaussian] at h
  have he : √(π / b) = √π * (π*(1-r)) / √(x*(1-r)) := by
    have : π / b = π * (π*(1-r))^2 / (x*(1-r)) := by unfold b; field_simp
    rw [this, Real.sqrt_div (by positivity), Real.sqrt_mul Real.pi_pos.le,
      Real.sqrt_sq (by positivity)]
  rw [phase, div_le_iff₀ (by positivity : 0 < 2*π)]
  refine h.trans_eq ?_
  rw [he]
  unfold a
  field_simp

end C1.ErrorIntegral
