import C1.ErrorIntegralFlux

/-! Pointwise comparison with the defect and two row errors in §6. -/
noncomputable section
open Real MeasureTheory Set
namespace C1.ErrorIntegral

def pairConst := 119 + 4 * interpolationConst * (1 + cap 1 (1/8))

def scalarConst := 3 * pairConst

theorem scalarConst_pos : 0 < scalarConst := by
  have hi := interpolationConst_pos
  have hc := cap_pos 1 (by norm_num : 0 < (1/8:ℝ))
  unfold scalarConst pairConst
  positivity

def rowCost (d : ℕ) (a A : ℝ) : ℝ :=
  a^2 * min 1 (log d * (1-a^2)) + A/d

def scale (d : ℕ) (x : ℝ) := exp (-x) * ((1+m d x)^2 * delta d x)

lemma scale_pos {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ scale d x := by
  have hδ := delta_nonneg hd hx
  unfold scale
  positivity

lemma scale_base {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    exp (-x) * delta d x ≤ scale d x := by
  unfold scale
  have hm : 1 ≤ 1 + m d x := le_add_of_nonneg_right (by unfold m; positivity)
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (delta_nonneg hd hx)
    (one_le_pow₀ hm)) (exp_pos _).le

lemma scale_m {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    exp (-x) * (m d x * delta d x) ≤ scale d x := by
  unfold scale
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply mul_le_mul_of_nonneg_right _ (delta_nonneg hd hx)
  have hm : 0 ≤ m d x := by unfold m; positivity
  nlinarith

lemma medium_bound {d : ℕ} (hd : 2 ≤ d) {x a M : ℝ} (hx : 0 < x)
    (ha : 0 ≤ a) (ha' : a ≤ 1/2) (hρ : rho d x ≤ a) (hM : 0 ≤ M)
    {h : ℝ → ℝ → ℝ}
    (hh : ∀ t ∈ Ioc (0:ℝ) 1, ∀ θ ∈ Ioc (-π) π, |h t θ| ≤ M) :
    flux x a h ≤ 20 * M * scale d x * a^2 := by
  have hθ (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
      |a*x*angular x (t*a) (h t)| ≤ a*x * (M*(2*exp (-4*x/3))) := by
    have hr := mul_nonneg ht.1.le ha
    have hr' := (mul_le_of_le_one_left ha ht.2).trans ha'
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ a*x)]
    exact mul_le_mul_of_nonneg_left ((angular_basic hr (by linarith) (hh t ht)).trans
      (mul_le_mul_of_nonneg_left (phase_medium hx.le hr hr') hM)) (by positivity)
  have hρ0 := (rho_range hd hx.le).1
  have ha2 : a ≤ a^2 * (rho d x)⁻¹ := by
    rw [le_mul_inv_iff₀ hρ0]
    nlinarith
  unfold flux
  have h1 := abs_unit_average (f := fun t => a*x*angular x (t*a) (h t)) hθ
  calc
    _ ≤ a*x*(M*(2*exp (-4*x/3))) :=
      (mul_le_of_le_one_left (abs_nonneg _) (by nlinarith)).trans h1
    _ ≤ a^2*(rho d x)⁻¹*x*(M*(2*exp (-4*x/3))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha2 hx.le) (by positivity)
    _ = 2*M*a^2*exp (-x) * (x*(rho d x)⁻¹ * exp (-x/3)) := by
      rw [show -4*x/3 = -x + -x/3 by ring, exp_add]; ring
    _ ≤ 2*M*a^2*exp (-x) * (10*delta d x) :=
      mul_le_mul_of_nonneg_left (medium_absorb hd hx.le) (by positivity)
    _ = 20*M*(exp (-x)*delta d x)*a^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (scale_base hd hx.le) (by positivity)) (sq_nonneg _)

/-- Young's inequality with weights chosen to give both sums the same total order. -/
lemma pair_roots {d : ℕ} (hd : 2 ≤ d) {a A : ℝ} (hA : 0 ≤ A) (hA' : A ≤ 2) :
    a * √(d*A) ≤ d * (a^2 + A/d) ∧ a*A ≤ √(d:ℝ) * (a^2 + A/d) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast show 0 < d by omega
  have hs := sqrt_pos.mpr hd'
  have hs' := Real.sq_sqrt hd'.le
  rw [Real.sqrt_mul hd'.le]
  constructor
  · rw [mul_add, mul_div_cancel₀ _ hd'.ne']
    have he : (a * √(d:ℝ))^2 = d * a^2 := by rw [mul_pow, hs', mul_comm]
    nlinarith only [sq_nonneg (a * √(d:ℝ) - √A), he, Real.sq_sqrt hA,
      sq_nonneg (a*√(d:ℝ)), hA]
  · apply (mul_le_mul_iff_right₀ hs).mp
    rw [← mul_assoc (√(d:ℝ)) (√(d:ℝ)), ← sq, hs', mul_add, mul_div_cancel₀ _ hd'.ne']
    have he : (a * √(d:ℝ))^2 = d * a^2 := by rw [mul_pow, hs', mul_comm]
    nlinarith only [sq_nonneg (a * √(d:ℝ) - A), he,
      sq_nonneg (a*√(d:ℝ)), mul_nonneg hA (sub_nonneg.mpr hA')]

lemma small_estimates {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : 0 < x) :
    x*(1+x)*exp (-x) ≤ delta d x ∧ x*((rho d x)⁻¹)^2 * (√(d:ℝ))⁻¹ ≤ 100 * delta d x := by
  have hL : 0 < log d := Real.log_pos (by exact_mod_cast show 1 < d by omega)
  let s := 1 + log d + x
  have hs : 1 ≤ s := by unfold s; linarith
  have hx' : x ≤ s := by unfold s; linarith
  have hx'' : 1+x ≤ s := by unfold s; linarith
  constructor
  · refine le_trans ?_ (delta_tail hd hx.le)
    refine mul_le_mul ?_ (exp_le_exp.mpr (by linarith : -x ≤ -x/100)) (exp_pos _).le (by positivity)
    exact (mul_le_mul hx' hx'' (by positivity) (by linarith)).trans
      ((sq s).symm.le.trans (pow_le_pow_right₀ hs (by decide)))
  · rw [rho, inv_inv, mul_pow, ← pow_mul]
    have ht : x * (s^8) ≤ s^20 := by
      refine (mul_le_mul_of_nonneg_right hx' (by positivity : 0 ≤ s^8)).trans ?_
      rw [← pow_succ']
      exact pow_le_pow_right₀ hs (by decide)
    calc
      _ = 100 * (x*s^8 * (√(d:ℝ))⁻¹) := by
        change x * ((10:ℝ)^2 * s^8) * (√(d:ℝ))⁻¹ = _
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right ht
        (by positivity : 0 ≤ (√(d:ℝ))⁻¹)).trans (delta_root hd hx.le)) (by norm_num)

private lemma pair_algebra {d : ℕ} (hd : 2 ≤ d) {x a A : ℝ} (hx : 0 < x)
    (ha : 0 ≤ a) (hA : 0 ≤ A) (hA' : A ≤ 2) :
    a*x * (exp (-2*x) * (18*(1+x)*a + discrepancy d x A)) ≤
      119 * scale d x * (a^2 + A/d) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast show 0 < d by omega
  have hδ := delta_nonneg hd hx.le
  have hs := scale_pos hd hx.le
  have hr := (rho_range hd hx.le).1
  let b := a^2 + A/d
  have hb : 0 ≤ b := by unfold b; positivity
  have hab : a^2 ≤ b := le_add_of_nonneg_right (by positivity)
  obtain ⟨hu,hv⟩ := pair_roots (a := a) hd hA hA'
  obtain ⟨he,hrho⟩ := small_estimates hd hx
  have he' : x^2 * exp (-x) ≤ delta d x :=
    (mul_le_mul_of_nonneg_right (by nlinarith : x^2 ≤ x*(1+x)) (exp_pos _).le).trans he
  have h1 : a*x*exp (-2*x)*(18*(1+x)*a) ≤ 18 * scale d x * b := by
    calc
      _ = 18 * (exp (-x) * (x*(1+x)*exp (-x))) * a^2 := by
        rw [show -2*x = -x + -x by ring, exp_add]; ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left he (exp_pos _).le).trans (scale_base hd hx.le))
        (by norm_num)) hab (sq_nonneg _) (by positivity)
  have h2 : a*x*exp (-2*x)*(x*exp (-x)*√(d*A)) ≤ scale d x * b := by
    calc
      _ = (x^2 * exp (-x)) * exp (-2*x) * (a * √(d*A)) := by ring
      _ ≤ delta d x * exp (-2*x) * (d*b) :=
        mul_le_mul (mul_le_mul_of_nonneg_right he' (exp_pos _).le) hu (by positivity) (by positivity)
      _ = (exp (-x) * (m d x * delta d x)) * b := by
        rw [m, show -2*x = -x + -x by ring, exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (scale_m hd hx.le) hb
  have h3 : a*x*exp (-2*x)*(((rho d x)⁻¹)^2 * A) ≤ 100 * scale d x * b := by
    calc
      _ = (x*((rho d x)⁻¹)^2) * exp (-2*x) * (a*A) := by ring
      _ ≤ (x*((rho d x)⁻¹)^2) * exp (-2*x) * (√(d:ℝ) * b) :=
        mul_le_mul_of_nonneg_left hv (by positivity)
      _ = exp (-x) * (m d x * (x*((rho d x)⁻¹)^2 * (√(d:ℝ))⁻¹)) * b := by
        have hs' : 0 < √(d:ℝ) := Real.sqrt_pos.mpr hd'
        have hdv : (d:ℝ) * (√(d:ℝ))⁻¹ = √(d:ℝ) := by
          rw [← div_eq_mul_inv, Real.div_sqrt]
        rw [m, show -2*x = -x + -x by ring, exp_add]
        calc
          _ = (x*((rho d x)⁻¹)^2) * (exp (-x) * exp (-x)) *
                ((d * (√(d:ℝ))⁻¹) * b) := by rw [hdv]
          _ = _ := by ring
      _ ≤ exp (-x) * (m d x * (100 * delta d x)) * b :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hrho (by unfold m; positivity)) (exp_pos _).le) hb
      _ = 100 * (exp (-x) * (m d x * delta d x)) * b := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (scale_m hd hx.le) (by norm_num)) hb
  change _ ≤ 119 * scale d x * b
  rw [discrepancy, ← mul_assoc, mul_add, mul_add (a*x*exp (-2*x))]
  refine (add_le_add h1 (add_le_add h2 h3)).trans_eq ?_
  ring

theorem small_bound {d : ℕ} (hd : 2 ≤ d) {x a M A : ℝ} (hx : 0 < x)
    (ha : 0 ≤ a) (hρ : a ≤ rho d x) (hM : 0 ≤ M) (hA : 0 ≤ A) (hA' : A ≤ 2)
    {h : ℝ → ℝ → ℝ}
    (hh : ∀ t ∈ Ioc (0:ℝ) 1, ∀ θ ∈ Ioc (-π) π, |h t θ| ≤ M)
    (hz : ∀ t ∈ Ioc (0:ℝ) 1, ∃ z, ∀ θ ∈ Ioc (-π) π,
      |h t θ - z| ≤ M * discrepancy d x A) :
    flux x a h ≤ 119 * M * scale d x * (a^2 + A/d) := by
  have hε : 0 ≤ discrepancy d x A := by unfold discrepancy; positivity
  have ht (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
      |a*x*angular x (t*a) (h t)| ≤ a*x*(M * exp (-2*x) * (18*(1+x)*a + discrepancy d x A)) := by
    obtain ⟨z,hz'⟩ := hz t ht
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ a*x)]
    exact mul_le_mul_of_nonneg_left (angular_small hd hx (mul_nonneg ht.1.le ha)
      (mul_le_of_le_one_left ha ht.2) hρ hM hε (hh t ht) hz') (by positivity)
  have h1 := abs_unit_average (f := fun t => a*x*angular x (t*a) (h t)) ht
  unfold flux
  calc
    _ ≤ a*x*(M * exp (-2*x) * (18*(1+x)*a + discrepancy d x A)) :=
      (mul_le_of_le_one_left (abs_nonneg _) (by nlinarith)).trans h1
    _ = M * (a*x * (exp (-2*x) * (18*(1+x)*a + discrepancy d x A))) := by ring
    _ ≤ M * (119 * scale d x * (a^2 + A/d)) :=
      mul_le_mul_of_nonneg_left (pair_algebra hd hx ha hA hA') hM
    _ = _ := by ring

/-- Exactly the two estimates on the residual disk test used after Gaussian
regression. The second one controls dependence on the phase difference. -/
structure LocalBound (d : ℕ) (x a M A : ℝ) (h : ℝ → ℝ → ℝ) : Prop where
  smallMax : ∀ t ∈ Ioc (0:ℝ) 1, ∀ θ ∈ Ioc (-π) π, |h t θ| ≤ M
  change : a ≤ rho d x → ∀ t ∈ Ioc (0:ℝ) 1, ∃ z, ∀ θ ∈ Ioc (-π) π,
      |h t θ - z| ≤ M * discrepancy d x A

theorem combined {d : ℕ} (hd : 2 ≤ d) (hL : 2 ≤ log d) {x a M A : ℝ}
    (hx : 0 < x) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hM : 0 ≤ M)
    (hA : 0 ≤ A) (hA' : A ≤ 2) {h : ℝ → ℝ → ℝ} (hh : LocalBound d x a M A h) :
    flux x a h ≤ pairConst * M * scale d x * rowCost d a A := by
  have hδ := delta_nonneg hd hx.le
  have hs := scale_pos hd hx.le
  have hK : 0 < 4 * interpolationConst * (1 + cap 1 (1/8)) := by
    have hi := interpolationConst_pos
    have hc := cap_pos 1 (by norm_num : 0 < (1/8:ℝ))
    positivity
  have hC : 119 ≤ pairConst := le_add_of_nonneg_right hK.le
  have hC' : 0 < pairConst := by linarith
  have hw : 0 ≤ min 1 (log d * (1-a^2)) :=
    le_min zero_le_one (mul_nonneg (by linarith) (by nlinarith))
  have hr : a^2 * min 1 (log d * (1-a^2)) ≤ rowCost d a A :=
    le_add_of_nonneg_right (by positivity)
  have hr' : 0 ≤ rowCost d a A := le_trans (by positivity) hr
  rcases le_total a (1/2) with hm|hm
  · have hsmall : 1 ≤ log d * (1-a^2) := by
      have h1 : 3/4 ≤ 1-a^2 := by nlinarith
      exact le_trans (by norm_num : (1:ℝ) ≤ 2*(3/4))
        (mul_le_mul hL h1 (by norm_num) (by linarith))
    rw [rowCost, min_eq_left hsmall, mul_one]
    rcases le_total a (rho d x) with hρ|hρ
    · exact (small_bound hd hx ha hρ hM hA hA' hh.smallMax (hh.change hρ)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC hM) hs) (by positivity))
    · exact (medium_bound hd hx ha hm hρ hM hh.smallMax).trans
        (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hM) hs)
          (le_add_of_nonneg_right (by positivity)) (sq_nonneg _) (by positivity))
  · rcases ha1.eq_or_lt with he|hlt
    · rw [he] at hr' ⊢
      simpa only [flux, one_pow, sub_self, zero_mul] using
        (mul_nonneg (mul_nonneg (mul_nonneg hC'.le hM) hs) hr')
    have hl : 4 * interpolationConst * (1 + cap 1 (1/8)) ≤ pairConst :=
      le_add_of_nonneg_left (by norm_num)
    refine (flux_large hd hx hm hlt hM hh.smallMax).trans ?_
    calc
      _ = (4 * interpolationConst * (1 + cap 1 (1/8))) * M * (exp (-x) * delta d x) *
            (a^2 * min 1 (log d * (1-a^2))) := by ring
      _ ≤ _ := mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_right hl hM) (scale_base hd hx.le)
          (by positivity) (by positivity)) hr (by positivity) (by positivity)

end C1.ErrorIntegral
