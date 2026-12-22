import C1.ErrorIntegralGeometry

/-! Weighted summation of single-coordinate changes in §7. -/
noncomputable section
open Real Finset
namespace C1
namespace ErrorIntegral
variable {d : ℕ}

def flipRate (d : ℕ) (x a : ℝ) :=
  if a ≤ rho d x then (1+x)*a*x*exp (-x) else exp (-(1/8)*x*(1-a^2))

def flipConstant := 100 + 4*(1 + cap 1 (1/8))

lemma flipConstant_ge : 100 ≤ flipConstant := by
  unfold flipConstant
  linarith [cap_pos 1 (by norm_num : (0:ℝ) < 1/8)]

lemma flip_medium (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    ((rho d x)⁻¹)^2 * exp (-(1/8)*x*(3/4)) ≤ 100 * delta d x := by
  have hL : 0 ≤ log d := log_nonneg (by exact_mod_cast (show 1 ≤ d by omega))
  have hs : 1 ≤ 1 + log d + x := by linarith
  rw [rho, inv_inv, mul_pow,← pow_mul,mul_assoc,show (10:ℝ)^2 = 100 by norm_num]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul (pow_le_pow_right₀ hs (by decide : 4*2 ≤ 20))
    (exp_le_exp.mpr ?_) (exp_pos _).le (by positivity)).trans (delta_tail hd hx)) (by norm_num)
  linarith

lemma flip_large (hd : 2 ≤ d) (hL : 2 ≤ log d) {x a : ℝ} (hx : 0 < x)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hρ : rho d x < a) :
    (1-a^2) * exp (-(1/8)*x*(1-a^2)) ≤
      flipConstant * delta d x * (a^2 * min 1 (log d*(1-a^2))) := by
  have hw : 0 ≤ 1-a^2 := by nlinarith
  have hw' := sub_le_self 1 (sq_nonneg a)
  have hδ := delta_nonneg hd hx.le
  by_cases h : a ≤ 1/2
  · have hr := (rho_range hd hx.le).1
    have h3 : 3/4 ≤ 1-a^2 := by nlinarith
    have he : exp (-(1/8)*x*(1-a^2)) ≤ exp (-(1/8)*x*(3/4)) :=
      exp_le_exp.mpr (mul_le_mul_of_nonpos_left h3 (by nlinarith))
    rw [min_eq_left (by nlinarith : 1 ≤ log d * (1-a^2)),mul_one]
    refine (mul_le_of_le_one_left (exp_pos _).le hw').trans (he.trans ?_)
    have h1 := flip_medium hd hx.le
    rw [inv_pow,inv_mul_le_iff₀ (sq_pos_of_pos hr)] at h1
    refine h1.trans ?_
    rw [mul_comm ((rho d x)^2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right flipConstant_ge hδ)
      (pow_le_pow_left₀ hr.le hρ.le _) (sq_nonneg _) (by have := flipConstant_ge; positivity)
  · have he : 1 ≤ 4*a^2 := by nlinarith
    have ht := cap_pos 1 (by norm_num : (0:ℝ) < 1/8)
    have hm : 0 ≤ min 1 (log d*(1-a^2)) := le_min zero_le_one
      (mul_nonneg (by linarith) hw)
    refine (large_absorb hd hx.le hw hw' (by norm_num : (0:ℝ)<1/8)).trans ?_
    have hb : 1 + cap 1 (1/8) ≤ flipConstant * a^2 := by
      unfold flipConstant
      linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ 1 + cap 1 (1/8) by positivity),
        sq_nonneg a]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb hm) hδ).trans_eq (by ring)

lemma flip_small (hd : 2 ≤ d) {x : ℝ} (hx : 0 < x) :
    (1+x)*x*exp (-x)*√(d:ℝ) ≤ m d x * delta d x := by
  have hp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hs := log_nonneg (show (1:ℝ) ≤ d by exact_mod_cast (show 1 ≤ d by omega))
  have hh : (1+x)*x ≤ (1+log d+x)^20 :=
    (mul_le_mul (by linarith : 1+x ≤ 1+log d+x) (by linarith : x ≤ 1+log d+x) hx.le
      (by linarith)).trans ((sq _).symm.le.trans (pow_le_pow_right₀ (by linarith) (by decide)))
  have he := (mul_le_mul_of_nonneg_right hh (by positivity : (0:ℝ) ≤ (√(d:ℝ))⁻¹)).trans
    (delta_root hd hx.le)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left he (by unfold m; positivity : 0 ≤ m d x))
  unfold m
  field_simp
  rw [Real.sq_sqrt hp.le]

end ErrorIntegral
end C1
