import C1.Window
import C1.Winner
import C1.RadialLaw

/-! Uniform bound for the radial integral of a winning moment. -/
noncomputable section
open MeasureTheory Real Set
namespace C1
namespace ErrorIntegral

def winnerCoeff (c : ℝ) := cap 2 c * cap 2 (1/2) * 4

lemma winnerCoeff_pos {c : ℝ} (hc : 0 < c) : 0 < winnerCoeff c := by
  have h1 := cap_pos 2 hc
  have h2 := cap_pos 2 (show (0:ℝ)<1/2 by norm_num)
  unfold winnerCoeff
  positivity

theorem winner_average {d : ℕ} [NeZero d] {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    {f : ℂ → ℝ} (hf : Integrable f gaussianLine)
    (h : ∀ z : ℂ, f z ≤ C * (1+|‖z‖^2 - log d|)^2 * exp (-c * m d (‖z‖^2))) :
    (∫ z, f z ∂gaussianLine) ≤ C * winnerCoeff c / d := by
  let H (x : ℝ) := C * (1+|x - log d|)^2 * exp (-c * m d x)
  let K := C * (cap 2 c * cap 2 (1/2)) / d
  have hd : (0:ℝ) < d := Nat.cast_pos.mpr (NeZero.pos _)
  have h1 := cap_pos 2 hc
  have h2 := cap_pos 2 (show (0:ℝ)<1/2 by norm_num)
  have hK : 0 ≤ K := by unfold K; positivity
  have hh (x : ℝ) : exp (-x) * H x ≤ K * tail (x-log d) := by
    have hm : exp (-(x-log d)) = m d x := by
      rw [neg_sub,sub_eq_add_neg,exp_add,exp_log hd]; rfl
    have he := kernel 0 hc (x-log d)
    rw [hm,pow_zero,mul_one] at he
    have hx := mul_le_mul_of_nonneg_right he (sq_nonneg (1+|x-log d|))
    rw [mul_assoc (cap _ _)] at hx
    have hz := hx.trans (mul_le_mul_of_nonneg_left (poly_tail 2 (x-log d)) h1.le)
    unfold H K
    unfold m at *
    rw [div_mul_eq_mul_div,le_div_iff₀ hd]
    linarith only [mul_le_mul_of_nonneg_left hz hC]
  have hi : Integrable (fun x : ℝ => K * tail (x-log d)) :=
    (tail_int.1.comp_sub_right (log d)).const_mul K
  have hM : Measurable H := by unfold H m; fun_prop
  have hH : IntegrableOn (fun x => exp (-x) * H x) (Ioi 0) := by
    refine hi.integrableOn.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (by unfold H; positivity)]
    exact hh _
  refine (integral_mono hf ((gaussianLine_radial_int hM).mpr hH) h).trans ?_
  rw [integral_gaussian_radius hM]
  refine (integral_mono hH hi.integrableOn hh).trans ?_
  refine (setIntegral_le_integral hi (ae_of_all _ fun x ↦ mul_nonneg hK (exp_pos _).le)).trans_eq ?_
  rw [integral_const_mul,integral_sub_right_eq_self tail,tail_int.2,winnerCoeff]
  unfold K
  ring

end ErrorIntegral
end C1
