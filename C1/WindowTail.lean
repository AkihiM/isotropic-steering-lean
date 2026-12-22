import C1.Far

/-! §3. Conditional upper tails of a complex Gaussian with a displaced mean.
The estimates below include zero conditional variance. -/
noncomputable section
open MeasureTheory Real Filter
open scoped ENNReal
namespace C1.WindowTail

def tail (x : ℝ) (a : ℂ) (w : ℝ) : ℝ :=
  gaussianLine.real {ζ | x < ‖a + (Real.sqrt w : ℂ) * ζ‖ ^ 2}

lemma tail_le_one (x : ℝ) (a : ℂ) (w : ℝ) : tail x a w ≤ 1 :=
  measureReal_le_one

lemma triangle {x t r w : ℝ} {a : ℂ} (hx : 0 ≤ x) (ht : 0 ≤ t)
    (hw : 0 ≤ w) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (ha : ‖a‖^2 ≤ (1-r)^2*x) (hb : w*t ≤ r^2*x) :
    tail x a w ≤ exp (-t) := by
  have hh : ‖a‖ ≤ (1-r) * √x := by
    apply le_of_sq_le_sq _ (mul_nonneg (sub_nonneg.mpr hr') (sqrt_nonneg _))
    rw [mul_pow,sq_sqrt hx]
    exact ha
  have hs : {ζ : ℂ | x < ‖a + (Real.sqrt w : ℂ) * ζ‖ ^ 2} ⊆ {ζ | t < ‖ζ‖^2} := by
    intro ζ h
    change x < ‖a + _‖ ^ 2 at h
    change t < ‖ζ‖ ^ 2
    by_contra! he
    have he' : ‖(Real.sqrt w : ℂ) * ζ‖ ≤ r * √x := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),
        mul_pow,mul_pow,sq_sqrt hx,sq_sqrt hw]
      exact (mul_le_mul_of_nonneg_left he hw).trans hb
    have hsum := (norm_add_le a ((Real.sqrt w : ℂ) * ζ)).trans (add_le_add hh he')
    rw [show (1-r)*√x + r*√x = √x by ring] at hsum
    exact (not_lt_of_ge ((pow_le_pow_left₀ (norm_nonneg _) hsum 2).trans_eq (sq_sqrt hx))) h
  exact (measureReal_mono hs).trans_eq (by
    rw [Measure.real,gaussianLine_tail ht,ENNReal.toReal_ofReal (exp_pos _).le])

/-- Second inequality in (3.7), with C=e and c=1/16. -/
theorem general {L x w : ℝ} {a : ℂ} (hL : 0 ≤ L) (hx : L ≤ x)
    (hw : 0 ≤ w) (hw' : w ≤ 1) (ha : ‖a‖^2 ≤ (1-w)*(x+2)) :
    tail x a w ≤ exp (1-L*w/16) := by
  by_cases hs : L*w < 4
  · exact (tail_le_one _ _ _).trans (one_le_exp_iff.mpr (by linarith))
  have hsx : 4 ≤ x*w := (not_lt.mp hs).trans (mul_le_mul_of_nonneg_right hx hw)
  have hx' := hL.trans hx
  refine (triangle (t := L*w/16) (r := w/4) hx' (by positivity) hw
    (by positivity) (by linarith) ?_ ?_).trans (exp_le_exp.mpr (by linarith))
  · nlinarith only [ha,hsx,hw,mul_nonneg (sq_nonneg w) hx']
  · nlinarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg w)]

/-- Tiny correlations retain the leading coefficient of the unshifted tail. -/
theorem small {L x w : ℝ} {a : ℂ} (hL : 4 ≤ L) (hx : L ≤ x) (hx' : x ≤ 2*L)
    (hw : 0 ≤ w) (hw' : w ≤ 1) (ho : 1-w ≤ 1/L^8)
    (ha : ‖a‖^2 ≤ (1-w)*(x+2)) :
    tail x a w ≤ exp (8/L^3-x) := by
  have hL0 : 0 < L := by linarith
  have hL4 : 2 ≤ L^4 := by linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hL 4]
  have hx0 : 0 ≤ x := by linarith
  have ht : 0 ≤ x-8/L^3 := by
    apply sub_nonneg.mpr
    rw [div_le_iff₀ (by positivity)]
    have h3 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hL 3
    nlinarith
  rw [← neg_sub]
  refine triangle (r := 1-2/L^4) hx0 ht hw
    (sub_nonneg.mpr ((div_le_one (by positivity)).mpr hL4))
    (sub_le_self _ (by positivity)) ?_ ?_
  · have hu := (mul_le_mul_of_nonneg_right ho (by linarith : 0 ≤ x+2))
    have h' : 1/L^8 * (x+2) ≤ (2/L^4)^2 * x := by
      rw [div_pow,← pow_mul,show (4:ℕ)*2 = 8 by rfl]
      field_simp
      linarith
    /- Here r in triangle is the *noise* share. -/
    rw [sub_sub_cancel]
    exact (ha.trans hu).trans h'
  · exact (mul_le_of_le_one_left ht hw').trans (by
      have hh : 4*x/L^4 ≤ 8/L^3 := by field_simp; linarith
      have he : (1-2/L^4)^2*x = x - 4*x/L^4 + (2/L^4)^2*x := by ring
      rw [he]
      linarith [mul_nonneg (sq_nonneg (2/L^4)) hx0])

end C1.WindowTail
