import C1.FlipBand

/-! Deterministic disk comparison including either possible endpoint rule. -/
noncomputable section
open Real Set
namespace C1.ErrorIntegral
variable {d : ℕ}

theorem band_cover (hd : 2 ≤ d) {x a : ℝ} (hx : 0 < x) (ha : 0 ≤ a) (ha' : a ≤ 1)
    {b u : ℂ} (hb : ‖b‖ = a * √x)
    (h : (x ≤ ‖u‖^2 ∧ ‖b + (√(1-a^2) : ℂ)*u‖^2 ≤ x) ∨
         (‖u‖^2 ≤ x ∧ x ≤ ‖b + (√(1-a^2) : ℂ)*u‖^2)) :
    ‖u‖^2 ∈ bandSet d x a := by
  let w := 1-a^2
  let v := (√w : ℂ)*u
  have hw : 0 ≤ w := by unfold w; nlinarith
  have hw' : w ≤ 1 := sub_le_self _ (sq_nonneg _)
  have hv : ‖v‖^2 = w*‖u‖^2 := by
    unfold v; rw [norm_mul,Complex.norm_real, Real.norm_eq_abs,mul_pow,sq_abs,Real.sq_sqrt hw]
  have h1 : (1-a)^2*x ≤ w*‖u‖^2 := by
    rcases h with h|h
    · have hq : (1-a)^2 ≤ w := by unfold w; nlinarith
      exact mul_le_mul hq h.1 hx.le hw
    · have hb' : √x ≤ ‖b+v‖ := (Real.sqrt_le_iff.mpr ⟨norm_nonneg _,h.2⟩)
      have he := hb'.trans (norm_add_le b v)
      have hl : (1-a)*√x ≤ ‖v‖ := by rw [hb] at he; linarith
      have hh := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr ha') (sqrt_nonneg _)) hl 2
      rwa [mul_pow,Real.sq_sqrt hx.le,hv] at hh
  have h2 : w*‖u‖^2 ≤ (1+a)^2*x := by
    rcases h with h|h
    · have hb' : ‖b+v‖ ≤ √x := (Real.le_sqrt (norm_nonneg _) hx.le).mpr h.2
      have hh := norm_sub_le (b+v) b
      rw [add_sub_cancel_left,hb] at hh
      have ht := pow_le_pow_left₀ (norm_nonneg _) (by linarith : ‖v‖ ≤ (1+a)*√x) 2
      rwa [hv,mul_pow,Real.sq_sqrt hx.le] at ht
    · exact mul_le_mul (by nlinarith) h.1 (sq_nonneg _) (sq_nonneg _)
  unfold bandSet
  split
  next hr =>
    have ha0 : a ≤ 1/10 := hr.trans ((le_mul_of_one_le_left (rho_range hd hx.le).1.le
      (by linarith : 1 ≤ 1+x)).trans (rho_range hd hx.le).2)
    have hw0 : 0 < w := by unfold w; nlinarith
    constructor
    · exact (mul_le_mul_of_nonneg_right (by nlinarith : 1-4*a ≤ (1-a)^2) hx.le).trans
        (h1.trans (mul_le_of_le_one_left (sq_nonneg _) hw'))
    · change ‖u‖^2 ≤ (1+8*a)*x
      apply (mul_le_mul_iff_right₀ hw0).mp
      rw [← mul_assoc]
      refine h2.trans (mul_le_mul_of_nonneg_right ?_ hx.le)
      unfold w
      nlinarith only [ha,mul_le_mul_of_nonneg_right ha0 (sq_nonneg a),
        mul_le_mul_of_nonneg_right ha0 ha]
  next =>
    change x*w/4 ≤ ‖u‖^2
    rcases hw.eq_or_lt with he|he
    · rw [← he]; simpa using sq_nonneg ‖u‖
    apply (mul_le_mul_iff_right₀ he).mp
    have hh := pow_le_pow_left₀ hw (show w ≤ 2*(1-a) by unfold w; nlinarith [sq_nonneg (1-a)]) 2
    linarith only [h1,mul_le_mul_of_nonneg_right hh hx.le]

end C1.ErrorIntegral
