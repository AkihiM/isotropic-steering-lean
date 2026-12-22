import C1.ErrorIntegralAverage

/-! Resolve the relative phase of the two boundary coordinates. -/
noncomputable section
open Real MeasureTheory Set Matrix
namespace C1.ErrorIntegral

def turn (θ : ℝ) := Complex.exp (θ*Complex.I)
lemma turn_norm (θ : ℝ) : ‖turn θ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
lemma turn_add (θ u : ℝ) : turn (θ+u) = turn θ * turn u := by
  rw [turn, Complex.ofReal_add, add_mul, Complex.exp_add]
  rfl

lemma pairing_turn {e : ℂ} (he : ‖e‖ = 1) (z w : ℂ) :
    pairing (e*z) (e*w) = pairing z w := by
  have ht : star e * e = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, he]
    norm_num
  rw [pairing, pairing, star_mul, mul_assoc, ← mul_assoc (star e), ht, one_mul]

lemma circle_periodic (x θ : ℝ) : circle x (θ+2*π) = circle x θ := by
  rw [circle, circle, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, add_mul,
    Complex.exp_periodic]

lemma angle_shift {f : ℝ → ℝ} (hf : Function.Periodic f (2*π)) (a : ℝ) :
    (∫ θ in Ioc (-π) π, f (θ+a)) = ∫ θ in Ioc (-π) π, f θ := by
  have hp : -π ≤ π := by linarith [pi_pos]
  rw [← intervalIntegral.integral_of_le hp, ← intervalIntegral.integral_of_le hp,
    intervalIntegral.integral_comp_add_right]
  simpa only [show -π + a + 2*π = π+a by ring, show -π + 2*π = π by ring] using
    hf.intervalIntegral_add_eq (-π+a) (-π)

lemma pairing_circle {x : ℝ} (hx : 0 < x) (θ r : ℝ) :
    pairing (circle x θ) ((r:ℂ) * (√x:ℂ)) = r*x*Real.cos θ := by
  rw [pairing_expand, circle]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re]
  linear_combination r * cos θ * Real.sq_sqrt hx.le

lemma joint_circle {x : ℝ} (hx : 0 < x) {r : ℝ} (hr : 0 ≤ r) (h1 : r < 1)
    (θ : ℝ) :
    exp (-x) * exp (-(‖circle x θ - (r:ℂ) * (√x:ℂ)‖^2 / (1-r^2))) / (1-r^2) =
      density r x θ := by
  have he : ‖circle x θ - (r:ℂ) * (√x:ℂ)‖^2 = x + r^2*x - 2*(r*x*cos θ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, circle_norm, norm_mul, mul_pow, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Real.sq_sqrt hx.le]
    simp only [map_mul, Complex.conj_ofReal]
    rw [circle]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re]
    linear_combination -2*r*cos θ * Real.sq_sqrt hx.le
  rw [he, density, ← exp_add, div_eq_inv_mul]
  have hgap : 0 < 1-r^2 := by nlinarith
  have hsum : 0 < 1+r := by positivity
  congr 2
  field_simp
  ring

end C1.ErrorIntegral

namespace C1.Frame
open ErrorIntegral
variable {d n : ℕ} (F : Frame d n)

def offset (i j : Fin n) := Complex.arg (star (F.v j) ⬝ᵥ F.v i)

lemma rotated_corr (i j : Fin n) : star (F.v j) ⬝ᵥ F.v i =
    turn (F.offset i j) * (F.corr i j:ℂ) := by
  rw [mul_comm, F.corr_eq, show ‖star (F.v i) ⬝ᵥ F.v j‖ =
    ‖star (F.v j) ⬝ᵥ F.v i‖ by rw [reverse_inner, Complex.norm_conj], offset, turn,
    Complex.norm_mul_exp_arg_mul_I]

lemma phase_eval (i j : Fin n) (x θ : ℝ) :
    F.boundaryPhase i j x θ = turn (F.offset i j) * circle x θ := by
  unfold boundaryPhase
  have he : star (star (F.v i) ⬝ᵥ F.v j) = star (F.v j) ⬝ᵥ F.v i := by
    rw [Complex.star_def, ← reverse_inner]
  have hu : (if star (F.v i) ⬝ᵥ F.v j = 0 then 1 else
      star (star (F.v i) ⬝ᵥ F.v j) / (‖star (F.v i) ⬝ᵥ F.v j‖:ℂ)) = turn (F.offset i j) := by
    split
    next h =>
      rw [offset, ← he, h, star_zero, turn]
      simp
    next h =>
      have h' : (‖star (F.v i) ⬝ᵥ F.v j‖:ℂ) ≠ 0 := by
        exact_mod_cast norm_ne_zero_iff.mpr h
      rw [he, F.rotated_corr, F.corr_eq, mul_div_cancel_right₀ _ h']
  dsimp only
  rw [hu, circle, mul_comm]

lemma pairWeight_turn (i j : Fin n) (t : ℝ) {e : ℂ} (he : ‖e‖ = 1) (z w : ℂ) :
    F.pairWeight i j t (e*z) (e*w) = F.pairWeight i j t z w := by
  rw [pairWeight, pairWeight, ErrorIntegral.joint, ErrorIntegral.joint, norm_mul, he, one_mul,
    mul_left_comm _ e z, ← mul_sub, norm_mul, he, one_mul, mul_left_comm _ e z,
    pairing_turn he]

lemma pairWeight_eval {x : ℝ} (hx : 0 < x) {i j : Fin n}
    (h : F.correlation i j < 1) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) (θ : ℝ) :
    F.pairWeight i j t (√x:ℂ) (F.boundaryPhase i j x θ) =
      F.corr i j * x * (cos θ * density (t*F.corr i j) x θ) := by
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
  let e := turn (F.offset i j)
  have hn : ‖e‖ = 1 := turn_norm _
  have hr : star (F.mixCorr i j t) = e * ((t*F.corr i j : ℝ):ℂ) := by
    rw [F.mixCorr_eval h ht', Complex.star_def, map_mul, Complex.conj_ofReal,
      ← reverse_inner, F.rotated_corr, Complex.ofReal_mul, mul_left_comm]
  have hc : 0 ≤ F.corr i j := sqrt_nonneg _
  have hc' : F.corr i j < 1 := by rw [F.corr_eq]; exact h
  rw [pairWeight, ErrorIntegral.joint, F.phase_eval, F.rotated_corr, hr, mixGap,
    F.mixCorr_norm h ht', Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hx.le]
  change exp (-x) * exp (-(‖e * circle x θ - e * _ * _‖^2 / _)) / _ *
    pairing (e * circle x θ) (e * _ * _) = _
  rw [mul_assoc e _ (√x:ℂ), ← mul_sub, norm_mul, hn, one_mul, mul_assoc e _ (√x:ℂ),
    pairing_turn hn, pairing_circle hx,
    joint_circle hx (mul_nonneg ht.1.le hc) ((mul_le_of_le_one_left hc ht.2).trans_lt hc')]
  ring

end C1.Frame
