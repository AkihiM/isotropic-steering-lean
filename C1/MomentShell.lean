import C1.MomentBoundary

/-! Convert the derivative term to a one-coordinate radial shell and
pass to its zero-width limit inside the compact angular average. -/
noncomputable section
open Matrix MeasureTheory Finset Real Filter
open scoped Topology
namespace C1.Frame
open ErrorIntegral Tie
variable {d n : ℕ} (F : Frame d n) (T : Mat d) (S : Sets n) (i : Fin n)

def momentFlux (D : Test) :=
  ∫ g, D.active (S.erase i) F.v i (T *ᵥ F.v i) g ∂gaussian d

lemma flux_pin (D : Test) :
    F.momentFlux T S i D = ∫ z, 2 * D.slope (‖z‖^2) * F.smoothFace T S i D z ∂gaussianLine := by
  unfold momentFlux
  rw [integral_pin (F.norm_one i) (D.int_active _ _ _ _)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only [smoothFace]
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun g => ?_)
  have hp : Test.probe F.v (pin (F.v i) z g) i = z := inner_pin (F.norm_one i) z g
  simp only [Test.active,hp,Test.grad,field,lin,pairing,star_smul,smul_dotProduct,smul_eq_mul,
    Complex.real_smul,Complex.star_def,map_mul,Complex.conj_ofReal,← mul_assoc]
  rw [mul_assoc (↑(2 * D.slope (‖z‖ ^ 2)) : ℂ),Complex.re_ofReal_mul]
  ring

def fluxDensity (D : Test) (z : ℂ) := exp (-‖z‖^2) * F.smoothFace T S i D z

lemma fluxDensity_cont (D : Test) : Continuous (F.fluxDensity T S i D) :=
  (show Continuous (fun z : ℂ => exp (-‖z‖^2)) by fun_prop).mul (F.smoothFace_cont T S i D)

lemma flux_shell {x : ℝ} (hx : 0 < x) (k : ℕ) :
    F.momentFlux T S i (shell x k) =
      -2 * average (fun p => F.fluxDensity T S i (shell x k) (ringPoint x k p)) := by
  rw [F.flux_pin,line_area,← shell_average hx k (F.fluxDensity_cont T S i _),
    shellAverage,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [fluxDensity,shellDensity,shell]
  ring

lemma avg_circle (f : ℂ → ℝ) (hf : Continuous f) (x : ℝ) :
    average (fun p => exp (-x) * f (circle x p.2)) = exp (-x) * circleAverage f 0 (√x) := by
  have hc : Continuous (fun θ => exp (-x) * f (circle x θ)) := by unfold circle; fun_prop
  rw [average_angle hc,integral_const_mul]
  have he := circleAverage_eq_integral_add (f := f) (c := 0) (R := √x) (-π)
  rw [intervalIntegral.integral_comp_add_right (fun θ => f (circleMap 0 (√x) θ)),zero_add,
    show 2*π + -π = π by ring, intervalIntegral.integral_of_le (by linarith [pi_pos]),
    smul_eq_mul] at he
  rw [he]
  simp only [circleMap,zero_add,circle]
  ring

lemma flux_limit (hi : i ∈ S) (hp : 0 < Volume.prob F.v F.w S) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun k => F.momentFlux T S i (shell x k)) atTop
      (𝓝 (-2 * (exp (-x) * circleAverage (F.sharpFace T S i x) 0 (√x)))) := by
  let f := fun k p => F.fluxDensity T S i (shell x k) (ringPoint x k p)
  let v := fun p : ℝ × ℝ => exp (-x) * F.sharpFace T S i x (circle x p.2)
  have hc (k) : Continuous (f k) := (F.fluxDensity_cont T S i _).comp (ringPoint_cont x k)
  have hb (k : ℕ) (p) (hp' : p ∈ box) :
      |f k p| ≤ ∫ g, F.momentGuard T i (√(x+1)) g ∂gaussian d := by
    unfold f fluxDensity
    rw [abs_mul,abs_of_pos (exp_pos _)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr
      (sq_nonneg _)))).trans ?_
    exact F.smoothFace_bound T S i _ (ringPoint_le _ hp' _)
  have hl (p) (hp' : p ∈ box) : Tendsto (fun k => f k p) atTop (𝓝 (v p)) := by
    have hz := ((ringPoint_limit x p).norm.pow 2).neg.rexp
    rw [circle_norm,Real.sq_sqrt hx.le] at hz
    exact hz.mul (F.smoothFace_limit T S i hi hp x (ringPoint_le _ hp') (ringPoint_limit x p))
  have ht := (average_limit hc hb hl).const_mul (-2)
  rw [show average v = _ from avg_circle _ (F.sharpFace_cont T S i hi hp x) x] at ht
  simp_rw [F.flux_shell T S i hx]
  exact ht
end C1.Frame
