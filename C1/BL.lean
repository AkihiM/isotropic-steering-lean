import C1.BLTime

/-! The Gaussian geometric Brascamp–Lieb inequality of §3 for positive
tests with bounded gradients. Interpolation uses the angle of rotation,
and avoids the second derivatives of the usual Ornstein–Uhlenbeck proof. -/
noncomputable section
open Matrix MeasureTheory Real Finset Filter
namespace C1.BL.Family
variable {d n : ℕ} (F : Family d n)

def energy (i : Fin n) (t : ℝ) (g : Vec d) :=
  (F.w i / 2) * (-sin t * R (F.K i t g) ((F.T i).D t (score (F.v i) g)))

lemma energy_int (i : Fin n) (t : ℝ) : Integrable (F.energy i t) (gaussian d) := by
  have hm : Measurable (fun g => R (F.K i t g) ((F.T i).D t (score (F.v i) g))) :=
    by
      have h1 := F.K_meas i t
      have h2 := (F.T i).D_meas t
      have h3 := score_meas (F.v i)
      unfold R
      fun_prop
  unfold energy
  refine Integrable.const_mul ?_ (F.w i / 2)
  refine Integrable.const_mul ?_ (-sin t)
  refine Integrable.of_bound hm.aestronglyMeasurable ((F.T i).floor⁻¹*F.bCap i * (F.T i).K)
    (ae_of_all _ fun g => ?_)
  rw [Real.norm_eq_abs]
  exact (R_bound _ _).trans (mul_le_mul (F.K_bound i t g) ((F.T i).D_bound t (score (F.v i) g))
    (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr (F.T i).pos.le) (F.bCap_nonneg i)))

lemma energy_eq (i : Fin n) (t : ℝ) (g : Vec d) :
    F.energy i t g = (-sin t * cos t * F.J t g / 2) *
      (F.w i * R (F.b t g i) (F.a t g i)) := by
  rw [energy,K,R_scale,F.H_eq,a,Test.field,R_smul]
  ring

lemma energy_identity (i : Fin n) (t : ℝ) :
    (∫ g, F.contribution i t g ∂gaussian d) = ∫ g, F.energy i t g ∂gaussian d := by
  by_cases hi : F.w i = 0
  · simp [energy,contribution,hi]
  have h := (F.probe i hi t).identity (F.T i) t (F.unit _ hi)
  change (∫ g, F.H i t g * (F.T i).slope t (score (F.v i) g) ∂gaussian d) =
      (∫ g, -sin t * R (F.K i t g) ((F.T i).D t (score (F.v i) g)) ∂gaussian d) / 2 at h
  unfold contribution energy
  rw [integral_const_mul,integral_const_mul,h]
  ring

lemma derivative_nonneg (t : ℝ) (ht : t ∈ Set.Icc 0 (π/2)) :
    0 ≤ deriv F.average t := by
  have hs := sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans (by linarith [pi_pos]))
  have hc := cos_nonneg_of_neg_pi_div_two_le_of_le
    ((by linarith [pi_pos] : -(π/2) ≤ 0).trans ht.1) ht.2
  rw [(F.average_diff t).deriv]
  simp_rw [F.energy_identity]
  rw [← integral_finsetSum _ fun i _ => F.energy_int i t]
  apply integral_nonneg
  intro g
  simp_rw [F.energy_eq]
  rw [← mul_sum,neg_mul,neg_mul,neg_div,neg_mul]
  exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (div_nonneg
    (mul_nonneg (mul_nonneg hs hc) (F.J_pos t g).le) (by norm_num))
    (F.contraction (F.a t g)))

lemma monotone : MonotoneOn F.average (Set.Icc 0 (π/2)) :=
  monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun t _ => (F.average_diff t).continuousAt.continuousWithinAt)
    (fun t _ => (F.average_diff t).differentiableAt.differentiableWithinAt)
    (fun t ht => F.derivative_nonneg t (interior_subset ht))

theorem inequality :
    (∫ g, exp (∑ i, F.w i * log ((F.T i).f (score (F.v i) g))) ∂gaussian d) ≤
      exp (∑ i, F.w i * log (∫ z, (F.T i).f z ∂gaussianLine)) := by
  have hp : 0 ≤ π/2 := by positivity
  have h := F.monotone (Set.left_mem_Icc.mpr hp) (Set.right_mem_Icc.mpr hp) hp
  simpa [average,J,total,Test.P,mix,sin_pi_div_two,cos_pi_div_two] using h

end C1.BL.Family
