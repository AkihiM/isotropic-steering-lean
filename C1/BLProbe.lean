import C1.BLFamily

/-! The product of smoothed factors and its derivative with respect to
a translation parallel to a frame column. -/
noncomputable section
open Matrix MeasureTheory Real Finset Filter
open scoped ComplexConjugate
namespace C1.BL
variable {d n : ℕ}

lemma Test.log_space (T : Test) (u v : ℂ) (t : ℝ) :
    HasDerivAt (fun h : ℝ => log (T.P t (u + h • v))) (cos t * R (T.field t u) v) 0 := by
  have h := (T.space u v t).log (by simpa using (T.P_pos t u).ne')
  simp only [zero_smul,add_zero] at h
  rw [field,R_scale,show cos t * ((T.P t u)⁻¹ * R (T.D t u) v) =
    cos t * R (T.D t u) v / T.P t u by ring]
  exact h

namespace Family
variable (F : Family d n)

def total (t : ℝ) (g : Vec d) :=
  ∑ j, F.w j * log ((F.T j).P t (score (F.v j) g))
def J (t : ℝ) (g : Vec d) := exp (F.total t g)
def H (i : Fin n) (t : ℝ) (g : Vec d) :=
  exp (F.total t g - log ((F.T i).P t (score (F.v i) g)))

lemma J_pos (t : ℝ) (g : Vec d) : 0 < F.J t g := exp_pos _
lemma J_le (t : ℝ) (g : Vec d) : F.J t g ≤ 1 :=
  exp_le_one_iff.mpr (sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos
    (F.nn _) (log_nonpos ((F.T j).P_pos _ _).le ((F.T j).P_upper _ _)))

lemma total_meas (t : ℝ) : Measurable (F.total t) := by
  exact Finset.measurable_fun_sum _ fun j _ =>
    measurable_const.mul ((((F.T j).P_meas t).comp (score_meas _)).log)
lemma J_meas (t : ℝ) : Measurable (F.J t) := (F.total_meas t).exp
lemma J_int (t : ℝ) : Integrable (F.J t) (gaussian d) := by
  refine Integrable.of_bound (F.J_meas t).aestronglyMeasurable 1 (ae_of_all _ fun g => ?_)
  rw [Real.norm_eq_abs,abs_of_pos (F.J_pos _ _)]
  exact F.J_le t g

lemma H_eq (i : Fin n) (t : ℝ) (g : Vec d) :
    F.H i t g = F.J t g / (F.T i).P t (score (F.v i) g) := by
  rw [H,exp_sub,exp_log ((F.T i).P_pos _ _)]
  rfl
lemma H_meas (i : Fin n) (t : ℝ) : Measurable (F.H i t) :=
  ((F.total_meas t).sub ((((F.T i).P_meas t).comp (score_meas _)).log)).exp
lemma H_bound (i : Fin n) (t : ℝ) (g : Vec d) : ‖F.H i t g‖ ≤ (F.T i).floor⁻¹ := by
  rw [Real.norm_eq_abs,abs_of_pos (show 0 < F.H i t g from exp_pos _),F.H_eq,div_eq_mul_inv]
  exact (mul_le_of_le_one_left (inv_nonneg.mpr ((F.T i).P_pos t _).le)
    (F.J_le t g)).trans ((F.T i).inv_bound t _)

lemma log_component (i j : Fin n) (e : ℂ) (t : ℝ) (g : Vec d) :
    HasDerivAt (fun r : ℝ => log ((F.T j).P t (score (F.v j) (g+r • (e • F.v i)))))
      (cos t * R (F.a t g j * score (F.v i) (F.v j)) e) 0 := by
  simp only [score_add,score_real,score_scale]
  rw [score_flip (F.v j) (F.v i),← R_mul]
  exact (F.T j).log_space _ _ t

lemma total_derivative (i : Fin n) (e : ℂ) (t : ℝ) (g : Vec d) :
    HasDerivAt (fun r : ℝ => F.total t (g+r • (e • F.v i)))
      (cos t * R (score (F.v i) (F.combine (F.a t g))) e) 0 := by
  rw [F.component,R_sum_left,mul_sum]
  unfold total
  refine HasDerivAt.fun_sum (u := univ)
    (A := fun j (r : ℝ) => F.w j * log ((F.T j).P t (score (F.v j) (g+r • (e • F.v i)))))
    (fun j _ => ?_)
  rw [R_scale,mul_left_comm]
  exact (F.log_component i j e t g).const_mul _

def K (i : Fin n) (t : ℝ) (g : Vec d) := (cos t * F.H i t g) • F.b t g i

lemma H_diff (i : Fin n) (hi : F.w i ≠ 0) (t : ℝ) (g : Vec d) (e : ℂ) :
    HasDerivAt (fun r : ℝ => F.H i t (g+r • (e • F.v i))) (R (F.K i t g) e) 0 := by
  have h := ((F.total_derivative i e t g).sub (F.log_component i i e t g)).exp
  simp only [score_unit _ (F.unit i hi),mul_one,Pi.sub_apply,zero_smul,add_zero] at h
  rw [K,R_scale,b,R_sub,mul_comm (cos t),mul_assoc,mul_sub]
  exact h

lemma K_bound (i : Fin n) (t : ℝ) (g : Vec d) : ‖F.K i t g‖ ≤ (F.T i).floor⁻¹ * F.bCap i := by
  rw [K,norm_smul,norm_mul,Real.norm_eq_abs (cos t)]
  exact mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) (abs_cos_le_one _)).trans
    (F.H_bound i t g)) (F.b_bound t g i) (norm_nonneg _) (inv_nonneg.mpr (F.T i).pos.le)
lemma K_meas (i : Fin n) (t : ℝ) : Measurable (F.K i t) :=
  (measurable_const.mul (F.H_meas i t)).smul (F.b_meas t i)

def probe (i : Fin n) (hi : F.w i ≠ 0) (t : ℝ) : Probe (F.v i) where
  H := F.H i t
  K := F.K i t
  hm := F.H_meas i t
  km := F.K_meas i t
  A := (F.T i).floor⁻¹
  B := (F.T i).floor⁻¹ * F.bCap i
  hA := F.H_bound i t
  hB := F.K_bound i t
  diff := F.H_diff i hi t

end Family
end C1.BL
