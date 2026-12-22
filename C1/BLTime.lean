import C1.BLProbe

/-! Differentiation of the interpolating Gaussian expectation.
An integrable majorant is uniform on the full time interval. -/
noncomputable section
open Matrix MeasureTheory Real Finset Filter
namespace C1.BL

def r₁ := ∫ z : ℂ, ‖z‖ ∂gaussianLine
lemma r₁_nonneg : 0 ≤ r₁ := integral_nonneg fun z => norm_nonneg z

lemma Test.slope_bound (T : Test) (t : ℝ) (u : ℂ) :
    ‖T.slope t u‖ ≤ T.K * (‖u‖ + r₁) := by
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono (T.time u t).1.norm (((integrable_const ‖u‖).add norm_int).const_mul T.K)
    (T.slope_majorant t u)).trans_eq ?_
  simp only [Pi.add_apply,integral_const_mul,integral_add (integrable_const _) norm_int,
    integral_const,probReal_univ,one_smul,r₁]

namespace Family
variable {d n : ℕ} (F : Family d n)

def contribution (i : Fin n) (t : ℝ) (g : Vec d) :=
  F.w i * (F.H i t g * (F.T i).slope t (score (F.v i) g))

def envelope (i : Fin n) (g : Vec d) :=
  F.w i * ((F.T i).floor⁻¹ * ((F.T i).K * (‖score (F.v i) g‖ + r₁)))

lemma envelope_int (i : Fin n) : Integrable (F.envelope i) (gaussian d) :=
  (((((score_int _).norm.add (integrable_const _)).const_mul _).const_mul _).const_mul _)

lemma contribution_bound (i : Fin n) (t : ℝ) (g : Vec d) :
    ‖F.contribution i t g‖ ≤ F.envelope i g := by
  rw [contribution,norm_mul,norm_mul,Real.norm_eq_abs (F.w i),abs_of_nonneg (F.nn i)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (F.H_bound i t g) ((F.T i).slope_bound t _)
    (norm_nonneg _) (inv_nonneg.mpr (F.T i).pos.le)) (F.nn i)

lemma contribution_meas (i : Fin n) (t : ℝ) : Measurable (F.contribution i t) :=
  measurable_const.mul ((F.H_meas i t).mul (((F.T i).slope_meas t).comp (score_meas _)))

lemma contribution_int (i : Fin n) (t : ℝ) : Integrable (F.contribution i t) (gaussian d) :=
  (F.envelope_int i).mono' (F.contribution_meas i t).aestronglyMeasurable
    (ae_of_all _ (F.contribution_bound i t))

lemma J_diff (t : ℝ) (g : Vec d) : HasDerivAt (fun s => F.J s g)
    (∑ i, F.contribution i t g) t := by
  have h : HasDerivAt (fun s => F.total s g)
      (∑ i, F.w i * (F.T i).rate t (score (F.v i) g)) t :=
    HasDerivAt.fun_sum (u := univ)
      (A := fun i s => F.w i * log ((F.T i).P s (score (F.v i) g)))
      (fun i _ => (((F.T i).time _ t).2.log ((F.T i).P_pos t _).ne').const_mul _)
  have he : ∑ i, F.contribution i t g =
      exp (F.total t g) * (∑ i, F.w i * (F.T i).rate t (score (F.v i) g)) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [contribution,H_eq,Test.rate,J]
    ring
  rw [he]
  exact h.exp

def average (t : ℝ) := ∫ g, F.J t g ∂gaussian d

theorem average_diff (t : ℝ) : HasDerivAt F.average
    (∑ i, ∫ g, F.contribution i t g ∂gaussian d) t := by
  rw [← integral_finsetSum _ (fun i _ => F.contribution_int i t)]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F.J) (F' := fun s g => ∑ i, F.contribution i s g)
    (bound := fun g => ∑ i, F.envelope i g) Filter.univ_mem
    (.of_forall fun s => (F.J_meas s).aestronglyMeasurable) (F.J_int t)
    (integrable_finsetSum univ (fun i _ => F.contribution_int i t)).aestronglyMeasurable
    (ae_of_all _ fun g s _ => ?_) (integrable_finsetSum univ (fun i _ => F.envelope_int i))
    (ae_of_all _ fun g s _ => F.J_diff s g)).2
  exact (norm_sum_le _ _).trans (sum_le_sum fun i _ => F.contribution_bound i s g)

end Family
end C1.BL
