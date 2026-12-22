import C1.BLGradient

/-! Bessel contraction for the sum of the weighted complex gradients.
The formulation allows a missing subspace and zero weights. -/
noncomputable section
open Matrix MeasureTheory Real Finset Filter
open scoped ComplexConjugate
namespace C1.BL
variable {d n : ℕ}

lemma score_sum (v : Vec d) (g : Fin n → Vec d) :
    score v (∑ i, g i) = ∑ i, score v (g i) := dotProduct_sum _ _ _
lemma score_flip (v x : Vec d) : score v x = conj (score x v) := reverse_inner _ _

lemma R_add (a b e : ℂ) : R (a+b) e = R a e + R b e := by
  simp [R,add_mul]
lemma R_sub (a b e : ℂ) : R (a-b) e = R a e - R b e := by
  simp [R,sub_mul]
lemma R_sum_left (a : Fin n → ℂ) (e : ℂ) :
    R (∑ i, a i) e = ∑ i, R (a i) e := by
  simp only [R,map_sum,sum_mul,Complex.re_sum]
lemma R_diag (a : ℂ) : R a a = ‖a‖^2 := by
  rw [R,Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re]
lemma R_mul (a e b : ℂ) : R a (e * conj b) = R (a * b) e := by
  unfold R
  rw [map_mul]
  congr 1
  ring
lemma R_le_sq (a b : ℂ) : 2 * R a b ≤ ‖a‖^2 + ‖b‖^2 := by
  nlinarith only [(le_abs_self (R a b)).trans (R_bound a b),sq_nonneg (‖a‖-‖b‖)]

structure Family (d n : ℕ) where
  v : Fin n → Vec d
  w : Fin n → ℝ
  nn : ∀ i, 0 ≤ w i
  unit : ∀ i, w i ≠ 0 → mass (v i) = 1
  bessel : ∀ g : Vec d, (∑ i, w i * ‖score (v i) g‖^2) ≤ mass g
  T : Fin n → Test

namespace Family
variable (F : Family d n)

def combine (a : Fin n → ℂ) := ∑ i, F.w i • (a i • F.v i)

lemma component (a : Fin n → ℂ) (i : Fin n) : score (F.v i) (F.combine a) =
    ∑ j, F.w j • (a j * score (F.v i) (F.v j)) := by
  simp only [combine,score_sum,score_real,score_scale]

lemma dot (a : Fin n → ℂ) :
    ∑ i, F.w i * R (score (F.v i) (F.combine a)) (a i) = mass (F.combine a) := by
  have h : (score (F.combine a) (F.combine a)).re = mass (F.combine a) := by
    rw [score,dot_mass,Complex.ofReal_re]
  refine Eq.trans ?_ h
  conv_rhs => rw [show score (F.combine a) (F.combine a) =
    ∑ i, F.w i • (a i * score (F.combine a) (F.v i)) by
      conv_lhs => rhs; unfold combine
      simp only [score_sum,score_real,score_scale]]
  rw [Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [score_flip (F.combine a),R,mul_comm (conj _)]
  simp [Complex.real_smul]

lemma contraction (a : Fin n → ℂ) :
    (∑ i, F.w i * R (score (F.v i) (F.combine a) - a i) (a i)) ≤ 0 := by
  simp only [R_sub,R_diag,mul_sub,sum_sub_distrib,F.dot]
  apply sub_nonpos.mpr
  have h := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left
    (R_le_sq (score (F.v i) (F.combine a)) (a i)) (F.nn i)
  simp only [mul_add,mul_left_comm (F.w _) 2,sum_add_distrib,← mul_sum,F.dot] at h
  linarith only [h,F.bessel (F.combine a)]

def a (t : ℝ) (g : Vec d) (j : Fin n) := (F.T j).field t (score (F.v j) g)
def b (t : ℝ) (g : Vec d) (i : Fin n) :=
  score (F.v i) (F.combine (F.a t g)) - F.a t g i

lemma a_meas (t : ℝ) (j : Fin n) : Measurable (fun g => F.a t g j) :=
  ((F.T j).field_meas t).comp (score_meas _)
lemma b_meas (t : ℝ) (i : Fin n) : Measurable (fun g => F.b t g i) := by
  simp only [b,F.component]
  have ha := F.a_meas t
  fun_prop

def bCap (i : Fin n) :=
  (∑ j, F.w j * ((F.T j).floor⁻¹ * (F.T j).K * ‖score (F.v i) (F.v j)‖)) + (F.T i).floor⁻¹ * (F.T i).K

lemma b_bound (t : ℝ) (g : Vec d) (i : Fin n) : ‖F.b t g i‖ ≤ F.bCap i := by
  refine (norm_sub_le _ _).trans (add_le_add ?_ ((F.T i).field_bound t _))
  rw [F.component]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (F.nn j),norm_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    ((F.T j).field_bound t _) (norm_nonneg _)) (F.nn j)

lemma bCap_nonneg (i : Fin n) : 0 ≤ F.bCap i :=
  (norm_nonneg _).trans (F.b_bound 0 0 i)

end Family
end C1.BL
