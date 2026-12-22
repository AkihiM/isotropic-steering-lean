import C1.MomentFormula
import C1.ErrorIntegralShell

/-! First-order Gaussian integration by parts with one extra linear factor. -/
noncomputable section
open Real MeasureTheory Matrix Finset
namespace C1.Moment
open ErrorIntegral Tie
variable {d n : ℕ} (D : Test) (S : Finset (Fin n)) (V : Fin n → Vec d)

def value (g : Vec d) := D.prodTest S (Test.probe V g)
def part (u v g : Vec d) :=
  (2*lin v g*lin u g - lin u v) * value D S V g
def term (u v : Vec d) (i : Fin n) (g : Vec d) :=
  lin u g * (value D (S.erase i) V g *
    pairing (D.grad (Test.probe V g i)) (Test.probe V v i))

lemma value_int : Integrable (value D S V) (gaussian d) :=
  int_bdd (by unfold value; fun_prop) (D.prod_le S <| Test.probe V ·)

lemma field_int (u : Vec d) : Integrable (fun g => lin u g * value D S V g) (gaussian d) := by
  refine (lin_int u).abs.mono' (by apply Continuous.aestronglyMeasurable; unfold lin dotProduct value; fun_prop) ?_
  filter_upwards with g
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (D.prod_le _ _)

lemma weighted_int (u v : Vec d) :
    Integrable (fun g => 2*lin v g * (lin u g * value D S V g)) (gaussian d) := by
  refine ((integrable_quad (proj u)).add (integrable_quad (proj v))).mono'
    (by apply Continuous.aestronglyMeasurable; unfold lin dotProduct value; fun_prop) ?_
  filter_upwards with g
  rw [Real.norm_eq_abs,← mul_assoc,abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) (D.prod_le _ _)).trans ?_
  change |2 * lin v g * lin u g| ≤ quad (proj u) g + quad (proj v) g
  rw [abs_le]
  constructor <;> linarith only [lin_sq u g,lin_sq v g,sq_nonneg (lin u g + lin v g),
    sq_nonneg (lin u g - lin v g)]

lemma part_int (u v : Vec d) : Integrable (part D S V u v) (gaussian d) := by
  have h := (weighted_int D S V u v).sub ((value_int D S V).const_mul (lin u v))
  unfold part
  simpa only [sub_mul,mul_assoc,Pi.sub_def] using! h

lemma term_int (u v : Vec d) (i : Fin n) : Integrable (term D S V u v i) (gaussian d) := by
  refine ((lin_int u).abs.mul_const (D.K * ‖Test.probe V v i‖)).mono'
    (by apply Continuous.aestronglyMeasurable; unfold term lin dotProduct pairing value; fun_prop) ?_
  filter_upwards with g
  rw [Real.norm_eq_abs,term,abs_mul,abs_mul]
  refine mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _) (D.prod_le _ _)).trans ?_)
    (abs_nonneg _)
  exact (abs_pairing _ _).trans (mul_le_mul_of_nonneg_right (D.grad_bound _) (norm_nonneg _))

lemma line (u v g : Vec d) :
    HasLineDerivAt ℝ (fun w => lin u w * value D S V w)
      (lin u v * value D S V g + ∑ i ∈ S, term D S V u v i g) g v := by
  have hf : HasDerivAt (fun r : ℝ => lin u (g+r • v)) (lin u v) 0 := by
    have he (r : ℝ) : lin u (g+r • v) = lin u g + r * lin u v := by
      simp [lin,dotProduct_smul,Complex.real_smul]
    simp_rw [he]
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (lin u v)).const_add (lin u g))
  have hp := D.prod_line S V g v
  unfold HasLineDerivAt at *
  have hh := hf.mul hp
  simp only [zero_smul,add_zero,Finset.mul_sum] at hh
  exact hh

lemma part_stein (u v : Vec d) :
    (∫ g, part D S V u v g ∂gaussian d) =
      ∑ i ∈ S, ∫ g, term D S V u v i g ∂gaussian d := by
  have hi := (value_int D S V).const_mul (lin u v)
  have ht (i) (_ : i ∈ S) := term_int D S V u v i
  have hj := integrable_finsetSum S ht
  have he := stein v (field_int D S V u) (hi.add hj) (weighted_int D S V u v)
    (fun g => line D S V u v g)
  rw [integral_add' hi hj] at he
  rw [← integral_finsetSum S ht]
  have hh : part D S V u v = (fun g => 2*lin v g * (lin u g * value D S V g)) -
      (fun g => lin u v * value D S V g) := by
    funext g
    rw [part,Pi.sub_apply]
    ring
  rw [hh,integral_sub' (weighted_int _ _ _ _ _) hi]
  exact sub_eq_iff_eq_add'.mpr he
end C1.Moment
