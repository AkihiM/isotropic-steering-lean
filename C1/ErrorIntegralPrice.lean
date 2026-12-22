import C1.ErrorIntegralStein

/-!
# A smooth Gaussian comparison identity

Integrate by parts twice in real directions v and i v. Orthogonality to
the active column eliminates its second derivative. The two real summands
recombine to the real part of the complex covariance pairing.
-/
noncomputable section
open Real MeasureTheory Matrix Finset
namespace C1.ErrorIntegral
variable {q n : ℕ}

@[fun_prop] lemma pairing_cont : Continuous (fun p : ℂ × ℂ => pairing p.1 p.2) := by
  unfold pairing
  fun_prop

lemma int_bdd {f : Vec q → ℝ} (hf : Continuous f) {b : ℝ} (h : ∀ g, |f g| ≤ b) :
    Integrable f (gaussian q) := by
  refine (integrable_const b).mono' hf.aestronglyMeasurable (.of_forall fun g => ?_)
  rw [Real.norm_eq_abs]
  exact h g

namespace Test
variable (T : Test)

def part (S : Finset (Fin n)) (V : Fin n → Vec q) (i : Fin n)
    (L : ℂ → ℝ) (g : Vec q) : ℝ :=
  L (T.grad (probe V g i)) * T.prodTest S (probe V g)

def traceTerm (S : Finset (Fin n)) (V : Fin n → Vec q) (i : Fin n)
    (L : ℂ → ℝ) (v : Vec q) (j : Fin n) (g : Vec q) : ℝ :=
  L (T.grad (probe V g i)) * (T.prodTest (S.erase j) (probe V g) *
    pairing (T.grad (probe V g j)) (probe V v j))

lemma part_line (S : Finset (Fin n)) (V : Fin n → Vec q) (i : Fin n)
    (L : ℂ → ℝ) (g v : Vec q) (hv : star (V i) ⬝ᵥ v = 0) :
    HasLineDerivAt ℝ (T.part S V i L)
      (∑ j ∈ S, T.traceTerm S V i L v j g) g v := by
  have hp := T.prod_line S V g v
  unfold HasLineDerivAt at *
  have he (r : ℝ) : probe V (g+r • v) i = probe V g i := by
    rw [probe, probe, dotProduct_add, dotProduct_smul, hv, smul_zero, add_zero]
  simp only [part, he, traceTerm, ← Finset.mul_sum]
  exact hp.const_mul _

lemma integral_part (S : Finset (Fin n)) (V : Fin n → Vec q) (i : Fin n)
    {L : ℂ → ℝ} (hL : Continuous L) (hb : ∀ z, |L z| ≤ ‖z‖) (v : Vec q) :
    Integrable (fun g => (2*(star v ⬝ᵥ g).re) * T.part S V i L g) (gaussian q) := by
  refine ((int_linear v).const_mul (2*T.K)).mono'
    (by apply Continuous.aestronglyMeasurable; unfold part probe dotProduct; fun_prop)
    (.of_forall fun g => ?_)
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2), part]
  rw [mul_right_comm (2:ℝ) T.K]
  have ha := (hb (T.grad (probe V g i))).trans (T.grad_bound _)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num))
    ((mul_le_of_le_one_right (abs_nonneg _) (T.prod_le _ _)).trans ha) (by positivity)
    (by positivity)

lemma integral_traceTerm (S : Finset (Fin n)) (V : Fin n → Vec q) (i : Fin n)
    {L : ℂ → ℝ} (hL : Continuous L) (hb : ∀ z, |L z| ≤ ‖z‖) (v : Vec q) (j : Fin n) :
    Integrable (T.traceTerm S V i L v j) (gaussian q) := by
  refine int_bdd (by unfold traceTerm probe pairing dotProduct; fun_prop)
    (b := T.K * (T.K * ‖probe V v j‖)) fun g => ?_
  simp only [traceTerm, abs_mul]
  exact mul_le_mul ((hb _).trans (T.grad_bound _))
    ((mul_le_of_le_one_left (abs_nonneg _) (T.prod_le _ _)).trans
      ((abs_pairing _ _).trans (mul_le_mul_of_nonneg_right (T.grad_bound _) (norm_nonneg _))))
    (by positivity) T.K0

theorem stein_part (S : Finset (Fin n)) (V : Fin n → Vec q) (i : Fin n)
    {L : ℂ → ℝ} (hL : Continuous L) (hb : ∀ z, |L z| ≤ ‖z‖)
    (v : Vec q) (hv : star (V i) ⬝ᵥ v = 0) :
    (∫ g, (2*(star v ⬝ᵥ g).re) * T.part S V i L g ∂gaussian q) =
      ∑ j ∈ S, ∫ g, T.traceTerm S V i L v j g ∂gaussian q := by
  have hi := fun j (_ : j ∈ S) => T.integral_traceTerm S V i hL hb v j
  rw [← integral_finsetSum S hi]
  refine stein v ?_ (integrable_finsetSum _ hi) (T.integral_part S V i hL hb v)
    (fun g => T.part_line S V i L g v hv)
  refine int_bdd (by unfold part probe dotProduct; fun_prop) (b := T.K) (fun g => ?_)
  rw [part, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (T.prod_le _ _)).trans
    ((hb _).trans (T.grad_bound _))

def active (S : Finset (Fin n)) (V : Fin n → Vec q) (i : Fin n) (v : Vec q) (g : Vec q) :=
  T.prodTest S (probe V g) * pairing (T.grad (probe V g i)) (star v ⬝ᵥ g)

def cross (S : Finset (Fin n)) (V : Fin n → Vec q) (i j : Fin n) (v : Vec q) (g : Vec q) :=
  T.prodTest (S.erase j) (probe V g) *
    pairing (T.grad (probe V g j)) ((probe V v j) * T.grad (probe V g i)) / 2

lemma active_le (S : Finset (Fin n)) (V : Fin n → Vec q) (i : Fin n) (v g : Vec q) :
    |T.active S V i v g| ≤ T.K * ‖star v ⬝ᵥ g‖ := by
  rw [active, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (T.prod_le _ _)).trans
    ((abs_pairing _ _).trans (mul_le_mul_of_nonneg_right (T.grad_bound _) (norm_nonneg _)))

lemma int_active (S : Finset (Fin n)) (V : Fin n → Vec q) (i : Fin n) (v : Vec q) :
    Integrable (T.active S V i v) (gaussian q) :=
  ((int_linear v).const_mul _).mono'
    (by apply Continuous.aestronglyMeasurable; unfold active probe pairing dotProduct; fun_prop)
    (.of_forall fun g => by rw [Real.norm_eq_abs]; exact T.active_le S V i v g)

private lemma combine_left (S : Finset (Fin n)) (V : Fin n → Vec q) (i : Fin n) (v g : Vec q) :
    T.active S V i v g = ((2*(star v ⬝ᵥ g).re) * T.part S V i Complex.re g +
      (2*(star (Complex.I • v) ⬝ᵥ g).re) * T.part S V i Complex.im g) / 2 := by
  rw [star_smul, smul_dotProduct, smul_eq_mul]
  simp only [active, part, pairing_expand, Complex.star_def, Complex.conj_I, neg_mul, Complex.neg_re,
    Complex.I_mul_re]
  ring

private lemma combine_right (S : Finset (Fin n)) (V : Fin n → Vec q) (i j : Fin n)
    (v g : Vec q) :
    T.cross S V i j v g = (T.traceTerm S V i Complex.re v j g +
      T.traceTerm S V i Complex.im (Complex.I • v) j g) / 2 := by
  have he : probe V (Complex.I • v) j = Complex.I * probe V v j := by
    rw [probe, probe, dotProduct_smul, smul_eq_mul]
  simp only [cross, traceTerm, he, pairing_expand, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im]
  ring

theorem price (S : Finset (Fin n)) (V : Fin n → Vec q) (i : Fin n) (v : Vec q)
    (hv : star (V i) ⬝ᵥ v = 0) :
    (∫ g, T.active S V i v g ∂gaussian q) =
      ∑ j ∈ S, ∫ g, T.cross S V i j v g ∂gaussian q := by
  let w := Complex.I • v
  have hw : star (V i) ⬝ᵥ w = 0 := by
    unfold w
    rw [dotProduct_smul, hv, smul_zero]
  have hR := T.stein_part S V i Complex.continuous_re Complex.abs_re_le_norm v hv
  have hI := T.stein_part S V i Complex.continuous_im Complex.abs_im_le_norm w hw
  simp_rw [T.combine_left S V i v, T.combine_right S V i]
  rw [integral_div, integral_add (T.integral_part S V i Complex.continuous_re
    Complex.abs_re_le_norm v) (T.integral_part S V i Complex.continuous_im Complex.abs_im_le_norm w),
    hR, hI, ← Finset.sum_add_distrib, Finset.sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_div, integral_add (T.integral_traceTerm S V i Complex.continuous_re
    Complex.abs_re_le_norm v j) (T.integral_traceTerm S V i Complex.continuous_im
      Complex.abs_im_le_norm w j)]

end Test
end C1.ErrorIntegral
