import C1.ErrorIntegralCoupling

/-!
# Regression onto a pair of interpolated coordinates

The normal equations describe the projection in the original Gaussian block
together with its independent noise block. This computes the shift and the
variance without a dimension-dependent inverse covariance estimate.
-/
noncomputable section
open Real MeasureTheory Set Matrix Finset
namespace C1
open ErrorIntegral
variable {d n : ℕ}

private lemma mass_plus (v w : Vec d) :
    mass (v+w) = mass v + mass w + 2 * (star v ⬝ᵥ w).re := by
  rw [← Complex.ofReal_re (mass _), ← dot_mass, star_add, add_dotProduct,
    dotProduct_add, dotProduct_add, dot_mass, dot_mass, reverse_inner w v]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.conj_re]
  ring

private lemma mass_scalar (v : Vec d) (a : ℂ) :
    mass (a • v) = ‖a‖^2 * mass v := by
  simp only [mass, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]

namespace Frame
variable (F : Frame d n)

/-- A coefficient of the least squares predictor; swap i,j for the other. -/
def regA (i j : Fin n) (t : ℝ) (l : Fin n) : ℂ :=
  let r := (t:ℂ) * (star (F.v i) ⬝ᵥ F.v j)
  ((t:ℂ) * (star (F.v i) ⬝ᵥ F.v l) - r * ((t:ℂ) * (star (F.v j) ⬝ᵥ F.v l))) /
    (1 - r * star r)

def regVector (i j : Fin n) (t : ℝ) (l : Fin n) : Vec d :=
  F.regA i j t l • F.v i + F.regA j i t l • F.v j

def regNoise (i j : Fin n) (t : ℝ) (l : Fin n) : ℝ :=
  ‖F.regA i j t l‖^2 + ‖F.regA j i t l‖^2

/-- Squared norm of the residual vector in the two independent blocks. -/
def regVariance (i j : Fin n) (t : ℝ) (l : Fin n) : ℝ :=
  t * mass (F.v l - F.regVector i j t l) + (1-t) * (1 + F.regNoise i j t l)

def regShift (i j : Fin n) (t : ℝ) (z w : ℂ) (l : Fin n) : ℂ :=
  star (F.regA i j t l) * z + star (F.regA j i t l) * w

theorem regNormal {i j : Fin n} (h : F.correlation i j < 1) {t : ℝ}
    (ht : t ∈ Ioc (0:ℝ) 1) (l : Fin n) :
    (t:ℂ) * (star (F.v i) ⬝ᵥ (F.v l - F.regVector i j t l)) =
      ((1-t:ℝ):ℂ) * F.regA i j t l := by
  let r := (t:ℂ) * (star (F.v i) ⬝ᵥ F.v j)
  have hr : ‖r‖ < 1 := by
    rw [show r = _ from rfl, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) h
  have hn : 1 - r * star r ≠ 0 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_one,
      ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (by nlinarith [norm_nonneg r])
  have he : (t:ℂ) * (star (F.v j) ⬝ᵥ F.v i) = star r := by
    rw [show r = _ from rfl, star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm _ (t:ℂ),
      reverse_inner (F.v j) (F.v i)]
  have hb : F.regA i j t l + r * F.regA j i t l = (t:ℂ) * (star (F.v i) ⬝ᵥ F.v l) := by
    simp only [regA, he, show (t:ℂ) * (star (F.v i) ⬝ᵥ F.v j) = r from rfl,
      star_star, mul_comm (star r) r]
    field_simp
    ring
  rw [regVector, dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul,
    dot_mass, F.norm_one, Complex.ofReal_one, Complex.ofReal_sub, Complex.ofReal_one,
    smul_eq_mul, smul_eq_mul]
  unfold r at hb
  linear_combination -hb

private theorem regIdentity {i j : Fin n} (h : F.correlation i j < 1) {t : ℝ}
    (ht : t ∈ Ioc (0:ℝ) 1) (l : Fin n) :
    F.regVariance i j t l + (t * mass (F.regVector i j t l) +
      (1-t) * F.regNoise i j t l) = 1 := by
  have hs : F.correlation j i < 1 := by
    rw [correlation, reverse_inner, Complex.norm_conj]
    exact h
  have h1 := F.regNormal h ht l
  have h2 := F.regNormal hs ht l
  rw [show F.regVector j i t l = F.regVector i j t l from add_comm _ _] at h2
  let u := F.regVector i j t l
  let w := F.v l - u
  have he : (t:ℂ) * (star u ⬝ᵥ w) = (((1-t) * F.regNoise i j t l : ℝ) : ℂ) := by
    unfold u
    rw [regVector, star_add, star_smul, star_smul,
      add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, mul_add,
      mul_left_comm (t:ℂ), mul_left_comm (t:ℂ), show w = F.v l - F.regVector i j t l from rfl,
      h1, h2, regNoise, Complex.ofReal_mul, Complex.ofReal_add,
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
      ← Complex.mul_conj, Complex.star_def]
    ring
  have he' := congrArg Complex.re he
  rw [Complex.re_ofReal_mul, Complex.ofReal_re] at he'
  have hv := mass_plus u w
  rw [show u + w = F.v l from add_sub_cancel _ _, F.norm_one] at hv
  change (t * mass w + (1-t) * (1+F.regNoise i j t l)) +
    (t * mass u + (1-t) * F.regNoise i j t l) = 1
  linarith only [he', congrArg (fun a => t*a) hv]

private theorem regVector_lower {i j : Fin n} (h : F.correlation i j ≤ 1/2)
    (t : ℝ) (l : Fin n) :
    F.regNoise i j t l ≤ 2 * mass (F.regVector i j t l) := by
  let a := F.regA i j t l
  let b := F.regA j i t l
  let y := star (a • F.v i) ⬝ᵥ (b • F.v j)
  have he : ‖y‖ = ‖a‖ * ‖b‖ * F.correlation i j := by
    unfold y
    rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, norm_mul, norm_mul, norm_star, ← mul_assoc]
    rfl
  have hu := (abs_le.mp (Complex.abs_re_le_norm y)).1
  rw [he] at hu
  rw [regVector, mass_plus, mass_scalar, mass_scalar, F.norm_one, F.norm_one]
  change ‖a‖^2 + ‖b‖^2 ≤ 2*(‖a‖^2*1 + ‖b‖^2*1 + 2*y.re)
  nlinarith only [hu, sq_nonneg (‖a‖-‖b‖),
    mul_le_mul_of_nonneg_left h (mul_nonneg (norm_nonneg a) (norm_nonneg b))]

theorem regVariance_bounds {i j : Fin n} (h : F.correlation i j < 1) {t : ℝ}
    (ht : t ∈ Ioc (0:ℝ) 1) (l : Fin n) :
    1 - F.spanLength i j l ^ 2 ≤ F.regVariance i j t l ∧ F.regVariance i j t l ≤ 1 := by
  have hq (k) (hk : k ∈ ({i,j} : Finset (Fin n))) : F.pairQ i j *ᵥ F.v k = 0 := by
    have he := Volume.Q_kills F.v _ (F.gram_pair_unit h)
    funext a
    exact congrArg (fun M => M a ⟨k,hk⟩) he
  have hx : F.pairQ i j *ᵥ (F.v l - F.regVector i j t l) = F.pairQ i j *ᵥ F.v l := by
    rw [regVector, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      hq i (by simp), hq j (by simp), smul_zero, smul_zero, add_zero, sub_zero]
  have hm (z : Vec d) : mass ((1-F.pairQ i j) *ᵥ z) = mass z - mass (F.pairQ i j *ᵥ z) := by
    rw [mass_mul, mass_mul, conjTranspose_sub, conjTranspose_one, F.pairQ_star,
      F.pairQ_idem h, comp_idem _ (F.pairQ_idem h), quad_sub, quad_one]
  have hn : 0 ≤ F.regNoise i j t l := by unfold regNoise; positivity
  constructor
  · have hb := mass_nonneg ((1-F.pairQ i j) *ᵥ (F.v l - F.regVector i j t l))
    rw [hm, hx] at hb
    have he := mass_nonneg ((1-F.pairQ i j) *ᵥ F.v l)
    rw [hm, F.norm_one] at he
    rw [spanLength, Real.sq_sqrt (mass_nonneg _), hm, F.norm_one, regVariance]
    linarith only [mul_nonneg ht.1.le hb,
      mul_nonneg (sub_nonneg.mpr ht.2) (add_nonneg hn he)]
  · linarith only [F.regIdentity h ht l,
      mul_nonneg ht.1.le (mass_nonneg (F.regVector i j t l)),
      mul_nonneg (sub_nonneg.mpr ht.2) hn]

theorem regShift_bound {i j : Fin n} (h : F.correlation i j ≤ 1/2) {t : ℝ}
    (ht : t ∈ Ioc (0:ℝ) 1) {x : ℝ} {z w : ℂ} (hz : ‖z‖ = √x) (hw : ‖w‖ = √x)
    (l : Fin n) : ‖F.regShift i j t z w l‖ ≤ 2 * F.spanLength i j l * √x := by
  have hc : F.correlation i j < 1 := by linarith
  have hn : 0 ≤ F.regNoise i j t l := by unfold regNoise; positivity
  have hu : F.regNoise i j t l ≤ 2 * F.spanLength i j l ^ 2 := by
    linarith only [F.regIdentity hc ht l, (F.regVariance_bounds hc ht l).1,
      mul_le_mul_of_nonneg_left (F.regVector_lower h t l) ht.1.le,
      mul_nonneg (sub_nonneg.mpr ht.2) hn]
  have ha : ‖F.regA i j t l‖ + ‖F.regA j i t l‖ ≤ 2 * F.spanLength i j l := by
    unfold regNoise at hu
    nlinarith only [hu, sq_nonneg (‖F.regA i j t l‖ - ‖F.regA j i t l‖),
      show 0 ≤ F.spanLength i j l from sqrt_nonneg _]
  rw [regShift]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_star, norm_star, hz, hw, ← add_mul]
  exact mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg _)

end Frame
end C1
