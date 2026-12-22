import C1.ErrorIntegralPrice

/-!
# Independent-noise interpolation in the ambient Gaussian space
-/

noncomputable section
open Real MeasureTheory Set Matrix Finset
namespace C1
open ErrorIntegral
variable {d n : ℕ}

def headBlock (g : Vec (d+n)) : Vec d := fun k => g (Fin.castAdd n k)
def tailBlock (g : Vec (d+n)) : Vec n := fun k => g (Fin.natAdd d k)

lemma append_dot (a : Vec d) (b : Vec n) (g : Vec (d+n)) :
    star (Fin.append a b) ⬝ᵥ g =
      star a ⬝ᵥ headBlock g + star b ⬝ᵥ tailBlock g := by
  rw [dotProduct, Fin.sum_univ_add]
  simp only [Pi.star_apply, Fin.append_left, Fin.append_right]
  rfl

lemma append_inner (a u : Vec d) (b v : Vec n) :
    star (Fin.append a b) ⬝ᵥ Fin.append u v = star a ⬝ᵥ u + star b ⬝ᵥ v := by
  rw [append_dot]
  congr 2
  · ext k; exact Fin.append_left _ _ _
  · ext k; exact Fin.append_right _ _ _

namespace Frame
variable (F : Frame d n)

def mix (t : ℝ) (i : Fin n) : Vec (d+n) :=
  Fin.append ((√t:ℂ) • F.v i) ((√(1-t):ℂ) • (Pi.single i 1 : Vec n))

def velocity (t : ℝ) (i : Fin n) : Vec (d+n) :=
  Fin.append (((2*√t)⁻¹:ℝ) • F.v i) ((-((2*√(1-t))⁻¹):ℝ) • (Pi.single i 1 : Vec n))

lemma mix_probe (t : ℝ) (g : Vec (d+n)) (i : Fin n) :
    Test.probe (F.mix t) g i =
      (√t:ℂ) * (star (F.v i) ⬝ᵥ headBlock g) + (√(1-t):ℂ) * tailBlock g i := by
  rw [Test.probe, mix, append_dot]
  simp [star_smul, smul_dotProduct]

lemma velocity_probe (t : ℝ) (g : Vec (d+n)) (i : Fin n) :
    Test.probe (F.velocity t) g i =
      ((2*√t)⁻¹:ℝ) • (star (F.v i) ⬝ᵥ headBlock g) + (-((2*√(1-t))⁻¹):ℝ) • tailBlock g i := by
  rw [Test.probe, velocity, append_dot]
  simp [star_smul, smul_dotProduct]

lemma mix_inner {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (i j : Fin n) :
    star (F.mix t i) ⬝ᵥ F.mix t j =
      (t:ℂ) * (star (F.v i) ⬝ᵥ F.v j) + if i=j then ((1-t:ℝ):ℂ) else 0 := by
  rw [mix, mix, append_inner]
  have hi : (√t:ℂ)*(√t:ℂ) = (t:ℂ) := by
    rw [← sq, ← Complex.ofReal_pow, Real.sq_sqrt ht.1]
  have hj : (√(1-t):ℂ)*(√(1-t):ℂ) = ((1-t:ℝ):ℂ) := by
    rw [← sq, ← Complex.ofReal_pow, Real.sq_sqrt (sub_nonneg.mpr ht.2)]
  simp only [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    Complex.star_def, Complex.conj_ofReal, ← mul_assoc, hi, hj]
  by_cases h : i=j <;> simp [h]

lemma mix_unit {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (i : Fin n) : mass (F.mix t i) = 1 := by
  apply Complex.ofReal_injective
  rw [← dot_mass, mix_inner _ ht, dot_mass, F.norm_one]
  simp

lemma mix_velocity {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (i j : Fin n) :
    star (F.mix t i) ⬝ᵥ F.velocity t j =
      if i=j then 0 else (star (F.v i) ⬝ᵥ F.v j) / 2 := by
  rw [mix, velocity, append_inner]
  have hi : (√t : ℂ) ≠ 0 := by exact_mod_cast (sqrt_pos.mpr ht.1).ne'
  have hj : (√(1-t) : ℂ) ≠ 0 := by exact_mod_cast (sqrt_pos.mpr (sub_pos.mpr ht.2)).ne'
  simp only [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    Complex.star_def, Complex.conj_ofReal, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_neg]
  by_cases h : i=j
  · subst j
    simp [dot_mass]
    field_simp
    ring
  simp [h]
  field_simp

lemma mix_deriv {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (g : Vec (d+n)) (i : Fin n) :
    HasDerivAt (fun r => Test.probe (F.mix r) g i) (Test.probe (F.velocity t) g i) t := by
  simp only [mix_probe, velocity_probe, ← Complex.real_smul]
  have hu := Real.hasDerivAt_sqrt ht.1.ne'
  have hv := (Real.hasDerivAt_sqrt (sub_pos.mpr ht.2).ne').comp t
    ((hasDerivAt_id' t).const_sub 1)
  simpa only [Function.comp_def, mul_neg, mul_one, one_div] using!
    (hu.smul_const (star (F.v i) ⬝ᵥ headBlock g)).add (hv.smul_const (tailBlock g i))

@[fun_prop] lemma mix_cont (i : Fin n) : Continuous (fun t => F.mix t i) := by
  apply continuous_pi
  intro k
  refine Fin.addCases ?_ ?_ k
  · intro a; simp only [mix, Fin.append_left, Pi.smul_apply]; fun_prop
  · intro a; simp only [mix, Fin.append_right, Pi.smul_apply]; fun_prop

lemma velocity_bound {a b t : ℝ} (ha : 0 < a) (hb : b < 1) (ht : t ∈ Icc a b)
    (g : Vec (d+n)) (i : Fin n) :
    ‖Test.probe (F.velocity t) g i‖ ≤
      (2*√a)⁻¹ * ‖Test.probe (F.mix 1) g i‖ +
      (2*√(1-b))⁻¹ * ‖Test.probe (F.mix 0) g i‖ := by
  rw [velocity_probe, mix_probe, mix_probe]
  simp only [sub_self, sqrt_zero, sqrt_one, Complex.ofReal_zero, Complex.ofReal_one, zero_mul,
    one_mul, add_zero, zero_add, sub_zero]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (2*√t)⁻¹),
    abs_of_nonneg (by positivity : 0 ≤ (2*√(1-t))⁻¹)]
  have hu : 0 < 1-b := sub_pos.mpr hb
  simp only [← one_div]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (one_div_le_one_div_of_le (by positivity : 0 < 2*√a)
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt ht.1) (by norm_num)))
    (norm_nonneg _))
    (mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le (by positivity : 0 < 2*√(1-b))
        (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (sub_le_sub_left ht.2 1)) (by norm_num))) (norm_nonneg _))

end Frame
end C1
