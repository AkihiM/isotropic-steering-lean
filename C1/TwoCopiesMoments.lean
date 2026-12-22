import C1.Necessity

/-!
The complex projective second moment. We prove the entrywise identity using
only unitary invariance. Rotations of two coordinates determine the diagonal
entries, and phases kill every unpaired fourth moment.
-/
noncomputable section
open Matrix MeasureTheory
open scoped Matrix
open scoped ComplexConjugate
namespace C1.TwoCopies
open Necessity
variable {q : ℕ} [NeZero q]

omit [NeZero q] in
lemma continuous_col (i j : Fin q) : Continuous (fun U : Bases q ↦ Necessity.col U i j) :=
  continuous_subtypeVal.matrix_elem j i

def fourth (a : Fin q) : ℝ := ∫ U, ‖Necessity.col U a 0‖ ^ 4 ∂basisLaw q

lemma linear_fourth (a : Fin q) (v : Vec q) :
    (∫ U, ‖(U.valᴴ *ᵥ v) a‖ ^ 4 ∂basisLaw q) = mass v ^ 2 * fourth a := by
  by_cases hz : mass v = 0
  · simp [mass_eq_zero.mp hz, mass]
  let r := Real.sqrt (mass v)
  have hr := Real.sqrt_pos.mpr (lt_of_le_of_ne (mass_nonneg v) (Ne.symm hz))
  obtain ⟨V,hV⟩ := basis_first (gaussianRay v)
  have he : V.val *ᵥ Pi.single 0 1 = ((r⁻¹ : ℝ) : ℂ) • v := by
    simpa [gaussianRay,hz,r] using hV
  have hv : V.valᴴ *ᵥ v = (r : ℂ) • Pi.single 0 1 := by
    have h := congrArg (fun x ↦ V.valᴴ *ᵥ x) he
    simp only [mulVec_mulVec, show V.valᴴ * V.val = 1 from V.property.1,
      one_mulVec, mulVec_smul] at h
    rw [h,smul_smul,← Complex.ofReal_mul,mul_inv_cancel₀ hr.ne', Complex.ofReal_one,one_smul]
  rw [← integral_mul_left_eq_self (μ := basisLaw q)
    (fun U : Bases q ↦ ‖(U.valᴴ *ᵥ v) a‖ ^ 4) V, fourth, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with U
  change ‖((V.val * U.val)ᴴ *ᵥ v) a‖ ^ 4 = _
  rw [conjTranspose_mul, ← mulVec_mulVec, hv, mulVec_smul, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec_single_one, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr, show r^4 = mass v ^ 2 by rw [show 4=2*2 from rfl,pow_mul,Real.sq_sqrt (mass_nonneg v)]]
  simp [Necessity.col]

lemma diagonal_fourth (a i : Fin q) :
    (∫ U, ‖Necessity.col U a i‖ ^ 4 ∂basisLaw q) = fourth a := by
  simpa [Matrix.mulVec_single_one, Necessity.col, mass, Pi.single_apply, apply_ite norm, ite_pow]
    using linear_fourth a (Pi.single i 1)

lemma pair_fourth (a i j : Fin q) (hij : i ≠ j) (z : ℂ) (hz : ‖z‖ = 1) :
    (∫ U, ‖Necessity.col U a i + z * Necessity.col U a j‖ ^ 4 ∂basisLaw q) = 4 * fourth a := by
  let v : Vec q := Pi.single i 1 + Pi.single j (star z)
  have hv : mass v = 2 := by
    apply Complex.ofReal_injective
    rw [← dot_mass]
    simp [v,star_add ,dotProduct_add,hij,Ne.symm hij,
      Complex.mul_conj, Complex.normSq_eq_norm_sq,hz]
    norm_num
  have hU (U : Bases q) : ‖(U.valᴴ *ᵥ v) a‖ = ‖Necessity.col U a i + z * Necessity.col U a j‖ := by
    rw [← norm_star (Necessity.col U a i + z * Necessity.col U a j)]
    simp [v,Matrix.mulVec_add, Matrix.mulVec_single, Necessity.col]
  simpa only [hU,hv,show (2:ℝ)^2 = 4 by norm_num] using linear_fourth a v

private lemma scalar_fourth (x y : ℂ) :
    ‖x + 1 * y‖^4 + ‖x + (-1) * y‖^4 + ‖x + Complex.I * y‖^4 + ‖x + (-Complex.I) * y‖^4 =
      4 * ‖x‖^4 + 4 * ‖y‖^4 + 16 * (‖x‖^2 * ‖y‖^2) := by
  simp only [show 4 = 2 * 2 from rfl, pow_mul, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im]
  ring

def paired (a i j : Fin q) : ℝ := ∫ U, ‖Necessity.col U a i‖ ^ 2 * ‖Necessity.col U a j‖ ^ 2 ∂basisLaw q

lemma paired_eq (a i j : Fin q) :
    paired a i j = (1 + if i = j then 1 else 0) * fourth a / 2 := by
  by_cases hij : i = j
  · subst j
    simp only [paired, ← pow_add, show 2+2=4 by decide, diagonal_fourth, ite_true]
    ring
  rw [ite_eq_right hij]
  let F (z : ℂ) := fun U : Bases q ↦ ‖Necessity.col U a i + z * Necessity.col U a j‖ ^ 4
  have hf (z) : Integrable (F z) (basisLaw q) :=
    (((continuous_col a i).add ((continuous_const (y := z)).mul (continuous_col a j))).norm.pow 4).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hd (k : Fin q) : Integrable (fun U ↦ (4:ℝ) * ‖Necessity.col U a k‖ ^ 4) (basisLaw q) :=
    (((continuous_col a k).norm.pow 4).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _
  have hp : Integrable (fun U ↦ 16 * (‖Necessity.col U a i‖ ^ 2 * ‖Necessity.col U a j‖ ^ 2)) (basisLaw q) :=
    ((((continuous_col a i).norm.pow 2).mul ((continuous_col a j).norm.pow 2)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _
  have he : (∫ U, (F 1 U + F (-1) U + F Complex.I U + F (-Complex.I) U) ∂basisLaw q) =
      ∫ U, (4 * ‖Necessity.col U a i‖ ^ 4 + 4 * ‖Necessity.col U a j‖ ^ 4 + 16 * (‖Necessity.col U a i‖ ^ 2 * ‖Necessity.col U a j‖ ^ 2)) ∂basisLaw q :=
    integral_congr_ae (ae_of_all _ fun U ↦ scalar_fourth _ _)
  have hf2 : Integrable (fun U ↦ F 1 U + F (-1) U) (basisLaw q) :=
    (hf 1).add (hf (-1))
  have hf3 : Integrable (fun U ↦ F 1 U + F (-1) U + F Complex.I U) (basisLaw q) :=
    hf2.add (hf _)
  have hd2 : Integrable (fun U ↦ 4 * ‖Necessity.col U a i‖ ^ 4 + 4 * ‖Necessity.col U a j‖ ^ 4)
      (basisLaw q) := (hd i).add (hd j)
  rw [integral_add hf3 (hf _),integral_add hf2 (hf _),integral_add (hf _) (hf _),
      integral_add hd2 hp, integral_add (hd i) (hd j)] at he
  unfold F at he
  simp_rw [pair_fourth a i j hij 1 (by simp), pair_fourth a i j hij (-1) (by simp),
    pair_fourth a i j hij Complex.I (by simp), pair_fourth a i j hij (-Complex.I) (by simp),
    integral_const_mul, diagonal_fourth] at he
  unfold paired
  linarith


lemma fourth_eq (a : Fin q) : fourth a = 2 / ((q : ℝ) * (q+1)) := by
  let f (i j : Fin q) (U : Bases q) := ‖Necessity.col U a i‖ ^ 2 * ‖Necessity.col U a j‖ ^ 2
  have hi (i j : Fin q) : Integrable (f i j) (basisLaw q) :=
    (((continuous_col a i).norm.pow 2).mul ((continuous_col a j).norm.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h1 : (∑ i, ∑ j, paired a i j) = 1 := by
    unfold paired
    have hsum (i) : Integrable (fun U ↦ ∑ j, f i j U) (basisLaw q) :=
      integrable_finsetSum Finset.univ (fun j _ ↦ hi i j)
    change ∑ i, ∑ j, (∫ U, f i j U ∂basisLaw q) = 1
    simp_rw [← integral_finsetSum _ (fun j _ ↦ hi _ j)]
    rw [← integral_finsetSum _ (fun i _ ↦ hsum i)]
    have he (U : Bases q) : ∑ i, ∑ j, f i j U = 1 := by
      simp only [f, ← Finset.mul_sum, ← Finset.sum_mul]
      change mass (Necessity.col U a) * mass (Necessity.col U a) = 1
      rw [mass_col, one_mul]
    simp [he]
  simp_rw [paired_eq, ← Finset.sum_div, ← Finset.sum_mul] at h1
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_one] at h1
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  rw [eq_div_iff (by positivity)]
  linarith

end C1.TwoCopies
