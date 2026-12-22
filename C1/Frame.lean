import C1.Statements

/-! Tightness identities and the two nonnegative defects in §3. -/
noncomputable section
open Matrix
open scoped ComplexOrder ComplexConjugate
namespace C1
variable {d n : ℕ}

lemma mass_nonneg (u : Vec d) : 0 ≤ mass u := by
  unfold mass
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma dot_mass (u : Vec d) : star u ⬝ᵥ u = (mass u : ℂ) := by
  simp only [mass, dotProduct, Complex.ofReal_sum, Pi.star_apply, Complex.star_def]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma reverse_inner (u v : Vec d) : star u ⬝ᵥ v = conj (star v ⬝ᵥ u) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, map_sum, map_mul, starRingEnd_self_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma proj_mul (u v : Vec d) : proj u *ᵥ v = (star u ⬝ᵥ v) • u := by
  rw [proj, vecMulVec_mulVec]
  funext i
  exact mul_comm _ _

@[simp] lemma quad_proj (u v : Vec d) : quad (proj u) v = ‖star u ⬝ᵥ v‖ ^ 2 := by
  rw [quad, proj_mul, dotProduct_smul, smul_eq_mul, reverse_inner v u, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]

@[simp] lemma tr_proj (u : Vec d) : tr (proj u) = mass u := by
  rw [tr, proj, trace_vecMulVec, dotProduct_comm, dot_mass, Complex.ofReal_re]

lemma proj_hermitian (u : Vec d) : (proj u).IsHermitian := by
  ext i j
  simp [proj, conjTranspose_apply, vecMulVec_apply, mul_comm]

lemma proj_psd (u : Vec d) : (proj u).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨proj_hermitian u, fun v => ?_⟩
  rw [proj_mul, dotProduct_smul, smul_eq_mul, reverse_inner v u, Complex.mul_conj]
  exact_mod_cast Complex.normSq_nonneg _

@[simp] lemma quad_one (u : Vec d) : quad 1 u = mass u := by
  rw [quad, one_mulVec, dot_mass, Complex.ofReal_re]

@[simp] lemma quad_zero (u : Vec d) : quad 0 u = 0 := by simp [quad]

lemma quad_sum {ι : Type} [Fintype ι] (A : ι → Mat d) (u : Vec d) :
    quad (∑ i, A i) u = ∑ i, quad (A i) u := by
  simp only [quad, sum_mulVec, dotProduct_sum, Complex.re_sum]

lemma quad_smul (a : ℝ) (A : Mat d) (u : Vec d) :
    quad ((a : ℂ) • A) u = a * quad A u := by
  simp [quad, Matrix.smul_mulVec, dotProduct_smul]

lemma quad_add (A B : Mat d) (u : Vec d) : quad (A + B) u = quad A u + quad B u := by
  simp [quad, add_mulVec]
lemma quad_sub (A B : Mat d) (u : Vec d) : quad (A - B) u = quad A u - quad B u := by
  simp [quad, sub_mulVec]

@[simp] lemma tr_one : tr (1 : Mat d) = d := by simp [tr]
@[simp] lemma tr_zero : tr (0 : Mat d) = 0 := by simp [tr]
lemma tr_smul (a : ℝ) (A : Mat d) : tr ((a : ℂ) • A) = a * tr A := by
  simp [tr]
lemma tr_sum {ι : Type} [Fintype ι] (A : ι → Mat d) :
    tr (∑ i, A i) = ∑ i, tr (A i) := by simp [tr, trace_sum, Complex.re_sum]

lemma tr_mul_proj (A : Mat d) (u : Vec d) : tr (A * proj u) = quad A u := by
  rw [tr, proj, mul_vecMulVec, trace_vecMulVec, dotProduct_comm, quad]

lemma mass_residual (u v : Vec d) (hu : mass u = 1) :
    mass (v - (star u ⬝ᵥ v) • u) = mass v - ‖star u ⬝ᵥ v‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← dot_mass, Complex.ofReal_sub, ← dot_mass, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
    star_sub, star_smul, dotProduct_sub, sub_dotProduct, sub_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_dotProduct, dotProduct_smul, dot_mass u, hu, reverse_inner v u]
  simp only [Complex.star_def, smul_eq_mul, Complex.ofReal_one]
  ring

lemma mass_eq_zero {u : Vec d} : mass u = 0 ↔ u = 0 := by
  rw [← Complex.ofReal_inj, Complex.ofReal_zero, ← dot_mass, dotProduct_star_self_eq_zero]

namespace Frame
variable (F : Frame d n)
@[simp] lemma norm_one (i : Fin n) : mass (F.v i) = 1 := F.unit i

lemma p_pos [NeZero d] (i : Fin n) : 0 < F.p i :=
  div_pos (F.pos i) (Nat.cast_pos.mpr (NeZero.pos d))

lemma sum_w : ∑ i, F.w i = (d : ℝ) := by
  have h := congrArg tr F.tight
  rw [tr_sum, tr_one] at h
  simpa only [tr_smul, tr_proj, norm_one, mul_one] using h

lemma sum_p [NeZero d] : ∑ i, F.p i = 1 := by
  simp only [p, ← Finset.sum_div, sum_w, div_self (Nat.cast_ne_zero.mpr (NeZero.ne d) : (d : ℝ) ≠ 0)]

lemma sum_quad (A : Mat d) : ∑ i, F.w i * quad A (F.v i) = tr A := by
  calc
    _ = tr (A * ∑ i, (F.w i : ℂ) • proj (F.v i)) := by
        rw [Finset.mul_sum, tr_sum]
        simp_rw [Matrix.mul_smul, tr_smul, tr_mul_proj]
    _ = _ := by rw [F.tight, mul_one]

lemma sum_p_quad (A : Mat d) : ∑ i, F.p i * quad A (F.v i) = tr A / d := by
  simp_rw [p, div_mul_eq_mul_div, ← Finset.sum_div, F.sum_quad]

lemma sum_p_proj : (∑ i, (F.p i : ℂ) • proj (F.v i)) = ((1 / d : ℝ) : ℂ) • (1 : Mat d) := by
  calc
    _ = ((1 / d : ℝ) : ℂ) • ∑ i, (F.w i : ℂ) • proj (F.v i) := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_smul, ← Complex.ofReal_mul, p, one_div, inv_mul_eq_div]
    _ = _ := by rw [F.tight]

lemma ov_symm (i j : Fin n) : F.ov i j = F.ov j i := by
  rw [ov, ov, reverse_inner (F.v i), Complex.norm_conj]

lemma ov_nonneg (i j : Fin n) : 0 ≤ F.ov i j := sq_nonneg _

lemma ov_le_one (i j : Fin n) : F.ov i j ≤ 1 := by
  have h := mass_nonneg (F.v j - (star (F.v i) ⬝ᵥ F.v j) • F.v i)
  rw [mass_residual _ _ (F.norm_one i), F.norm_one] at h
  exact sub_nonneg.mp h

@[simp] lemma ov_diag (i : Fin n) : F.ov i i = 1 := by
  simp [ov, dot_mass]

lemma ov_total (i : Fin n) : ∑ j, F.w j * F.ov i j = 1 := by
  simpa only [ov, quad_proj, tr_proj, norm_one] using F.sum_quad (proj (F.v i))

lemma term_nonneg (i j : Fin n) :
    0 ≤ F.w j * F.ov i j * min 1 (Real.log d * (1 - F.ov i j)) := by
  have hl : 0 ≤ Real.log d := by
    by_cases hd : d = 0
    · simp [hd]
    exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd)
  exact mul_nonneg (mul_nonneg (F.pos j).le (F.ov_nonneg i j))
    (le_min zero_le_one (mul_nonneg hl (sub_nonneg.mpr (F.ov_le_one i j))))

lemma defect_nonneg (i : Fin n) : 0 ≤ F.defect i :=
  Finset.sum_nonneg fun j _ => F.term_nonneg i j

lemma defect_le_one (i : Fin n) : F.defect i ≤ 1 := by
  calc
    _ ≤ ∑ j, F.w j * F.ov i j :=
      Finset.sum_le_sum fun j _ =>
        mul_le_of_le_one_right (mul_nonneg (F.pos j).le (F.ov_nonneg i j)) (min_le_left _ _)
    _ = 1 := F.ov_total i

lemma D_nonneg [NeZero d] : 0 ≤ F.D :=
  Finset.sum_nonneg fun i _ => mul_nonneg (F.p_pos i).le (F.defect_nonneg i)

lemma D_le_one [NeZero d] : F.D ≤ 1 := by
  calc
    _ ≤ ∑ i, F.p i := Finset.sum_le_sum fun i _ =>
      mul_le_of_le_one_right (F.p_pos i).le (F.defect_le_one i)
    _ = 1 := F.sum_p

theorem D_zero (hd : 2 ≤ d) : F.D = 0 ↔ F.Split := by
  have : NeZero d := ⟨by omega⟩
  have hlog : 0 < Real.log d := Real.log_pos (by exact_mod_cast show 1 < d by omega)
  constructor
  · intro h i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => mul_nonneg (F.p_pos k).le (F.defect_nonneg k))).mp h i (Finset.mem_univ i)
    have hz := (mul_eq_zero.mp hi).resolve_left (F.p_pos i).ne'
    have hj := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => F.term_nonneg i k)).mp hz j (Finset.mem_univ j)
    by_cases h0 : F.ov i j = 0
    · exact Or.inl h0
    right
    by_contra hn
    have h1 := lt_of_le_of_ne (F.ov_le_one i j) hn
    exact (mul_pos (mul_pos (F.pos j) (lt_of_le_of_ne (F.ov_nonneg i j) (Ne.symm h0)))
      (lt_min zero_lt_one (mul_pos hlog (sub_pos.mpr h1)))).ne' hj
  · intro h
    apply Finset.sum_eq_zero
    intro i _
    suffices F.defect i = 0 by rw [this, mul_zero]
    apply Finset.sum_eq_zero
    intro j _
    rcases h i j with hj | hj <;> simp [hj]

variable (B : Fin n → Mat d)
lemma size_nonneg (i : Fin n) : 0 ≤ F.size B i := by
  unfold size hs
  positivity

lemma R_nonneg [NeZero d] : 0 ≤ F.R B :=
  Finset.sum_nonneg fun i _ => mul_nonneg (F.p_pos i).le
    (mul_nonneg (F.size_nonneg B i) (le_min (F.size_nonneg B i) zero_le_one))

theorem R_zero [NeZero d] : F.R B = 0 ↔ ∀ i, B i = 0 := by
  constructor
  · intro h i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_nonneg (F.p_pos k).le
      (mul_nonneg (F.size_nonneg B k) (le_min (F.size_nonneg B k) zero_le_one)))).mp
        h i (Finset.mem_univ i)
    have hsize : F.size B i ≤ 0 := by
      by_contra! hh
      exact (mul_pos (F.p_pos i) (mul_pos hh (lt_min hh one_pos))).ne' hi
    have hhs : hs (B i) ≤ 0 := le_trans
      (le_trans (le_add_of_nonneg_left (abs_nonneg _)) (le_add_of_nonneg_right
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))) hsize
    have hh := le_antisymm hhs (Real.sqrt_nonneg _)
    have hz := (Real.sqrt_eq_zero (Finset.sum_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => sq_nonneg ‖B i a b‖)).mp hh
    ext a b
    have ha := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
      Finset.sum_nonneg fun b _ => sq_nonneg ‖B i a b‖)).mp hz a (Finset.mem_univ a)
    have hb := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg ‖B i a b‖)).mp
      ha b (Finset.mem_univ b)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hb)
  · intro h
    simp [R, size, hs, beta, off, mass, h]

end Frame
end C1
