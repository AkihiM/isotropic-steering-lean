import C1.PairGeometry

/-! The lower separation bound of §4. The rowwise argument avoids a Jensen
estimate for the truncation function. Center first, then retain only the
row's own share of the strip width. -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.Frobenius
namespace C1.Frame
variable {d n : ℕ} (F : Frame d n) (B : Fin n → Mat d)

theorem beta_centered (hB : F.Centered B) : ∑ i, F.p i * F.beta B i = 0 := by
  have htr := congrArg tr hB.2.1
  rw [tr_sum, tr_zero] at htr
  simp only [tr_smul] at htr
  simp_rw [beta, mul_add, mul_left_comm (F.p _) (Real.log d - 1), sum_add_distrib,
    ← Finset.mul_sum, hB.2.2, htr, mul_zero, zero_add]

variable [NeZero d]

private theorem centered_diff (a : Fin n → ℝ) (h : ∑ i, F.p i * a i = 0) (i : Fin n) :
    |a i| ≤ ∑ j, F.p j * |a i - a j| := by
  have he : ∑ j, F.p j * (a i - a j) = a i := by
    rw [show (∑ j, F.p j * (a i - a j)) =
      ∑ j, (F.p j * a i - F.p j * a j) from sum_congr rfl fun j _ => mul_sub _ _ _,
      sum_sub_distrib, ← Finset.sum_mul, F.sum_p, h, one_mul, sub_zero]
  have hle := Finset.abs_sum_le_sum_abs (fun j => F.p j * (a i - a j)) univ
  simp_rw [he, abs_mul, abs_of_pos (F.p_pos _)] at hle
  exact hle

private theorem hs_centered_diff (hB : F.Centered B) (i : Fin n) :
    hs (B i) ≤ ∑ j, F.p j * hs (B i - B j) := by
  have he : ∑ j, (F.p j : ℂ) • (B i - B j) = B i := by
    simp only [smul_sub, sum_sub_distrib, ← Finset.sum_smul, ← Complex.ofReal_sum, F.sum_p,
      Complex.ofReal_one, one_smul, hB.2.1, sub_zero]
  have hle := norm_sum_le univ (fun j => (F.p j : ℂ) • (B i - B j))
  simp_rw [he, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (F.p_pos _)] at hle
  simp only [hs_norm]
  exact hle

omit [NeZero d] in
private theorem hs_split (A C E : Mat d) : hs (A - E) ≤ hs (A - C) + hs (C - E) := by
  simp only [hs_norm]
  simpa using norm_add_le (A - C) (C - E)

omit [NeZero d] in
private theorem off_le (hL : 1 ≤ Real.log d) (i : Fin n) :
    F.offLength B i ≤ Real.sqrt (Real.log d) * F.offLength B i :=
  le_mul_of_one_le_left (F.offLength_nn B _) (by simpa using Real.sqrt_le_sqrt hL)

omit [NeZero d] in
theorem transverse_upper (hB : F.Centered B) (hL : 1 ≤ Real.log d) (i : Fin n) :
    hs (F.transverse B i) ≤ 2 * F.size B i := by
  have h : hs (F.transverse B i) ≤ hs (B i) + hs (B i - F.transverse B i) := by
    simp only [hs_norm]
    rw [← norm_neg (B i - _), neg_sub, add_comm]
    simpa using norm_add_le (F.transverse B i - B i) (B i)
  have hb : |F.diagonalScore B i| ≤ hs (B i) := quad_le_hs _ _ (F.norm_one _)
  change _ ≤ 2 * (|F.beta B i| + hs (B i) + Real.sqrt (Real.log d) * F.offLength B i)
  linarith only [h, hb, F.truncation_cost B hB i, F.off_le B hL i, abs_nonneg (F.beta B i)]

omit [NeZero d] in
theorem pairM_upper (hB : F.Centered B) (hL : 1 ≤ Real.log d) (i j : Fin n) :
    F.pairM B i j ≤ 3 * F.pairU B i j := by
  have hi : |F.diagonalScore B i| ≤ hs (B i) := quad_le_hs _ _ (F.norm_one _)
  have hj : |F.diagonalScore B j| ≤ hs (B j) := quad_le_hs _ _ (F.norm_one _)
  have ht : hs (F.transverse B i - F.transverse B j) ≤
      hs (F.transverse B i) + hs (F.transverse B j) := by
    simp only [hs_norm]; exact norm_sub_le _ _
  have hsum : F.pairU B i j = |F.beta B i| + |F.beta B j| + hs (B i) + hs (B j) +
      Real.sqrt (Real.log d) * (F.offLength B i + F.offLength B j) := by
    unfold pairU size offLength
    ring
  have ht' : hs (F.transverse B i - F.transverse B j) ≤ 2 * F.pairU B i j := by
    unfold pairU
    linarith only [ht, F.transverse_upper B hB hL i, F.transverse_upper B hB hL j]
  unfold pairM
  linarith only [hsum, ht', hi, hj, abs_sub (F.beta B i) (F.beta B j),
    abs_sub (F.diagonalScore B i) (F.diagonalScore B j)]

omit [NeZero d] in
private theorem pointwise_lower (hB : F.Centered B) (hL : 1 ≤ Real.log d) (i j : Fin n) :
    |F.beta B i - F.beta B j| + hs (B i - B j) +
      Real.sqrt (Real.log d) * F.offLength B i +
      2 * |F.diagonalScore B i - F.diagonalScore B j| ≤
    3 * F.pairM B i j + 2 * |F.diagonalScore B i| := by
  have h1 := hs_split (B i) (F.transverse B i) (B j)
  have h2 := hs_split (F.transverse B i) (F.transverse B j) (B j)
  have h3 : hs (F.transverse B j - B j) = hs (B j - F.transverse B j) := by
    simp only [hs_norm]; exact norm_sub_rev _ _
  have h4 : |F.diagonalScore B j| ≤
      |F.diagonalScore B i| + |F.diagonalScore B i - F.diagonalScore B j| := by
    simpa using abs_sub (F.diagonalScore B i) (F.diagonalScore B i - F.diagonalScore B j)
  unfold pairM
  linarith only [h1,h2,h3,h4,F.truncation_cost B hB i, F.truncation_cost B hB j,
    F.off_le B hL i, F.off_le B hL j, F.offLength_nn B j,
    abs_nonneg (F.beta B i - F.beta B j), hs_nn (F.transverse B i - F.transverse B j)]

theorem pair_row (hB : F.Centered B) (hL : 1 ≤ Real.log d) (i : Fin n) :
    F.size B i ≤ 3 * ∑ j, F.p j * F.pairM B i j := by
  have h := Finset.sum_le_sum (s := univ) fun j _ =>
    mul_le_mul_of_nonneg_left (F.pointwise_lower B hB hL i j) (F.p_pos j).le
  simp only [mul_add, Finset.sum_add_distrib, mul_left_comm (F.p _) 2,
    mul_left_comm (F.p _) 3, ← Finset.mul_sum, ← Finset.sum_mul, F.sum_p, one_mul] at h
  change |F.beta B i| + hs (B i) + Real.sqrt (Real.log d) * F.offLength B i ≤ _
  linarith only [h, F.centered_diff (F.beta B) (F.beta_centered B hB) i,
    F.centered_diff (F.diagonalScore B) hB.2.2 i, F.hs_centered_diff B hB i]

def pairAvg (f : Fin n → Fin n → ℝ) : ℝ := ∑ i, F.p i * ∑ j, F.p j * f i j

theorem pair_lower (hB : F.Centered B) (hL : 1 ≤ Real.log d) :
    F.R B ≤ 3 * F.pairAvg (fun i j => F.stripWidth B i j * F.pairM B i j) := by
  unfold pairAvg R
  rw [Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm 3 (F.p i)]
  refine mul_le_mul_of_nonneg_left ?_ (F.p_pos i).le
  calc
    _ ≤ 3 * (∑ j, F.p j * F.pairM B i j) * min (F.size B i) 1 :=
      mul_le_mul_of_nonneg_right (F.pair_row B hB hL i)
        (le_min (F.size_nonneg B i) zero_le_one)
    _ ≤ _ := by
      rw [mul_assoc, Finset.sum_mul]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (by norm_num)
      rw [mul_assoc, mul_comm (F.pairM B i j)]
      apply mul_le_mul_of_nonneg_left _ (F.p_pos j).le
      apply mul_le_mul_of_nonneg_right _ (F.pairM_nn B _ _)
      rw [min_comm]
      exact min_le_min le_rfl (le_add_of_nonneg_right (F.size_nonneg B j))
end C1.Frame
