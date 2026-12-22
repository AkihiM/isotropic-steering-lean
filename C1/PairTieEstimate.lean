import C1.PairTie

/-! Estimates in terms of the slope, affine mean, centered quadratic and
linear coefficients on the tie section, followed by the conditional (tie)
bound given estimates for those observables. -/
noncomputable section
open Matrix Finset
namespace C1.Frame
variable {d n : ℕ} (F : Frame d n) (B : Fin n → Mat d)

theorem pairE_nn (i j : Fin n) : 0 ≤ F.pairE B i j :=
  add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem pairU_nn (i j : Fin n) : 0 ≤ F.pairU B i j :=
  add_nonneg (F.size_nonneg _ _) (F.size_nonneg _ _)

lemma leakage_sum (i j : Fin n) :
    F.leakage B i j + F.leakage B j i ≤
      F.pairE B i j + 2 * F.correlation i j * F.pairU B i j := by
  have h := add_le_add (F.hs_le_size B i) (F.hs_le_size B j)
  rw [leakage, leakage, F.correlation_symm j i, pairE, pairU]
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * F.correlation i j by
    unfold correlation; positivity)]

lemma transverse_sum (hB : F.Centered B) {i j : Fin n} (h : F.correlation i j < 1) :
    hs (F.transverse B i - F.transverse B j) ≤ hs (F.tieBlock B i j) +
    2 * (F.pairE B i j + 2 * F.correlation i j * F.pairU B i j) := by
  have hi := F.transverse_tie_cost B hB h
  have hj := F.transverse_tie_cost B hB (show F.correlation j i < 1 by
    rw [F.correlation_symm j i]; exact h)
  rw [F.pairQ_symm j i] at hj
  let Q := F.pairQ i j
  let g := fun k => F.transverse B k - Q * B k * Q
  have he : F.transverse B i - F.transverse B j = F.tieBlock B i j + (g i - g j) := by
    unfold g
    rw [tieBlock, pairA, Matrix.mul_sub, Matrix.sub_mul]
    unfold Q
    abel
  rw [he]
  refine (hs_add _ _).trans (add_le_add le_rfl ((hs_sub _ _).trans ?_))
  have hi' : hs (g i) ≤ 2 * F.leakage B i j := hi
  have hj' : hs (g j) ≤ 2 * F.leakage B j i := hj
  linarith only [hi', hj', F.leakage_sum B i j]

lemma off_sum (hB : F.Centered B) {i j : Fin n} (h : F.correlation i j < 1) :
    F.offLength B i + F.offLength B j ≤ F.tieLength B i j + F.tieLength B j i +
    2 * (F.pairE B i j + F.correlation i j * F.pairU B i j) := by
  have h' : F.correlation j i < 1 := (F.correlation_symm j i).trans_lt h
  have hx := F.leakage_sum B i j
  unfold pairE at hx ⊢
  linarith only [F.off_tie_cost B hB h, F.off_tie_cost B hB h', hx]

private lemma absolute_sum {x y b : ℝ} (h : |x - y| ≤ b) : |x| ≤ |y| + b := by
  have hh := abs_add_le y (x - y)
  rw [add_sub_cancel] at hh
  exact hh.trans (add_le_add le_rfl h)

private lemma cost_le {L c u e : ℝ} (hL : 1 ≤ L) (hc : 0 ≤ c) (hu : 0 ≤ u) (he : 0 ≤ e) :
    2*c*u + (L-1)*e + e + 2*(e + 2*c*u) + Real.sqrt L * (2*(e+c*u)) ≤
      8 * L * (e+c*u) := by
  have h1 : 0 ≤ L := zero_le_one.trans hL
  have h2 : Real.sqrt L ≤ L := by nlinarith only [hL, Real.sq_sqrt h1]
  have h3 := mul_nonneg hc hu
  linarith only [mul_le_mul_of_nonneg_right h2 (add_nonneg he h3),
    mul_le_mul_of_nonneg_right hL he, mul_le_mul_of_nonneg_right hL h3, he]

/-- Algebraic part of (tie). No estimates for Gaussian integrals are assumed. -/
theorem tie_decomposition (hB : F.Centered B) {i j : Fin n} (h : F.correlation i j < 1)
    (hL : 1 ≤ Real.log d) :
    F.pairM B i j ≤ |F.tieAffine B i j| + |F.tieSlope B i j| + hs (F.tieBlock B i j) +
      Real.sqrt (Real.log d) * (F.tieLength B i j + F.tieLength B j i) +
      8 * Real.log d * (F.pairE B i j + F.correlation i j * F.pairU B i j) := by
  have h1 := absolute_sum (F.tieAffine_cost B h hL)
  have h2 := absolute_sum (F.tieSlope_cost B i j)
  have h3 := F.transverse_sum B hB h
  have h4 := mul_le_mul_of_nonneg_left (F.off_sum B hB h) (Real.sqrt_nonneg (Real.log d))
  have h5 := cost_le hL (show 0 ≤ F.correlation i j from norm_nonneg _) (F.pairU_nn B i j)
    (F.pairE_nn B i j)
  unfold pairM
  linarith only [h1,h2,h3,h4,h5]

/-- The last step of (tie), conditional on the four moment estimates.
The input U is an upper bound on the mean absolute tie score. -/
theorem tie_from_coefficients (hB : F.Centered B) {i j : Fin n}
    {τ W U C : ℝ} (h : F.correlation i j ≤ τ) (ht : τ < 1)
    (hL : 1 ≤ Real.log d) (hW : 0 ≤ W) (hU : 0 ≤ U) (hC : 1 ≤ C)
    (hA : |F.tieAffine B i j| ≤ C * (1+W) * U)
    (hslope : |F.tieSlope B i j| ≤ C * U)
    (hQ : hs (F.tieBlock B i j) ≤ C * U)
    (hlin : Real.sqrt (Real.log d) * (F.tieLength B i j + F.tieLength B j i) ≤ C * U) :
    F.pairM B i j / (4 * C * (1 + W)) -
      8 * Real.log d * (F.pairE B i j + τ * F.pairU B i j) ≤ U := by
  have h1 := F.tie_decomposition B hB (h.trans_lt ht) hL
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (F.pairU_nn B i j))
    (show 0 ≤ 8 * Real.log d by linarith)
  have hp : 1 ≤ 4 * C * (1 + W) := by nlinarith
  have h3 : 0 ≤ 8 * Real.log d * (F.pairE B i j + τ * F.pairU B i j) :=
    mul_nonneg (by linarith) (add_nonneg (F.pairE_nn B i j)
      (mul_nonneg (le_trans (norm_nonneg _) h) (F.pairU_nn B i j)))
  rw [sub_le_iff_le_add, div_le_iff₀ (show 0 < 4 * C * (1+W) by linarith)]
  linarith only [h1,h2,hA,hslope,hQ,hlin,mul_le_mul_of_nonneg_left hp h3,
    mul_nonneg (mul_nonneg (zero_le_one.trans hC) hW) hU]
end C1.Frame
