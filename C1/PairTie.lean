import C1.PairProjection

/-! Reduction of (tie) in §4 to four observables on the equal-radius
section. In the linear coefficient comparison, the transverse leakage
is bounded directly by ‖Bᵢvⱼ‖. This avoids the mixed phase coefficient. -/
noncomputable section
open Matrix Finset
namespace C1.Frame
variable {d n : ℕ} (F : Frame d n) (B : Fin n → Mat d)

def pairA (i j : Fin n) := B i - B j
def tieSlope (i j : Fin n) := quad (pairA B i j) (F.v i) + quad (pairA B i j) (F.v j)
def tieBlock (i j : Fin n) := F.pairQ i j * pairA B i j * F.pairQ i j
def tieAffine (i j : Fin n) := tr (F.tieBlock B i j) + Real.log d * F.tieSlope B i j
def tieLength (i j : Fin n) :=
  Real.sqrt (mass (F.pairQ i j *ᵥ (pairA B i j *ᵥ F.v i)))
def tieGap (i j : Fin n) := 1 - F.pairQ i j - proj (F.v i) - proj (F.v j)
def leakage (i j : Fin n) := 2 * F.correlation i j * hs (B i) + Real.sqrt (mass (B i *ᵥ F.v j))

lemma hs_le_size (i : Fin n) : hs (B i) ≤ F.size B i :=
  (le_add_of_nonneg_left (abs_nonneg _)).trans
    (le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

lemma quad_le_col (A : Mat d) (i : Fin n) :
    |quad A (F.v i)| ≤ Real.sqrt (mass (A *ᵥ F.v i)) := by
  have he : tr (A * proj (F.v i) * proj (F.v i)) = quad A (F.v i) := by
    rw [Matrix.mul_assoc, proj_idem _ (F.norm_one i), tr_mul_proj]
  rw [← he]
  refine (tr_mul_hs _ _).trans_eq ?_
  rw [hs_proj _ (F.norm_one i), mul_one, hs_mul_proj _ (F.norm_one i)]

lemma tieSlope_cost (i j : Fin n) :
    |F.diagonalScore B i - F.diagonalScore B j - F.tieSlope B i j| ≤ F.pairE B i j := by
  have he : F.diagonalScore B i - F.diagonalScore B j - F.tieSlope B i j =
      quad (B j) (F.v i) - quad (B i) (F.v j) := by
    simp only [diagonalScore, tieSlope, pairA, quad_sub]
    ring
  rw [he, pairE, add_comm]
  exact (abs_sub _ _).trans (add_le_add (F.quad_le_col _ _) (F.quad_le_col _ _))

lemma tieGap_trace {i j : Fin n} (h : F.correlation i j < 1) :
    tr (F.tieGap i j * pairA B i j) =
      tr (pairA B i j) - tr (F.tieBlock B i j) - F.tieSlope B i j := by
  have he : tr (F.tieBlock B i j) = tr (F.pairQ i j * pairA B i j) := by
    rw [tieBlock, tr_comm, ← Matrix.mul_assoc, F.pairQ_idem h]
  rw [he, tieGap, Matrix.sub_mul, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, tr_sub',
    tr_sub', tr_sub', tr_comm (proj (F.v i)), tr_comm (proj (F.v j)), tr_mul_proj,
    tr_mul_proj, tieSlope]
  ring

lemma tieGap_trace_bound {i j : Fin n} (h : F.correlation i j < 1) :
    |tr (F.tieGap i j * pairA B i j)| ≤ 2 * F.correlation i j * F.pairU B i j := by
  refine (tr_mul_hs _ _).trans ?_
  have hA : hs (pairA B i j) ≤ F.pairU B i j :=
    (hs_sub _ _).trans (add_le_add (F.hs_le_size B i) (F.hs_le_size B j))
  exact mul_le_mul (F.pairQ_error h) hA (hs_nn _) (mul_nonneg (by norm_num) (norm_nonneg _))

lemma tieAffine_cost {i j : Fin n} (h : F.correlation i j < 1) (hL : 1 ≤ Real.log d) :
    |F.beta B i - F.beta B j - F.tieAffine B i j| ≤
      2 * F.correlation i j * F.pairU B i j + (Real.log d - 1) * F.pairE B i j := by
  have he : F.beta B i - F.beta B j - F.tieAffine B i j =
      tr (F.tieGap i j * pairA B i j) + (Real.log d - 1) *
        (F.diagonalScore B i - F.diagonalScore B j - F.tieSlope B i j) := by
    rw [F.tieGap_trace B h, tieAffine, pairA, tr_sub', beta, beta, diagonalScore, diagonalScore]
    ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add (F.tieGap_trace_bound B h) ?_)
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hL)]
  exact mul_le_mul_of_nonneg_left (F.tieSlope_cost B i j) (sub_nonneg.mpr hL)

lemma leakage_cost (hB : F.Centered B) {i j : Fin n} (h : F.correlation i j < 1) :
    hs (((1 - proj (F.v i)) - F.pairQ i j) * B i) ≤ F.leakage B i j := by
  have he : 1 - proj (F.v i) - F.pairQ i j = F.tieGap i j + proj (F.v j) := by
    rw [tieGap]; abel
  rw [he, Matrix.add_mul]
  refine (hs_add _ _).trans (add_le_add ?_ ?_)
  · exact (hs_mul _ _).trans (mul_le_mul_of_nonneg_right (F.pairQ_error h) (hs_nn _))
  · rw [← hs_star, conjTranspose_mul, (hB.1 i).eq, (proj_hermitian _).eq, hs_mul_proj _ (F.norm_one j)]

private lemma rearrange (P Q A : Mat d) :
    P * A * P - Q * A * Q = (P - Q) * A * P + Q * (A * (P-Q)) := by
  rw [Matrix.sub_mul, Matrix.sub_mul, ← Matrix.mul_assoc Q, Matrix.mul_sub]
  abel

private lemma rearrange_off (P Q R A D : Mat d) :
    R * A * P = Q * (A - D) * P + Q * (D * P) + (R - Q) * A * P := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.sub_mul,
    ← Matrix.mul_assoc Q D P]
  abel

lemma transverse_tie_cost (hB : F.Centered B) {i j : Fin n} (h : F.correlation i j < 1) :
    hs (F.transverse B i - F.pairQ i j * B i * F.pairQ i j) ≤ 2 * F.leakage B i j := by
  let P := 1 - proj (F.v i)
  let Q := F.pairQ i j
  have hp : Pᴴ = P := by simp only [P, conjTranspose_sub, conjTranspose_one, (proj_hermitian _).eq]
  have hq : Qᴴ = Q := F.pairQ_star _ _
  have hi : P * P = P := comp_idem _ (proj_idem _ (F.norm_one i))
  have he : F.transverse B i - Q * B i * Q =
      (P-Q) * B i * P + Q * (B i * (P-Q)) := by
    exact rearrange P Q (B i)
  rw [he, two_mul]
  refine (hs_add _ _).trans (add_le_add
    ((hs_project_right P hp hi _).trans (F.leakage_cost B hB h)) ?_)
  refine (hs_project_left Q hq (F.pairQ_idem h) _).trans ?_
  rw [← hs_star, conjTranspose_mul, (hB.1 i).eq, conjTranspose_sub, hp, hq]
  exact F.leakage_cost B hB h

lemma off_tie_cost (hB : F.Centered B) {i j : Fin n} (h : F.correlation i j < 1) :
    F.offLength B i ≤ F.tieLength B i j + Real.sqrt (mass (B j *ᵥ F.v i)) +
      F.leakage B i j := by
  let P := proj (F.v i)
  let Q := F.pairQ i j
  have hp : Pᴴ = P := proj_hermitian _
  have hi : P * P = P := proj_idem _ (F.norm_one i)
  have he : F.offLength B i = hs ((1 - P) * B i * P) := by
    rw [hs_mul_proj _ (F.norm_one i), ← mulVec_mulVec]
    rfl
  have hm : (1 - P) * B i * P = Q * pairA B i j * P + Q * (B j * P) +
      ((1 - P) - Q) * B i * P := by
    exact rearrange_off P Q (1-P) (B i) (B j)
  rw [he,hm]
  refine (hs_add _ _).trans (add_le_add ((hs_add _ _).trans (add_le_add ?_ ?_))
    ((hs_project_right P hp hi _).trans (F.leakage_cost B hB h)))
  · rw [hs_mul_proj _ (F.norm_one i), ← mulVec_mulVec]
    exact le_rfl
  · exact (hs_project_left Q (F.pairQ_star _ _) (F.pairQ_idem h) _).trans_eq
      (hs_mul_proj _ (F.norm_one i) _)
end C1.Frame
