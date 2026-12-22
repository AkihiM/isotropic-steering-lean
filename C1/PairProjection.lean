import C1.PairRestriction
import C1.VolumeConditioning

/-! Pointwise projection estimates on a two-coordinate section (§4).
The error of the sum of the two columns' projections as an approximation
to the span projection has squared Hilbert–Schmidt norm exactly 2 c². -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.Frobenius
namespace C1
variable {d n : ℕ}

lemma hs_add (A B : Mat d) : hs (A + B) ≤ hs A + hs B := by
  simp only [hs_norm]; exact norm_add_le _ _

lemma hs_sub (A B : Mat d) : hs (A - B) ≤ hs A + hs B := by
  simp only [hs_norm]; exact norm_sub_le _ _

lemma hs_neg (A : Mat d) : hs (-A) = hs A := by
  simp only [hs_norm, norm_neg]

lemma hs_star (A : Mat d) : hs Aᴴ = hs A := by
  simp only [hs_norm, frobenius_norm_conjTranspose]

lemma hs_mul (A B : Mat d) : hs (A * B) ≤ hs A * hs B := by
  simp only [hs_norm]; exact frobenius_norm_mul _ _

lemma tr_mul_hs (A B : Mat d) : |tr (A * B)| ≤ hs A * hs B := by
  simp only [hs_norm]
  exact (Complex.abs_re_le_norm _).trans (norm_trace_mul_le_frobenius_norm _ _)

lemma tr_comm (A B : Mat d) : tr (A * B) = tr (B * A) := by
  rw [tr, tr, trace_mul_comm]

lemma tr_sub' (A B : Mat d) : tr (A - B) = tr A - tr B := by simp [tr]
lemma tr_add' (A B : Mat d) : tr (A + B) = tr A + tr B := by simp [tr]

lemma proj_idem (v : Vec d) (hv : mass v = 1) : proj v * proj v = proj v := by
  rw [show proj v * proj v = vecMulVec (proj v *ᵥ v) (star v) from mul_vecMulVec _ _ _,
    proj_mul, dot_mass, hv, Complex.ofReal_one, one_smul]
  rfl

lemma comp_idem (P : Mat d) (hp : P * P = P) : (1 - P) * (1 - P) = 1 - P := by
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hp, sub_self, sub_zero]

lemma hs_project_left (P : Mat d) (hp : Pᴴ = P) (hi : P * P = P) (A : Mat d) :
    hs (P * A) ≤ hs A := by
  have h : hs ((1 - P) * A) ^ 2 = hs A ^ 2 - hs (P * A) ^ 2 := by
    simp only [hs_sq_trace, conjTranspose_mul, conjTranspose_sub, hp, Matrix.mul_assoc,
      ← Matrix.mul_assoc P P, hi, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, tr_sub',
      sub_self, sub_zero]
  nlinarith only [h, hs_nn A, sq_nonneg (hs ((1 - P) * A))]

lemma hs_project_right (P : Mat d) (hp : Pᴴ = P) (hi : P * P = P) (A : Mat d) :
    hs (A * P) ≤ hs A := by
  rw [← hs_star (A * P), conjTranspose_mul, hp, ← hs_star A]
  exact hs_project_left _ hp hi _

namespace Frame
variable (F : Frame d n)

def pairQ (i j : Fin n) := Volume.Q F.v {i,j}

theorem pairQ_symm (i j : Fin n) : F.pairQ i j = F.pairQ j i := by
  rw [pairQ, pairQ, Finset.pair_comm]

theorem pairQ_star (i j : Fin n) : (F.pairQ i j)ᴴ = F.pairQ i j :=
  Volume.Q_star F.v _

theorem pair_distinct {i j : Fin n} (h : F.correlation i j < 1) : i ≠ j := by
  intro he
  subst j
  simp [correlation, dot_mass] at h

theorem gram_pair_unit {i j : Fin n} (h : F.correlation i j < 1) :
    (Volume.gram F.v {i,j}).det ≠ 0 := by
  have hij := F.pair_distinct h
  have hu := Volume.pair F.v F.w F.unit F.tight i j hij
  have hx : 0 < 1 - ‖star (F.v i) ⬝ᵥ F.v j‖ ^ 2 := by
    unfold correlation at h
    nlinarith only [h, norm_nonneg (star (F.v i) ⬝ᵥ F.v j)]
  have hp := mul_pos (mul_pos (F.pos i) (F.pos j)) hx
  rw [← hu] at hp
  intro hz
  have he := Volume.inclusion F.v F.w F.tight {i,j}
  simp only [insert_subset_iff, singleton_subset_iff, hz, Complex.zero_re, mul_zero] at he
  exact hp.ne' he

theorem pairQ_idem {i j : Fin n} (h : F.correlation i j < 1) :
    F.pairQ i j * F.pairQ i j = F.pairQ i j :=
  Volume.Q_idem F.v _ (F.gram_pair_unit h)

theorem pairQ_kills {i j : Fin n} (h : F.correlation i j < 1) (k : Fin n)
    (hk : k ∈ ({i,j} : Finset (Fin n))) : F.pairQ i j * proj (F.v k) = 0 := by
  have hc := Volume.Q_kills F.v _ (F.gram_pair_unit h)
  have hv : F.pairQ i j *ᵥ F.v k = 0 := by
    funext a
    exact congrArg (fun M => M a ⟨k,hk⟩) hc
  rw [proj, mul_vecMulVec, hv, zero_vecMulVec]

theorem pairQ_rank {i j : Fin n} (h : F.correlation i j < 1) :
    tr (1 - F.pairQ i j) = 2 := by
  have hd := isUnit_iff_ne_zero.mpr (F.gram_pair_unit h)
  rw [pairQ, Volume.Q, sub_sub_cancel, tr, trace_mul_comm, ← Matrix.mul_assoc,
    ← Volume.gram_columns, Matrix.mul_nonsing_inv _ hd, trace_one, Fintype.card_coe]
  simp [F.pair_distinct h]

theorem pairQ_error_sq {i j : Fin n} (h : F.correlation i j < 1) :
    hs (1 - F.pairQ i j - proj (F.v i) - proj (F.v j)) ^ 2 = 2 * F.correlation i j ^ 2 := by
  let A := 1 - F.pairQ i j
  let P := proj (F.v i)
  let R := proj (F.v j)
  have hA : Aᴴ = A := by simp only [A, conjTranspose_sub, conjTranspose_one, F.pairQ_star]
  have hP : Pᴴ = P := proj_hermitian _
  have hR : Rᴴ = R := proj_hermitian _
  have hAA : A * A = A := comp_idem _ (F.pairQ_idem h)
  have hPP : P * P = P := proj_idem _ (F.norm_one _)
  have hRR : R * R = R := proj_idem _ (F.norm_one _)
  have hAP : A * P = P := by
    rw [show A = _ from rfl, Matrix.sub_mul, Matrix.one_mul, F.pairQ_kills h i (by simp), sub_zero]
  have hAR : A * R = R := by
    rw [show A = _ from rfl, Matrix.sub_mul, Matrix.one_mul, F.pairQ_kills h j (by simp), sub_zero]
  have hPR : tr (P * R) = F.correlation i j ^ 2 := by
    rw [show R = proj (F.v j) from rfl, tr_mul_proj, show P = proj (F.v i) from rfl, quad_proj]
    rfl
  change hs (A - P - R) ^ 2 = _
  simp only [hs_sq_trace, conjTranspose_sub, hA, hP, hR, Matrix.sub_mul, Matrix.mul_sub,
    hPP, hRR, hAA, hAP, hAR, tr_sub', tr_comm P A, tr_comm R A, tr_comm R P, hPR]
  have htP : tr P = 1 := (tr_proj _).trans (F.norm_one _)
  have htR : tr R = 1 := (tr_proj _).trans (F.norm_one _)
  have htA : tr A = 2 := F.pairQ_rank h
  linarith

theorem pairQ_error {i j : Fin n} (h : F.correlation i j < 1) :
    hs (1 - F.pairQ i j - proj (F.v i) - proj (F.v j)) ≤ 2 * F.correlation i j := by
  have hc : 0 ≤ F.correlation i j := norm_nonneg _
  nlinarith only [hc, F.pairQ_error_sq h, sq_nonneg (F.correlation i j)]

end Frame
end C1
