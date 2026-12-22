import C1.PairProjection

/-! Comparing the blocks based at two neighbouring directions.
The estimate on the diagonal is quadratic in projector distance except
for a term proportional to the transverse column. -/
noncomputable section
open Matrix Real
namespace C1
variable {d n : ℕ}

lemma tr_star' (A : Mat d) : tr Aᴴ = tr A := by
  simp [tr,trace,diag_apply]

namespace Frame
variable (F : Frame d n)

lemma hs_diff_proj (i j : Fin n) :
    hs (proj (F.v i) - proj (F.v j)) ^ 2 = 2 * (1 - F.ov i j) := by
  let P := proj (F.v i)
  let R := proj (F.v j)
  have hP : Pᴴ = P := proj_hermitian _
  have hR : Rᴴ = R := proj_hermitian _
  have hPP : P * P = P := proj_idem _ (F.norm_one _)
  have hRR : R * R = R := proj_idem _ (F.norm_one _)
  have ht : tr (P*R) = F.ov i j := by
    unfold P R; rw [tr_mul_proj,quad_proj]; rfl
  have htP : tr P = 1 := (tr_proj _).trans (F.norm_one _)
  have htR : tr R = 1 := (tr_proj _).trans (F.norm_one _)
  change hs (P-R)^2 = _
  rw [hs_sq_trace,conjTranspose_sub,hP,hR,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    hPP,hRR,tr_sub',tr_sub',tr_sub',tr_comm R P,ht,htP,htR]
  ring

lemma off_compare (A : Mat d) (i j : Fin n) :
    hs ((1-proj (F.v i))*A*proj (F.v i)) ≤
    hs ((1-proj (F.v j))*A*proj (F.v j)) + 2*hs A * hs (proj (F.v i)-proj (F.v j)) := by
  let P := proj (F.v i)
  let R := proj (F.v j)
  let E := P - R
  have hP : Pᴴ = P := proj_hermitian _
  have hp : hs ((1-P)*A) ≤ hs A :=
    hs_project_left _ (by rw [conjTranspose_sub,hP,conjTranspose_one])
      (comp_idem _ (proj_idem _ (F.norm_one i))) _
  have hr : hs (A*R) ≤ hs A :=
    hs_project_right _ (proj_hermitian _) (proj_idem _ (F.norm_one j)) _
  have he : (1-P)*A*P = (1-R)*A*R + (1-P)*A*E - E*(A*R) := by
    simp only [E,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_assoc]; abel
  change hs ((1-P)*A*P) ≤ _
  rw [he]
  refine (hs_sub _ _).trans ((add_le_add (hs_add _ _) le_rfl).trans ?_)
  have h1 := (hs_mul ((1-P)*A) E).trans (mul_le_mul_of_nonneg_right hp (hs_nn _))
  have h2 := (hs_mul E (A*R)).trans (mul_le_mul_of_nonneg_left hr (hs_nn _))
  change _ ≤ hs ((1-R)*A*R) + 2*hs A*hs E
  linarith only [h1,h2]

lemma diagonal_compare (A : Mat d) (hA : A.IsHermitian) (i j : Fin n) :
    |quad A (F.v i) - quad A (F.v j)| ≤
      4 * (1 - F.ov i j) * hs A +
      2 * hs (proj (F.v i) - proj (F.v j)) * hs ((1-proj (F.v j))*A*proj (F.v j)) := by
  let P := proj (F.v i)
  let R := proj (F.v j)
  let E := P - R
  let N := (1-R)*A*R
  let b := quad A (F.v j)
  have hP : Pᴴ = P := proj_hermitian _
  have hR : Rᴴ = R := proj_hermitian _
  have hPP : P * P = P := proj_idem _ (F.norm_one _)
  have hRR : R * R = R := proj_idem _ (F.norm_one _)
  have hE : Eᴴ = E := by unfold E; rw [conjTranspose_sub,hP,hR]
  have he : E = E*E + R*E + E*R := by
    simp only [E, Matrix.sub_mul, Matrix.mul_sub,hPP,hRR]; abel
  have ht : tr (R*E) = F.ov i j - 1 := by
    rw [show E = P-R from rfl,Matrix.mul_sub,hRR,tr_sub',tr_comm R P]
    unfold P R; rw [tr_mul_proj,quad_proj,tr_proj,F.norm_one]; rfl
  have h0 : tr (A*E) = quad A (F.v i) - quad A (F.v j) := by
    unfold E P R; rw [Matrix.mul_sub,tr_sub',tr_mul_proj,tr_mul_proj]
  have h1 : tr (A*(E*R)) = tr (A*R*E) := by
    rw [← tr_star',conjTranspose_mul,conjTranspose_mul,hR,hE,hA.eq,tr_comm,Matrix.mul_assoc]
  have h2 : A * R = N + (b:ℂ) • R := by
    rw [show (b:ℂ) • R = R*A*R from (proj_sandwich _ hA _).symm]
    unfold N; rw [Matrix.sub_mul, Matrix.one_mul,Matrix.sub_mul,sub_add_cancel]
  have h3 : tr (A*R*E) = tr (N*E) + b * (F.ov i j - 1) := by
    rw [h2,Matrix.add_mul,Matrix.smul_mul,tr_add',tr_smul,ht]
  have h4 : |tr (A*(E*E))| ≤ hs A * (2*(1-F.ov i j)) := by
    refine (tr_mul_hs _ _).trans (mul_le_mul_of_nonneg_left ((hs_mul _ _).trans_eq ?_) (hs_nn _))
    rw [← sq]; exact F.hs_diff_proj i j
  have h5 : |b * (F.ov i j - 1)| ≤ hs A * (1-F.ov i j) := by
    rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr (F.ov_le_one i j)),neg_sub]
    exact mul_le_mul_of_nonneg_right (quad_le_hs _ _ (F.norm_one j))
      (sub_nonneg.mpr (F.ov_le_one i j))
  rw [← h0,he,Matrix.mul_add,Matrix.mul_add,tr_add',tr_add',h1,← Matrix.mul_assoc A R,h3]
  obtain ⟨h6,h7⟩ := abs_le.mp (tr_mul_hs N E)
  obtain ⟨h8,h9⟩ := abs_le.mp h4
  obtain ⟨ha,hb⟩ := abs_le.mp h5
  change _ ≤ 4*(1-F.ov i j)*hs A + 2*hs E*hs N
  exact abs_le.mpr (by constructor <;> linarith only [h6,h7,h8,h9,ha,hb])

end Frame
end C1
