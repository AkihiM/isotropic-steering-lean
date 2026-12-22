import C1.Slice

/-! Restricting a Hermitian quadratic form supported on the complement. -/
noncomputable section
open Matrix MeasureTheory
namespace C1.Slice
variable {d : ℕ} {v : Vec (d+1)} (S : Slice v) (A : Mat (d+1))

def form : Mat d := S.Uᴴ * A * S.U

lemma form_hermitian (ha : A.IsHermitian) : (S.form A).IsHermitian := by
  show (S.form A)ᴴ = S.form A
  rw [form,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,ha.eq,Matrix.mul_assoc]

lemma recover (h : (1-proj v)*A*(1-proj v) = A) :
    S.U*S.form A*S.Uᴴ = A := by
  rw [form,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (_ * A), S.onto,h]

lemma quad_form (h : (1-proj v)*A*(1-proj v) = A) (g : Vec (d+1)) :
    quad (S.form A) (S.Uᴴ *ᵥ g) = quad A g := by
  rw [quad,star_mulVec, ← dotProduct_mulVec,conjTranspose_conjTranspose,mulVec_mulVec,mulVec_mulVec,
    S.recover A h]; rfl

lemma tr_expand (T : Mat d) : tr (S.U*T*S.Uᴴ) = tr T := by
  rw [tr,trace_mul_comm,← Matrix.mul_assoc,S.iso,Matrix.one_mul]; rfl

lemma tr_form (h : (1-proj v)*A*(1-proj v) = A) : tr (S.form A) = tr A := by
  rw [← S.tr_expand (S.form A),S.recover A h]

lemma hs_expand (T : Mat d) : hs (S.U*T*S.Uᴴ) = hs T := by
  apply (sq_eq_sq₀ (hs_nn _) (hs_nn _)).mp
  rw [hs_sq_trace,hs_sq_trace,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    ← S.tr_expand (Tᴴ * T)]
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc S.Uᴴ S.U,S.iso,Matrix.one_mul]

lemma hs_form (h : (1-proj v)*A*(1-proj v) = A) : hs (S.form A) = hs A := by
  rw [← S.hs_expand (S.form A),S.recover A h]

end C1.Slice
