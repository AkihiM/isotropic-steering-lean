import C1.GaussianHaar
import C1.PairProjection

/-! Identifying the orthogonal complement of one unit vector with the
standard complex space of one lower dimension. -/
noncomputable section
open Matrix MeasureTheory
namespace C1

variable {d n : ℕ}
abbrev Inclusion (d : ℕ) := Matrix (Fin (d+1)) (Fin d) ℂ

structure Slice (v : Vec (d+1)) where
  U : Inclusion d
  iso : Uᴴ * U = 1
  onto : U * Uᴴ = 1 - proj v
  law : MeasurePreserving Uᴴ.mulVec (gaussian (d+1)) (gaussian d)

lemma slice_exists (v : Vec (d+1)) (hv : mass v = 1) : Nonempty (Slice v) := by
  obtain ⟨B,hB⟩ := basis_first (d := d+1) ⟨v,hv⟩
  let W := B.val
  have hw : Wᴴ * W = 1 := (Matrix.mem_unitaryGroup_iff').mp B.property
  have h0 : W.col 0 = v := by
    rw [Matrix.mulVec_single_one] at hB; exact hB
  let U : Inclusion d := Matrix.of fun i j => W i j.succ
  have h1 : Uᴴ * U = 1 := by
    ext i j
    have h := congrFun (congrFun hw i.succ) j.succ
    simpa [U,Matrix.mul_apply,Matrix.one_apply,conjTranspose_apply] using h
  have h2 : U * Uᴴ = 1 - proj v := by
    have hh := mul_eq_one_comm.mp hw
    ext i j
    have h := congrFun (congrFun hh i) j
    rw [Matrix.mul_apply,Fin.sum_univ_succ,conjTranspose_apply] at h
    rw [Matrix.sub_apply,← h, ← h0]
    simp [U,Matrix.mul_apply,proj,vecMulVec_apply,conjTranspose_apply,col]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℂ) 0
  have he : MeasurePreserving e (gaussian (d+1)) (gaussianLine.prod (gaussian d)) :=
    measurePreserving_piFinSuccAbove (fun _ => gaussianLine) 0
  have hg := gaussian_unitary Wᴴ (by rw [conjTranspose_conjTranspose,mul_eq_one_comm.mp hw])
  refine ⟨U,h1,h2,?_⟩
  have h := (measurePreserving_snd (μ := gaussianLine) (ν := gaussian d)).comp (he.comp hg)
  convert h using 1
  funext g j
  simp [U,e,Function.comp_def,MeasurableEquiv.piFinSuccAbove,mulVec,dotProduct,
    Fin.insertNthEquiv,conjTranspose_apply]
  rfl

namespace Slice
variable {v : Vec (d+1)} (S : Slice v)

lemma orth {u : Vec (d+1)} (hu : star v ⬝ᵥ u = 0) :
    S.U *ᵥ (S.Uᴴ *ᵥ u) = u := by
  rw [mulVec_mulVec,S.onto,Matrix.sub_mulVec,one_mulVec,proj_mul,hu,zero_smul,sub_zero]

lemma inner {u : Vec (d+1)} (hu : star v ⬝ᵥ u = 0) (g : Vec (d+1)) :
    star (S.Uᴴ *ᵥ u) ⬝ᵥ (S.Uᴴ *ᵥ g) = star u ⬝ᵥ g := by
  have h := congrArg (fun x => star x ⬝ᵥ g) (S.orth hu)
  exact (by rw [star_mulVec,← dotProduct_mulVec] at h; exact h)

lemma unit {u : Vec (d+1)} (hu : star v ⬝ᵥ u = 0) :
    mass (S.Uᴴ *ᵥ u) = mass u := by
  apply Complex.ofReal_injective
  rw [← dot_mass,← dot_mass,S.inner hu]

lemma transport (u : Vec (d+1)) :
    proj (S.Uᴴ *ᵥ u) = S.Uᴴ * proj u * S.U := by
  rw [proj,proj,mul_vecMulVec,vecMulVec_mul,star_mulVec,conjTranspose_conjTranspose]

lemma tight (w : Fin n → ℝ) (u : Fin n → Vec (d+1))
    (h : ∑ j, (w j : ℂ) • proj (u j) = 1 - proj v) :
    ∑ j, (w j : ℂ) • proj (S.Uᴴ *ᵥ u j) = 1 := by
  calc
    _ = S.Uᴴ * (∑ j, (w j : ℂ) • proj (u j)) * S.U := by
      simp only [S.transport, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    _ = _ := by rw [h,← S.onto, ← Matrix.mul_assoc, S.iso, Matrix.one_mul, S.iso]

end Slice
end C1
