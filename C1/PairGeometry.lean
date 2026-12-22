import C1.Frame
import Mathlib.Analysis.Matrix.Normed

/-! Block estimates for separation in §4. All matrix norms here are the
unnormalized Hilbert–Schmidt norm, and all lengths use the Euclidean norm. -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.Frobenius ComplexOrder
namespace C1

variable {d n : ℕ}

theorem hs_norm (A : Mat d) : hs A = ‖A‖ := by
  rw [frobenius_norm_def, hs, Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]

theorem hs_nn (A : Mat d) : 0 ≤ hs A := Real.sqrt_nonneg _

lemma hs_outer (v x : Vec d) (hv : mass v = 1) :
    hs (vecMulVec x (star v)) = Real.sqrt (mass x) := by
  unfold hs
  congr 1
  simp only [vecMulVec_apply, Pi.star_apply, norm_mul, norm_star, mul_pow, ← Finset.mul_sum,
    show ∑ i, ‖v i‖ ^ 2 = 1 from hv, mul_one, mass]

theorem hs_mul_proj (v : Vec d) (hv : mass v = 1) (A : Mat d) :
    hs (A * proj v) = Real.sqrt (mass (A *ᵥ v)) := by
  rw [proj, mul_vecMulVec, hs_outer v _ hv]

theorem hs_proj (v : Vec d) (hv : mass v = 1) : hs (proj v) = 1 := by
  rw [proj, hs_outer v _ hv, hv, Real.sqrt_one]

theorem quad_le_hs (A : Mat d) (v : Vec d) (hv : mass v = 1) :
    |quad A v| ≤ hs A := by
  have h := Matrix.norm_trace_mul_le_frobenius_norm A (proj v)
  rw [← hs_norm, ← hs_norm, hs_proj v hv, mul_one] at h
  rw [← tr_mul_proj]
  exact (Complex.abs_re_le_norm _).trans h

lemma proj_sandwich (A : Mat d) (hA : A.IsHermitian) (v : Vec d) :
    proj v * A * proj v = (quad A v : ℂ) • proj v := by
  have he : (quad A v : ℂ) = star v ⬝ᵥ A *ᵥ v := by
    apply Complex.ext
    · exact Complex.ofReal_re _
    · rw [Complex.ofReal_im, Matrix.isHermitian_iff_im_dotProduct_mulVec_eq_zero_of_complex.mp hA]
  rw [he, Matrix.mul_assoc, show A * proj v = vecMulVec (A *ᵥ v) (star v) from
    Matrix.mul_vecMulVec _ _ _, Matrix.mul_vecMulVec, proj_mul, smul_vecMulVec]
  rfl

theorem hs_sq_trace (A : Mat d) : hs A ^ 2 = tr (Aᴴ * A) := by
  rw [tr, trace_mul_comm, ← frobenius_norm_sq_eq_trace, hs_norm]
  change ‖A‖ ^ 2 = ((‖A‖ : ℂ) ^ 2).re
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

lemma mass_mul (A : Mat d) (x : Vec d) : mass (A *ᵥ x) = quad (Aᴴ * A) x := by
  rw [← Complex.ofReal_re (mass _), ← dot_mass, star_mulVec, ← dotProduct_mulVec,
    mulVec_mulVec]
  rfl

namespace Frame
variable (F : Frame d n) (B : Fin n → Mat d)

def diagonalScore (i : Fin n) := quad (B i) (F.v i)
def transverse (i : Fin n) := (1 - proj (F.v i)) * B i * (1 - proj (F.v i))
def offLength (i : Fin n) := Real.sqrt (mass (F.off B i))
def pairM (i j : Fin n) :=
  |F.beta B i - F.beta B j| + |F.diagonalScore B i - F.diagonalScore B j| +
  hs (F.transverse B i - F.transverse B j) +
  Real.sqrt (Real.log d) * (F.offLength B i + F.offLength B j)
def pairU (i j : Fin n) := F.size B i + F.size B j
def pairE (i j : Fin n) :=
  Real.sqrt (mass (B i *ᵥ F.v j)) + Real.sqrt (mass (B j *ᵥ F.v i))
def stripWidth (i j : Fin n) := min 1 (F.pairU B i j)
def penalty (i : Fin n) := F.size B i * min (F.size B i) 1

theorem weighted_mass (A : Mat d) :
    (∑ i, F.p i * mass (A *ᵥ F.v i)) = hs A ^ 2 / d := by
  simp_rw [mass_mul, F.sum_p_quad, hs_sq_trace]

theorem offLength_nn (i : Fin n) : 0 ≤ F.offLength B i := Real.sqrt_nonneg _

theorem penalty_nn (i : Fin n) : 0 ≤ F.penalty B i :=
  mul_nonneg (F.size_nonneg B i) (le_min (F.size_nonneg B i) zero_le_one)

theorem stripWidth_nn (i j : Fin n) : 0 ≤ F.stripWidth B i j :=
  le_min zero_le_one (add_nonneg (F.size_nonneg B i) (F.size_nonneg B j))

theorem pairM_nn (i j : Fin n) : 0 ≤ F.pairM B i j :=
  add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (hs_nn _))
    (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (F.offLength_nn B i) (F.offLength_nn B j)))

theorem truncation_cost (hB : F.Centered B) (i : Fin n) :
    hs (B i - F.transverse B i) ≤ |F.diagonalScore B i| + 2 * F.offLength B i := by
  let P := proj (F.v i)
  let Q := 1 - P
  let A := Q * B i * P
  have hp : Pᴴ = P := proj_hermitian _
  have hq : Qᴴ = Q := by rw [show Q = 1 - P from rfl, conjTranspose_sub, hp, conjTranspose_one]
  have ha : ‖A‖ = F.offLength B i := by
    rw [← hs_norm, show A = Q * B i * proj (F.v i) from rfl, hs_mul_proj _ (F.norm_one _),
      ← mulVec_mulVec]
    rfl
  have hb : B i - F.transverse B i = (F.diagonalScore B i : ℂ) • P + A + Aᴴ := by
    rw [show (F.diagonalScore B i : ℂ) • P = P * B i * P from
      (proj_sandwich (B i) (hB.1 i) (F.v i)).symm]
    change B i - Q * B i * Q = _ + Q * B i * P + (Q * B i * P)ᴴ
    rw [conjTranspose_mul, conjTranspose_mul, hp, hq, (hB.1 i).eq]
    simp only [Q, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    abel
  rw [hb, hs_norm]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, ← hs_norm P, hs_proj _ (F.norm_one i),
    frobenius_norm_conjTranspose, ha]
  exact le_of_eq (by ring)

end Frame
end C1
