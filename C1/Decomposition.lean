import C1.Frame

/-! Finite-dimensional spectral refinement. -/
noncomputable section
open Matrix
open scoped ComplexOrder
namespace C1
variable {d : ℕ}

theorem psd_decomp {A : Mat d} (hA : A.PosSemidef) :
    ∃ (v : Fin d → Vec d) (w : Fin d → ℝ),
      (∀ i, mass (v i) = 1) ∧ (∀ i, 0 ≤ w i) ∧ A = ∑ i, (w i : ℂ) • proj (v i) := by
  let U : Mat d := hA.1.eigenvectorUnitary
  let v (i : Fin d) : Vec d := fun j => U j i
  have hu : Uᴴ * U = 1 := hA.1.eigenvectorUnitary.property.1
  refine ⟨v, hA.1.eigenvalues, ?_, hA.eigenvalues_nonneg, ?_⟩
  · intro i
    apply Complex.ofReal_injective
    rw [← dot_mass, Complex.ofReal_one]
    have hi : (Uᴴ * U) i i = 1 := by rw [hu, Matrix.one_apply_eq]
    exact hi
  · conv_lhs => rw [hA.1.spectral_theorem, Unitary.conjStarAlgAut_apply]
    change U * diagonal _ * Uᴴ = _
    ext j k
    rw [Matrix.mul_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Function.comp_apply, proj,
      Matrix.smul_apply, vecMulVec_apply, v, Pi.star_apply, smul_eq_mul]
    change U j i * (hA.1.eigenvalues i : ℂ) * star (U k i) = _
    ring

end C1
