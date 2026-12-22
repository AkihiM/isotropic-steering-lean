import C1.GaussianHaar
import C1.Frame

noncomputable section
open MeasureTheory Matrix

namespace C1.Necessity
variable {d : ℕ}

/-- Columns of a basis on Alice's side. -/
def col (U : unitary (Mat d)) (i : Fin d) : Vec d := fun j ↦ (U : Mat d) j i

/-- Bob scores the corresponding conjugate basis. -/
def score [NeZero d] (A : Mat d) (U : unitary (Mat d)) :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ quad A (star (col U i)))

theorem score_proj [NeZero d] (v : Vec d) (U : unitary (Mat d)) :
    score (proj v) U = pureBasisScore U (star v) := by
  have h (i : Fin d) : quad (proj v) (star (col U i)) = ‖(U.valᴴ *ᵥ star v) i‖ ^ 2 := by
    rw [quad_proj, dotProduct_comm]
    rfl
  simp only [score, h, pureBasisScore]

theorem pure_score_mean [NeZero d] (v : Vec d) (hv : mass v = 1) :
    (∫ U, score (proj v) U ∂basisLaw d) = H d / d := by
  simp_rw [score_proj]
  exact pureBasisScore_mean ⟨star v, by simpa [mass] using hv⟩

end C1.Necessity

