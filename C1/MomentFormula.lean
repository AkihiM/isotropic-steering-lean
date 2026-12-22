import C1.DiskAverage
import C1.PairPhases

/-! The first variation of the truncated centered quadratic moment. -/
noncomputable section
open MeasureTheory Matrix Real
namespace C1.Frame
variable {d n : ℕ} (F : Frame d n)

def face (i : Fin n) (x : ℝ) (z : ℂ) (S : Sets n) : Set (Vec d) :=
  {g | i ∈ S ∧ ∀ j ∈ S.erase i, F.X (pin (F.v i) z g) j ≤ x}

def field (T : Mat d) (i : Fin n) (z : ℂ) :=
  Tie.lin (z • (T *ᵥ F.v i))

def faceAmount (T : Mat d) (i : Fin n) (x : ℝ) (z : ℂ) :=
  ∑ S, Volume.prob F.v F.w S *
    ∫ g in F.face i x z S, F.field T i z (pin (F.v i) z g) ∂gaussian d

def MomentFormula : Prop :=
  ∀ x : ℝ, 0 < x → ∀ T : Mat d, T.IsHermitian →
    (∀ i, CircleIntegrable (F.faceAmount T i x) 0 (√x)) ∧
    F.diskMoment x T = -exp (-x) * ∑ i, Real.circleAverage (F.faceAmount T i x) 0 (√x)

end C1.Frame
