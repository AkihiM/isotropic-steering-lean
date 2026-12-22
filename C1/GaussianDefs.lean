import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
Definitions for the complex Gaussian law in the normalization of §2.
-/

noncomputable section

open MeasureTheory

namespace C1

abbrev Vec (d : ℕ) := Fin d → ℂ

/-- The standard circular complex Gaussian of variance one. -/
def gaussianLine : Measure ℂ :=
  volume.withDensity fun z : ℂ => ENNReal.ofReal (Real.exp (-(‖z‖ ^ 2)) / Real.pi)

/-- Independent coordinates, joint density π⁻ᵈ exp(-∑ᵢ |gᵢ|²). -/
def gaussian (d : ℕ) : Measure (Vec d) :=
  Measure.pi fun _ : Fin d => gaussianLine

def H (d : ℕ) : ℝ := ∑ i : Fin d, ((i.val : ℝ) + 1)⁻¹

end C1

