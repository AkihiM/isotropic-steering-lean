import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Probability.Kernel.Defs
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.Analysis.Convex.Hull
import C1.GaussianDefs

/-! The finite frame, Gaussian stability and steering statements in Huang, C1.
All real quadratic forms below use the unnormalized matrix trace convention.
-/
noncomputable section
open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder
namespace C1

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
variable {d n : ℕ}

def mass (v : Vec d) : ℝ := ∑ a, ‖v a‖ ^ 2
def proj (v : Vec d) : Mat d := vecMulVec v (star v)
def quad (A : Mat d) (v : Vec d) : ℝ := (star v ⬝ᵥ A.mulVec v).re
def tr (A : Mat d) : ℝ := A.trace.re
def hs (A : Mat d) : ℝ := Real.sqrt (∑ a, ∑ b, ‖A a b‖ ^ 2)
def threshold (d : ℕ) : ℝ := (H d - 1) / ((d : ℝ) - 1)

structure Frame (d n : ℕ) where
  v : Fin n → Vec d
  w : Fin n → ℝ
  pos : ∀ i, 0 < w i
  unit : ∀ i, ∑ a, ‖v i a‖ ^ 2 = 1
  tight : ∑ i, (w i : ℂ) • proj (v i) = 1

namespace Frame
variable (F : Frame d n) (B : Fin n → Mat d)

def p (i : Fin n) : ℝ := F.w i / d
def ov (i j : Fin n) : ℝ := ‖star (F.v i) ⬝ᵥ F.v j‖ ^ 2
def defect (i : Fin n) : ℝ :=
  ∑ j, F.w j * F.ov i j * min 1 (Real.log d * (1 - F.ov i j))
def D : ℝ := ∑ i, F.p i * F.defect i

def beta (i : Fin n) : ℝ :=
  tr (B i) + (Real.log d - 1) * quad (B i) (F.v i)
def off (i : Fin n) : Vec d :=
  (1 - proj (F.v i)).mulVec ((B i).mulVec (F.v i))
def size (i : Fin n) : ℝ :=
  |F.beta B i| + hs (B i) + Real.sqrt (Real.log d) * Real.sqrt (mass (F.off B i))
def R : ℝ := ∑ i, F.p i * (F.size B i * min (F.size B i) 1)
def Centered : Prop :=
  (∀ i, (B i).IsHermitian) ∧ (∑ i, (F.p i : ℂ) • B i) = 0 ∧
    ∑ i, F.p i * quad (B i) (F.v i) = 0
def Split : Prop := ∀ i j, F.ov i j = 0 ∨ F.ov i j = 1
def X (g : Vec d) (i : Fin n) : ℝ := ‖star (F.v i) ⬝ᵥ g‖ ^ 2
def score [NeZero n] (g : Vec d) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => F.X g i + quad (B i) g)
def value [NeZero n] : ℝ := ∫ g, F.score B g ∂gaussian d
end Frame

/-- Theorem 2. One constant works uniformly over all dimensions and outcome counts. -/
def GaussianStability : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ (n : ℕ) [NeZero n]
    (F : Frame d n) (B : Fin n → Mat d), F.Centered B →
    H d + c * (F.D + F.R B) ≤ F.value B ∧
    (F.value B = H d ↔ F.Split ∧ ∀ i, B i = 0)

/-- A POVM, specified weakly by its measures on all vector states. -/
structure POVM (d : ℕ) (Y : Type) [MeasurableSpace Y] where
  effect : Set Y → Mat d
  positive : ∀ s, MeasurableSet s → (effect s).PosSemidef
  total : effect Set.univ = 1
  law : Vec d → Measure Y
  finite : ∀ x, IsFiniteMeasure (law x)
  evaluate : ∀ x s, MeasurableSet s → (law x).real s = quad (effect s) x

def noise (η : ℝ) (A : Mat d) : Mat d :=
  (η : ℂ) • A + (((1 - η) * tr A / d : ℝ) : ℂ) • (1 : Mat d)

/-- Born rule on Bob's side, tested on the conjugate vector. -/
def conditionalState (η : ℝ) (A : Mat d) : Mat d :=
  ((d : ℂ)⁻¹) • (noise η A)ᵀ

def Simulates {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (ρ : Ω → Mat d)
    (η : ℝ) : Prop :=
  ∀ (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] (M : POVM d Y),
    ∃ κ : Kernel Ω Y, IsMarkovKernel κ ∧ ∀ s, MeasurableSet s → ∀ x : Vec d,
      (∫ ω, (κ ω).real s * quad (ρ ω) x ∂μ) = quad (conditionalState η (M.effect s)) x

def HasLHS (d : ℕ) (η : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (ρ : Ω → Mat d),
    IsProbabilityMeasure μ ∧ (∀ i j, Measurable fun ω => ρ ω i j) ∧ (∀ ω, (ρ ω).PosSemidef ∧ tr (ρ ω) = 1) ∧
    Simulates μ ρ η

abbrev Sphere (d : ℕ) := {v : Vec d // mass v = 1}

/-- Invariance under every unitary defines the uniform probability on the sphere. -/
def Uniform (σ : Measure (Sphere d)) : Prop :=
  IsProbabilityMeasure σ ∧ ∀ (U : Mat d), Uᴴ * U = 1 →
    Measure.map (fun ψ : Sphere d => U.mulVec ψ.val) σ = Measure.map Subtype.val σ

/-- Theorem 1, with one Haar parent for the entire compatible interval. -/
def SteeringThreshold : Prop :=
  ∃ d₀ : ℕ, ∀ d ≥ d₀, ∃ σ : Measure (Sphere d), Uniform σ ∧
    ∀ η : ℝ, 0 ≤ η → η ≤ 1 →
      (HasLHS d η ↔ η ≤ threshold d) ∧
      (η ≤ threshold d → Simulates σ (fun ψ => (proj ψ.val)ᵀ) η)

end C1


