import C1.Main
import C1.Parent

/-! Theorem 1 in tensor notation and as postprocessing of a matrix-valued POVM. -/
noncomputable section
open Matrix MeasureTheory ProbabilityTheory Filter
open scoped ComplexOrder
namespace C1
open TwoCopies

lemma isotropic_trace (d : ℕ) [NeZero d] (η : ℝ) : (isotropic d η).trace = 1 := by
  have h : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [isotropic,trace_add,trace_smul,trace_smul,entangled_trace,trace_one]
  simp only [Pair,Fintype.card_prod,Fintype.card_fin,smul_eq_mul]
  push_cast
  field_simp
  ring

/-- This statement also fixes the actual sphere law and identifies the
parent on every measurable event by entrywise integration. -/
theorem isotropic_steering :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∃ _ : NeZero d,
      Uniform (gaussianSphere d) ∧
      (∀ s, MeasurableSet s → ∀ i j, (Parent.haar d).effect s i j =
        ∫ ψ in s, (d:ℂ) * proj ψ.val i j ∂gaussianSphere d) ∧
      ∀ η : ℝ, 0 ≤ η → η ≤ 1 →
        (isotropic d η).PosSemidef ∧ (isotropic d η).trace = 1 ∧
        (HasStateLHS (isotropic d η) ↔ η ≤ threshold d) ∧
        (η ≤ threshold d → ∀ (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y]
          (M : POVM d Y), ∃ κ : Kernel (Sphere d) Y, IsMarkovKernel κ ∧
          ∀ s, MeasurableSet s → ∀ i j,
            (∫ ψ, ((κ ψ).real s : ℂ) * ((d:ℂ) * proj ψ.val i j) ∂gaussianSphere d)
              = noise η (M.effect s) i j) := by
  obtain ⟨d₀,h⟩ := stability_basic gaussian_stability
  refine ⟨max 2 d₀,fun d hd => ?_⟩
  have hd' : 2 ≤ d := by omega
  have hn : NeZero d := ⟨by omega⟩
  have hb := h d (by omega)
  refine ⟨hn,gaussianSphere_uniform d,fun _ hs => Parent.haar_entry hs,
    fun η hη hη' => ⟨isotropic_psd d η hη hη',isotropic_trace d η,
    (state_isotropic η).trans (fixedDimension hd' hb hη hη'),?_⟩⟩
  intro ht Y _ _ M
  have hp := gaussian_parent (basic_to_dual hd' hb hη ht) hη hη'
  obtain ⟨κ,hκ,hk⟩ := Parent.postprocessing hp M
  exact ⟨κ,hκ,fun s hs i j => congrArg (fun A : Mat d => A i j) (hk s hs)⟩

end C1
