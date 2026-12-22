import C1.Refinement
import C1.GaussianSphere
import C1.BorelPOVM

/-! §2 in full, conditional only on the normalized finite Gaussian inequality
in the *same* dimension. No uniformity over POVMs is needed for disintegration. -/
noncomputable section
open Matrix MeasureTheory
open scoped ComplexOrder
namespace C1
variable {d : ℕ} {η : ℝ}

theorem gaussian_parent [NeZero d] (h : RankOneDual d η) (hη : 0 ≤ η) (hη' : η ≤ 1) :
    Simulates (gaussianSphere d) (fun ψ => (proj ψ.val)ᵀ) η := by
  have := compact_gaussianSphere d
  apply simulates_of_finite_support _ hη hη'
  intro n hn E hE ht A hA
  rw [gaussianSphere_peak, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (finite_dual h E hE ht A hA) (Nat.cast_nonneg _)

theorem gaussian_lhs [NeZero d]
    (h : Simulates (gaussianSphere d) (fun ψ => (proj ψ.val)ᵀ) η) : HasLHS d η := by
  refine ⟨Sphere d, inferInstance, gaussianSphere d, fun ψ => (proj ψ.val)ᵀ, inferInstance,
    ?_, ?_, h⟩
  · intro i j
    simp only [Matrix.transpose_apply, proj, vecMulVec_apply, Pi.star_apply]
    exact ((measurable_pi_apply j).comp measurable_subtypeVal).mul
      (continuous_star.measurable.comp ((measurable_pi_apply i).comp measurable_subtypeVal))
  · intro ψ
    exact ⟨(proj_psd ψ.val).transpose, by simpa [tr] using ((tr_proj ψ.val).trans ψ.property)⟩

theorem sufficiency (hd : 2 ≤ d) (hb : Basic d) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hle : η ≤ threshold d) : HasLHS d η := by
  have : NeZero d := ⟨by omega⟩
  exact gaussian_lhs (gaussian_parent (basic_to_dual hd hb hη hle) hη hη')
end C1
