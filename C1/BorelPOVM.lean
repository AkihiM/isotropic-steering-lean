import C1.Frame
import C1.Borel
import C1.BorelSeparation

/-! From the finite Hermitian support inequalities on the sphere to Simulates. -/
noncomputable section
open MeasureTheory ProbabilityTheory Matrix
open scoped ComplexOrder

namespace C1
namespace Borel

variable {d n : ℕ} {Y : Type} [MeasurableSpace Y]

lemma transpose_quad (A : Mat d) (x : Vec d) :
    quad Aᵀ x = quad A (star x) := by
  rw [quad, quad, dotProduct_transpose_mulVec, star_star]

lemma cond_quad (η : ℝ) (A : Mat d) (x : Vec d) :
    quad (conditionalState η A) x = quad (noise η A) (star x) / d := by
  have he : ((d : ℂ)⁻¹) = ((d : ℝ)⁻¹ : ℝ) := by simp
  rw [conditionalState, he, quad_smul, transpose_quad, inv_mul_eq_div]

lemma trace_law (M : POVM d Y) (s : Set Y) (hs : MeasurableSet s) :
    (∑ k : Fin d, M.law (Pi.single k 1)).real s = tr (M.effect s) := by
  haveI := M.finite
  rw [measureReal_def, sum_apply, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  change (∑ k : Fin d, (M.law (Pi.single k 1)).real s) = _
  simp_rw [M.evaluate _ s hs]
  simp [quad, tr, trace, mulVec, dotProduct, Pi.single_apply]

lemma cond_law (M : POVM d Y) {η : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1) :
    ∃ ν : Vec d → Measure Y, (∀ x, IsFiniteMeasure (ν x)) ∧
      ∀ x s, MeasurableSet s → (ν x).real s = quad (conditionalState η (M.effect s)) x := by
  haveI := M.finite
  let a := η / d
  let b (x : Vec d) := (1 - η) * mass (star x) / (d : ℝ)^2
  have ha : 0 ≤ a := div_nonneg hη (Nat.cast_nonneg _)
  have hb (x) : 0 ≤ b x :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hη') (mass_nonneg _)) (sq_nonneg _)
  refine ⟨fun x ↦ a.toNNReal • M.law (star x) +
    (b x).toNNReal • ∑ k : Fin d, M.law (Pi.single k 1), fun _ ↦ by infer_instance, ?_⟩
  intro x s hs
  rw [measureReal_add_apply, measureReal_nnreal_smul_apply, measureReal_nnreal_smul_apply,
    Real.coe_toNNReal a ha, Real.coe_toNNReal _ (hb x), trace_law _ _ hs, M.evaluate _ _ hs,
    cond_quad, noise, quad_add, quad_smul, quad_smul, quad_one]
  unfold a b
  simp only [div_eq_mul_inv, inv_pow]
  ring

lemma povm_nonempty [NeZero d] (M : POVM d Y) : Nonempty Y := by
  by_contra! hy
  have h := M.evaluate (Pi.single 0 1) Set.univ MeasurableSet.univ
  have hempty : (Set.univ : Set Y) = ∅ := Set.eq_empty_of_forall_notMem (fun y ↦ isEmptyElim y)
  rw [M.total, quad_one, hempty, measureReal_empty] at h
  have hm : ‖(Pi.single 0 (1 : ℂ) : Vec d) 0‖ ^ 2 ≤ mass (Pi.single 0 1 : Vec d) :=
    Finset.single_le_sum (f := fun i ↦ ‖(Pi.single 0 (1 : ℂ) : Vec d) i‖^2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _)
  rw [← h] at hm
  simp at hm
  exact (not_le_of_gt zero_lt_one) hm

lemma finite_partition (M : POVM d Y) {h : Y → Fin n} (hh : Measurable h) :
    ∑ i, M.effect (h ⁻¹' {i}) = 1 := by
  haveI := M.finite
  apply Matrix.ext_iff_dotProduct_mulVec_of_complex.mpr
  intro x
  apply Complex.ext
  · change quad _ x = quad _ x
    rw [quad_sum]
    simp_rw [← M.evaluate x _ (hh (measurableSet_singleton _))]
    rw [sum_measureReal_preimage_singleton _ (fun i _ ↦ hh (measurableSet_singleton i)),
      Finset.coe_univ, Set.preimage_univ, M.evaluate _ _ MeasurableSet.univ, M.total]
  · rw [sum_mulVec, dotProduct_sum, Complex.im_sum, one_mulVec, dot_mass, Complex.ofReal_im]
    exact Finset.sum_eq_zero fun i _ ↦
      Matrix.isHermitian_iff_im_dotProduct_mulVec_eq_zero_of_complex.mp
        (M.positive _ (hh (measurableSet_singleton i))).isHermitian x

lemma continuous_test (x : Vec d) : Continuous (fun ψ : Sphere d ↦ quad (proj ψ.val)ᵀ x) := by
  simp only [transpose_quad, quad_proj, dotProduct, Pi.star_apply]
  exact ((continuous_finsetSum _ (fun i _ ↦
    ((continuous_apply i).comp continuous_subtype_val).star.mul continuous_const)).norm).pow 2

lemma test_eq (u x : Vec d) : quad (proj (star x)) u = quad (proj u)ᵀ x := by
  rw [transpose_quad, quad_proj, quad_proj, reverse_inner, Complex.norm_conj]

end Borel
open Borel

/-- It suffices to prove support inequalities against finite Hermitian arrays.
Here the common parent is held fixed, including at the endpoint. -/
theorem simulates_of_finite_support {d : ℕ} [NeZero d] [CompactSpace (Sphere d)]
    (σ : Measure (Sphere d)) [IsProbabilityMeasure σ] {η : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1)
    (h : ∀ (n : ℕ) [NeZero n] (E : Fin n → Mat d),
      (∀ i, (E i).PosSemidef) → (∑ i, E i) = 1 →
      ∀ (A : Fin n → Mat d), (∀ i, (A i).IsHermitian) →
        (∑ i, tr (noise η (E i) * A i) / d) ≤
          ∫ ψ, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ quad (A i) ψ.val) ∂σ) :
    Simulates σ (fun ψ ↦ (proj ψ.val)ᵀ) η := by
  intro Y _ _ M
  haveI := povm_nonempty M
  obtain ⟨ν,hν,hval⟩ := cond_law M hη hη'
  let f (x : Vec d) (ψ : Sphere d) := quad (proj ψ.val)ᵀ x
  have hf : ∀ x, Continuous (f x) := continuous_test
  have hf0 : ∀ x ψ, 0 ≤ f x ψ := by
    intro x ψ
    unfold f
    rw [transpose_quad, quad_proj]
    exact sq_nonneg _
  have hfin : ∀ (n : ℕ) (u : Y → Fin n), Measurable u →
      (fun i j ↦ (ν j).real (u ⁻¹' {i})) ∈ responseSet σ n f := by
    intro n u hu
    haveI : NeZero n := ⟨fun h0 ↦ by
      subst n
      exact Fin.elim0 (u (Classical.arbitrary Y))⟩
    apply mem_responseSet_of_finite_support hf
    intro s c
    let E (i : Fin n) := M.effect (u ⁻¹' {i})
    let A (i : Fin n) := ∑ j : s, (c i j : ℂ) • proj (star j.val)
    have hA (i) : (A i).IsHermitian := by
      unfold A IsHermitian
      rw [Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun j _ ↦
        (proj_hermitian (star j.val)).smul (by simp [IsSelfAdjoint])
    have hs := h n E (fun i ↦ M.positive _ (hu (measurableSet_singleton i)))
      (finite_partition M hu) A hA
    have h1 (i) : tr (noise η (E i) * A i) / d =
        ∑ j : s, c i j * (ν j.val).real (u ⁻¹' {i}) := by
      unfold A
      rw [Finset.mul_sum, tr_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      rw [Matrix.mul_smul, tr_smul, tr_mul_proj, hval _ _ (hu (measurableSet_singleton i)),
        cond_quad, mul_div_assoc]
    have h2 (i) (ψ : Sphere d) : quad (A i) ψ.val = ∑ j : s, c i j * f j.val ψ := by
      unfold A
      rw [quad_sum]
      simp_rw [quad_smul, test_eq]
      rfl
    simp_rw [h1, h2] at hs
    exact hs
  obtain ⟨κ,hκ,hk⟩ := borel_lift σ f hf hf0 ν hfin
  exact ⟨κ,hκ,fun s hs x ↦ (hk s hs x).trans (hval x s hs)⟩

end C1

