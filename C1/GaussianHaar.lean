import C1.GaussianSphere
import C1.Frame
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral

/-!
§2. Averaging ideal projective scores over a Haar-distributed basis.
No measurability of an experimental response in its basis parameter is needed.
-/

noncomputable section
open MeasureTheory Matrix Set TopologicalSpace WithLp
open scoped ComplexOrder MatrixOrder
namespace C1

variable {d : ℕ}

abbrev Bases (d : ℕ) := unitary (Mat d)

instance basesMeasurable (d : ℕ) : MeasurableSpace (unitary (Mat d)) := borel _
instance basesBorel (d : ℕ) : BorelSpace (unitary (Mat d)) := ⟨rfl⟩

private def wholeBases (d : ℕ) : PositiveCompacts (Bases d) :=
  ⟨⟨univ, isCompact_univ⟩, by simp⟩

def basisLaw (d : ℕ) : Measure (Bases d) := Measure.haarMeasure (wholeBases d)

instance basisLaw_prob (d : ℕ) : IsProbabilityMeasure (basisLaw d) where
  measure_univ := Measure.haarMeasure_self (K₀ := wholeBases d)

instance basisLaw_invariant (d : ℕ) : Measure.IsMulLeftInvariant (basisLaw d) := by
  unfold basisLaw
  infer_instance

/-- A prescribed unit vector can be the first column of a unitary. -/
theorem basis_first [NeZero d] (x : Sphere d) :
    ∃ U : Bases d, U.val *ᵥ Pi.single 0 1 = x.val := by
  let v : Fin d → EuclideanSpace ℂ (Fin d) := fun _ => toLp 2 x.val
  let s : Set (Fin d) := {0}
  have hv : Orthonormal ℂ (s.domRestrict v) := by
    constructor
    · intro i
      apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [EuclideanSpace.norm_sq_eq, one_pow]
      exact x.property
    · intro i j hij
      exact False.elim (hij (Subtype.ext
        ((show i.val = 0 from i.property).trans (show j.val = 0 from j.property).symm)))
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let U : Mat d := Matrix.of fun i j => b j i
  have hU : Uᴴ * U = 1 := by
    ext i j
    have h := (orthonormal_iff_ite.mp b.orthonormal) i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
    simpa only [U, Matrix.mul_apply, Matrix.of_apply, conjTranspose_apply, Matrix.one_apply,
      dotProduct, Pi.star_apply] using h
  refine ⟨⟨U, Matrix.mem_unitaryGroup_iff'.mpr hU⟩, ?_⟩
  change U *ᵥ Pi.single 0 1 = x.val
  rw [Matrix.mulVec_single_one]
  funext i
  simp [U, hb 0 (show (0 : Fin d) ∈ s by simp [s]), v]

variable [NeZero d]

def pureBasisScore (U : Bases d) (x : Vec d) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => ‖(U.valᴴ *ᵥ x) i‖ ^ 2)

theorem continuous_pureBasisScore :
    Continuous (fun p : Bases d × Vec d => pureBasisScore p.1 p.2) := by
  refine Continuous.finset_sup'_apply
    (f := fun i (p : Bases d × Vec d) => ‖(p.1.valᴴ *ᵥ p.2) i‖ ^ 2)
    Finset.univ_nonempty ?_
  intro i _
  simp only [mulVec, dotProduct, conjTranspose_apply]
  have hv : Continuous (fun p : Bases d × Vec d => p.1.val) :=
    continuous_subtype_val.comp continuous_fst
  exact (continuous_finsetSum Finset.univ fun j _ =>
    (hv.matrix_elem j i).star.mul ((continuous_apply j).comp continuous_snd)).norm.pow 2

private theorem pureBasisScore_scale (U : Bases d) (r : ℝ) (g : Vec d) :
    pureBasisScore U ((r : ℂ) • g) = r ^ 2 * pureBasisScore U g := by
  simp only [pureBasisScore, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun i hi => mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun j => ‖(U.valᴴ *ᵥ g) j‖ ^ 2) hi) (sq_nonneg r)
  · obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i => ‖(U.valᴴ *ᵥ g) i‖ ^ 2)
    rw [he]
    exact Finset.le_sup' (fun j => r ^ 2 * ‖(U.valᴴ *ᵥ g) j‖ ^ 2) hi

theorem pureBasisScore_sphere (U : Bases d) :
    (∫ ψ, pureBasisScore U ψ.val ∂gaussianSphere d) = H d / d := by
  have hc : Continuous (pureBasisScore U) :=
    (continuous_pureBasisScore (d := d)).comp
      (f := fun x : Vec d => (U, x)) (continuous_const.prodMk continuous_id)
  rw [gaussianSphere_homogeneous _ hc.measurable (fun r _ g => pureBasisScore_scale U r g)]
  exact congrArg (· / (d : ℝ)) (gaussian_unitary_max U.valᴴ
    (by rw [conjTranspose_conjTranspose]; exact U.property.2))

private theorem pureBasisScore_shift (x : Sphere d) :
    (∫ U, pureBasisScore U x.val ∂basisLaw d) =
      ∫ U, pureBasisScore U (Pi.single (0 : Fin d) 1) ∂basisLaw d := by
  obtain ⟨V,hV⟩ := basis_first x
  rw [← integral_mul_left_eq_self (μ := basisLaw d) (fun U => pureBasisScore U x.val) V]
  apply integral_congr_ae
  filter_upwards with U
  have h : (V * U).valᴴ *ᵥ x.val = U.valᴴ *ᵥ Pi.single 0 1 := by
    change (V.val * U.val)ᴴ *ᵥ x.val = _
    rw [← hV, conjTranspose_mul, ← mulVec_mulVec, mulVec_mulVec (Pi.single 0 1) V.valᴴ V.val,
      show V.valᴴ * V.val = 1 from V.property.1, one_mulVec]
  simp only [pureBasisScore, h]

theorem pureBasisScore_mean (x : Sphere d) :
    (∫ U, pureBasisScore U x.val ∂basisLaw d) = H d / d := by
  haveI := compact_gaussianSphere d
  let F : Sphere d → Bases d → ℝ := fun ψ U => pureBasisScore U ψ.val
  have hc : Continuous (Function.uncurry F) :=
    (continuous_pureBasisScore (d := d)).comp
      (f := fun p : Sphere d × Bases d => (p.2, p.1.val))
      (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
  have hi : Integrable (Function.uncurry F) ((gaussianSphere d).prod (basisLaw d)) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he := integral_integral_swap hi
  unfold F at he
  simp_rw [pureBasisScore_shift, pureBasisScore_sphere] at he
  rw [pureBasisScore_shift x]
  simpa using he

end C1

