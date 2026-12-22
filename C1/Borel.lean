import C1.BorelFinite

/-!
# Passing from finite outcomes to arbitrary standard Borel outcomes

Use finite-coordinate tests in Cantor space. They are continuous, so every
finite list of moment conditions cuts out a closed set of joint laws. A
single law meets all conditions by compactness. The cylinder uniqueness
theorem then gives equality for all events. Finally disintegrate and compose
with a measurable left inverse of the embedding. The latter is defined even
off the image, avoiding any need for a common exceptional set across settings.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace C1

variable {Ω ι Y : Type*} [MeasurableSpace Ω] [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  [MeasurableSpace Y] {μ : Measure Ω} [IsProbabilityMeasure μ]

namespace Borel

abbrev Bits := ℕ → Bool

/-- A finite kernel with the right singleton moments has them on every event. -/
theorem finite_events {n : ℕ} {h : Y → Fin n} (hh : Measurable h)
    {f : Ω → ℝ} (hf : Continuous f) {ν : Measure Y} [IsFiniteMeasure ν]
    (κ : Kernel Ω (Fin n)) [IsMarkovKernel κ]
    (hsing : ∀ i, (∫ ω, (κ ω).real {i} * f ω ∂μ) = ν.real (h ⁻¹' {i}))
    (s : Set (Fin n)) :
    (∫ ω, (κ ω).real s * f ω ∂μ) = ν.real (h ⁻¹' s) := by
  classical
  let t := s.toFinset
  have he : (t : Set (Fin n)) = s := Set.coe_toFinset _
  have hi (i : Fin n) : Integrable (fun ω ↦ (κ ω).real {i} * f ω) μ := by
    apply integrable_weight (p := fun i ω ↦ (κ ω).real {i}) _ _ _ hf i
    · exact fun k ↦ (κ.measurable_coe (measurableSet_singleton k)).ennreal_toReal
    · exact fun _ _ ↦ measureReal_nonneg
    · intro ω
      simp
  rw [← he, ← sum_measureReal_preimage_singleton t
    (fun i _ ↦ hh (measurableSet_singleton i))]
  simp_rw [← hsing]
  rw [← integral_finsetSum _ (fun i _ ↦ hi i)]
  apply integral_congr_ae
  refine ae_of_all _ fun ω ↦ ?_
  simp only [← Finset.sum_mul, sum_measureReal_singleton]

theorem finite_law {I : Finset ℕ} {e : Y → Bits} (he : Measurable e)
    {f : ι → Ω → ℝ} (hf : ∀ j, Continuous (f j))
    {ν : ι → Measure Y} [∀ j, IsFiniteMeasure (ν j)]
    (hfin : ∀ (n : ℕ) (h : Y → Fin n), Measurable h →
      (fun i j ↦ (ν j).real (h ⁻¹' {i})) ∈ responseSet μ n f) :
    ∃ ρ : ProbabilityMeasure (Ω × Bits), ρ.map Prod.fst = μ.toProbabilityMeasure ∧
      ∀ (s : Set (I → Bool)) j, moment (f j) (cylinder I s) ρ =
        (ν j).real (e ⁻¹' cylinder I s) := by
  let n := Fintype.card (I → Bool)
  let code : (I → Bool) ≃ Fin n := Fintype.equivFin _
  let h (y : Y) := code (I.restrict (e y))
  have hh : Measurable h :=
    (measurable_of_finite code).comp ((Finset.measurable_restrict I).comp he)
  let dec (i : Fin n) (k : ℕ) := if hk : k ∈ I then code.symm i ⟨k,hk⟩ else false
  have hdec : Measurable dec := measurable_of_finite _
  have hkeep (y : Y) : I.restrict (dec (h y)) = I.restrict (e y) := by
    funext k
    simp [Finset.restrict_def, dec, h, k.property]
  obtain ⟨p,hp,hp0,hp1,hpa⟩ := hfin n h hh
  obtain ⟨κ,hκ,hk⟩ := asKernel hp hp0 hp1
  haveI := Kernel.IsMarkovKernel.map κ hdec
  refine ⟨(μ ⊗ₘ κ.map dec).toProbabilityMeasure, ?_, ?_⟩
  · apply Subtype.ext
    exact Measure.fst_compProd _ _
  · intro s j
    have hs : MeasurableSet (cylinder I s : Set Bits) :=
      (show MeasurableSet s from (to_countable s).measurableSet).cylinder
    have heq : h ⁻¹' (dec ⁻¹' cylinder I s) = e ⁻¹' cylinder I s := by
      ext y
      simp only [mem_preimage, mem_cylinder, hkeep]
    rw [moment_kernel (hf j) hs, ← heq]
    simp only [measureReal_def, Kernel.map_apply' _ hdec _ hs]
    apply finite_events hh (hf j) κ
    intro i
    simp_rw [hk, hpa]

/-- Compactness of joint laws realizes all finite-dimensional distributions at once. -/
theorem joint_law {e : Y → Bits} (he : Measurable e)
    {f : ι → Ω → ℝ} (hf : ∀ j, Continuous (f j))
    {ν : ι → Measure Y} [∀ j, IsFiniteMeasure (ν j)]
    (hfin : ∀ (n : ℕ) (h : Y → Fin n), Measurable h →
      (fun i j ↦ (ν j).real (h ⁻¹' {i})) ∈ responseSet μ n f) :
    ∃ ρ : ProbabilityMeasure (Ω × Bits), ρ.map Prod.fst = μ.toProbabilityMeasure ∧
      ∀ s ∈ measurableCylinders (fun _ : ℕ ↦ Bool), ∀ j,
        moment (f j) s ρ = (ν j).real (e ⁻¹' s) := by
  let K (I : Finset ℕ) := {ρ : ProbabilityMeasure (Ω × Bits) |
    ρ.map Prod.fst = μ.toProbabilityMeasure ∧
      ∀ (s : Set (I → Bool)) j, moment (f j) (cylinder I s) ρ =
        (ν j).real (e ⁻¹' cylinder I s)}
  have hd : Antitone K := by
    intro I J hIJ ρ hρ
    refine ⟨hρ.1, fun s j ↦ ?_⟩
    have heq : (cylinder I s : Set Bits) = cylinder J (Finset.restrict₂ hIJ ⁻¹' s) := by
      unfold cylinder
      rw [← preimage_comp, Finset.restrict₂_comp_restrict]
    rw [heq]
    exact hρ.2 _ _
  have hc (I) : IsClosed (K I) := by
    simp only [K, setOf_and, setOf_forall]
    refine IsClosed.inter
      (isClosed_eq (ProbabilityMeasure.continuous_map continuous_fst) continuous_const) ?_
    exact isClosed_iInter fun s ↦ isClosed_iInter fun j ↦
      isClosed_eq (continuous_moment (hf j)
        ((isClopen_discrete s).preimage (Finset.continuous_restrict I))) continuous_const
  have hne (I) : (K I).Nonempty := finite_law (I := I) he hf hfin
  obtain ⟨ρ,hρ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K
    (fun I J ↦ ⟨I ∪ J,hd Finset.subset_union_left,hd Finset.subset_union_right⟩)
    hne (fun I ↦ (hc I).isCompact) hc
  have hall := mem_iInter.mp hρ
  refine ⟨ρ,(hall ∅).1,?_⟩
  intro s hs j
  obtain ⟨I,t,_,rfl⟩ := (mem_measurableCylinders _).mp hs
  exact (hall I).2 t j

/-- The weighted marginal is a measure, so equality on cylinders suffices. -/
theorem extend_moment {e : Y → Bits} (he : Measurable e)
    {f : Ω → ℝ} (hf : Continuous f) (hpos : ∀ ω, 0 ≤ f ω)
    {ν : Measure Y} [IsFiniteMeasure ν] {ρ : ProbabilityMeasure (Ω × Bits)}
    (hc : ∀ s ∈ measurableCylinders (fun _ : ℕ ↦ Bool),
      moment f s ρ = ν.real (e ⁻¹' s)) (s : Set Bits) (hs : MeasurableSet s) :
    moment f s ρ = ν.real (e ⁻¹' s) := by
  let ξ := (ρ.toMeasure.withDensity (fun z ↦ ENNReal.ofReal (f z.1))).map Prod.snd
  have hξ (t : Set Bits) (ht : MeasurableSet t) :
      ξ t = ENNReal.ofReal (moment f t ρ) := by
    have hi : Integrable (fun z : Ω × Bits ↦ f z.1) ρ.toMeasure :=
      (hf.comp continuous_fst).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    unfold ξ moment
    rw [Measure.map_apply measurable_snd ht, withDensity_apply _ (measurable_snd ht),
      integral_indicator (measurable_snd ht), ofReal_integral_eq_lintegral_ofReal
        hi.integrableOn (ae_of_all _ fun z ↦ hpos z.1)]
  have heq (t) (ht : t ∈ measurableCylinders (fun _ : ℕ ↦ Bool)) :
      ν.map e t = ξ t := by
    have ht' := MeasurableSet.of_mem_measurableCylinders ht
    rw [Measure.map_apply he ht', hξ t ht', hc t ht, ofReal_measureReal]
  have hall : ν.map e = ξ :=
    ext_of_generate_finite _ generateFrom_measurableCylinders.symm
      isPiSystem_measurableCylinders heq (heq _ (univ_mem_measurableCylinders _))
  have hn : 0 ≤ moment f s ρ := by
    unfold moment
    exact integral_nonneg (indicator_nonneg fun z _ ↦ hpos z.1)
  unfold Measure.real
  rw [← Measure.map_apply he hs, hall, hξ _ hs, ENNReal.toReal_ofReal hn]

end Borel
open Borel

/-- Finite postprocessings of one parent imply a single Markov response for
each standard Borel measurement. There is no measurability across settings. -/
theorem borel_lift [StandardBorelSpace Y] [Nonempty Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : ι → Ω → ℝ) (hf : ∀ j, Continuous (f j)) (hpos : ∀ j ω, 0 ≤ f j ω)
    (ν : ι → Measure Y) [∀ j, IsFiniteMeasure (ν j)]
    (hfin : ∀ (n : ℕ) (h : Y → Fin n), Measurable h →
      ∃ p : Fin n → Ω → ℝ, (∀ i, Measurable (p i)) ∧ (∀ i ω, 0 ≤ p i ω) ∧
        (∀ ω, ∑ i, p i ω = 1) ∧ ∀ i j, (∫ ω, p i ω * f j ω ∂μ) = (ν j).real (h ⁻¹' {i})) :
    ∃ κ : Kernel Ω Y, IsMarkovKernel κ ∧ ∀ s, MeasurableSet s → ∀ j,
      (∫ ω, (κ ω).real s * f j ω ∂μ) = (ν j).real s := by
  obtain ⟨e,he,hinj⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated Y
  have emb := he.measurableEmbedding hinj
  obtain ⟨ρ,hρ,hc⟩ := joint_law (μ := μ) (ν := ν) he hf hfin
  refine ⟨ρ.toMeasure.condKernel.map emb.invFun,
    Kernel.IsMarkovKernel.map _ emb.measurable_invFun, ?_⟩
  intro s hs j
  have ht := emb.measurable_invFun hs
  have heq : e ⁻¹' (emb.invFun ⁻¹' s) = s := by
    rw [← preimage_comp, emb.leftInverse_invFun.id, preimage_id]
  have hres := extend_moment (ν := ν j) (ρ := ρ) he (hf j) (hpos j)
    (fun t h ↦ hc t h j) _ ht
  rw [heq, moment_cond (hf j) ht hρ] at hres
  simpa only [measureReal_def, Kernel.map_apply' _ emb.measurable_invFun _ hs] using hres

end C1

