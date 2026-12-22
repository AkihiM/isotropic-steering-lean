import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.Probability.Kernel.Disintegration.Integral
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
Finite and standard Borel classical responses. All moments are ordinary real
integrals. The test family can even be infinite.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace C1

variable {Ω ι Y : Type*} [MeasurableSpace Ω]

/-- The arrays of moments achievable with a finite stochastic postprocessing. -/
def responseSet (μ : Measure Ω) (n : ℕ) (f : ι → Ω → ℝ) : Set (Fin n → ι → ℝ) :=
  {a | ∃ p : Fin n → Ω → ℝ, (∀ i, Measurable (p i)) ∧ (∀ i ω, 0 ≤ p i ω) ∧
    (∀ ω, ∑ i, p i ω = 1) ∧ ∀ i j, (∫ ω, p i ω * f j ω ∂μ) = a i j}

namespace Borel

variable {n : ℕ}

theorem asKernel {p : Fin n → Ω → ℝ} (hp : ∀ i, Measurable (p i))
    (hp0 : ∀ i ω, 0 ≤ p i ω) (hp1 : ∀ ω, ∑ i, p i ω = 1) :
    ∃ κ : Kernel Ω (Fin n), IsMarkovKernel κ ∧ ∀ i ω, (κ ω).real {i} = p i ω := by
  have hsum (ω : Ω) : ∑ i, ENNReal.ofReal (p i ω) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp0 i ω), hp1, ENNReal.ofReal_one]
  let q (ω : Ω) := PMF.ofFintype (fun i ↦ ENNReal.ofReal (p i ω)) (hsum ω)
  have hm : Measurable (fun ω ↦ (q ω).toMeasure) := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp only [PMF.toMeasure_apply _ hs]
    refine Measurable.tsum fun i ↦ ?_
    by_cases h : i ∈ s
    · simp only [indicator_of_mem h]
      exact (hp i).ennreal_ofReal
    · simp only [indicator_of_notMem h]
      exact measurable_const
  refine ⟨⟨_, hm⟩, ⟨fun ω ↦ inferInstanceAs (IsProbabilityMeasure (q ω).toMeasure)⟩, ?_⟩
  intro i ω
  change ((q ω).toMeasure {i}).toReal = _
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i)]
  exact ENNReal.toReal_ofReal (hp0 i ω)

variable [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem integrable_weight {p : Fin n → Ω → ℝ} (hp : ∀ i, Measurable (p i))
    (hp0 : ∀ i ω, 0 ≤ p i ω) (hp1 : ∀ ω, ∑ i, p i ω = 1)
    {f : Ω → ℝ} (hf : Continuous f) (i : Fin n) :
    Integrable (fun ω ↦ p i ω * f ω) μ := by
  apply (hf.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)).mono
    ((hp i).mul hf.measurable).aestronglyMeasurable
  refine ae_of_all _ fun ω ↦ ?_
  rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hp0 i ω)]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  exact (Finset.single_le_sum (f := fun j ↦ p j ω) (fun j _ ↦ hp0 j ω)
    (Finset.mem_univ i)).trans_eq (hp1 ω)

variable [MeasurableSpace Y] [TopologicalSpace Y] [CompactSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] [T2Space Y]

/-- Test one event in the outcome by a continuous score on the parent space. -/
def moment (f : Ω → ℝ) (s : Set Y) (ρ : ProbabilityMeasure (Ω × Y)) : ℝ :=
  ∫ z, (Prod.snd ⁻¹' s).indicator (fun x ↦ f x.1) z ∂ρ.toMeasure

theorem continuous_moment {f : Ω → ℝ} (hf : Continuous f) {s : Set Y} (hs : IsClopen s) :
    Continuous (moment f s) := by
  apply ProbabilityMeasure.continuous_integral_of_continuous_of_compactSpace
  exact (hs.preimage continuous_snd).continuous_indicator (hf.comp continuous_fst)

theorem moment_kernel {f : Ω → ℝ} (hf : Continuous f) {s : Set Y} (hs : MeasurableSet s)
    (κ : Kernel Ω Y) [IsMarkovKernel κ] :
    moment f s (μ ⊗ₘ κ).toProbabilityMeasure = ∫ ω, (κ ω).real s * f ω ∂μ := by
  have hint : Integrable (fun z : Ω × Y ↦ f z.1) (μ ⊗ₘ κ) :=
    (hf.comp continuous_fst).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold moment
  change (∫ z, _ ∂(μ ⊗ₘ κ)) = _
  rw [Measure.integral_compProd (hint.indicator (measurable_snd hs))]
  apply integral_congr_ae
  refine ae_of_all _ fun ω ↦ ?_
  change (∫ y, s.indicator (fun _ ↦ f ω) y ∂κ ω) = _
  rw [integral_indicator hs, setIntegral_const, smul_eq_mul]

theorem moment_cond [StandardBorelSpace Y] [Nonempty Y] {f : Ω → ℝ} (hf : Continuous f)
    {s : Set Y} (hs : MeasurableSet s) {ρ : ProbabilityMeasure (Ω × Y)}
    (hρ : ρ.map Prod.fst = μ.toProbabilityMeasure) :
    moment f s ρ = ∫ ω, (ρ.toMeasure.condKernel ω).real s * f ω ∂μ := by
  rw [← moment_kernel hf hs]
  have he : ρ.toMeasure.fst = μ := congrArg ProbabilityMeasure.toMeasure hρ
  congr 1
  apply Subtype.ext
  change ρ.toMeasure = μ ⊗ₘ ρ.toMeasure.condKernel
  rw [← he, Measure.disintegrate]

end Borel
open Borel

variable [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]

/-- Compactness follows by disintegrating joint laws with fixed first marginal. -/
theorem responseSet_compact (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) [NeZero n]
    (f : ι → Ω → ℝ) (hf : ∀ j, Continuous (f j)) : IsCompact (responseSet μ n f) := by
  let K := {ρ : ProbabilityMeasure (Ω × Fin n) | ρ.map Prod.fst = μ.toProbabilityMeasure}
  let F (ρ : ProbabilityMeasure (Ω × Fin n)) (i : Fin n) (j : ι) := moment (f j) {i} ρ
  have hc : IsCompact K :=
    (isClosed_eq (ProbabilityMeasure.continuous_map continuous_fst) continuous_const).isCompact
  have hF : Continuous F :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_moment (hf j) (isClopen_discrete _)
  suffices responseSet μ n f = F '' K by rw [this]; exact hc.image hF
  ext a
  constructor
  · rintro ⟨p,hp,hp0,hp1,hpa⟩
    obtain ⟨κ, hκ, he⟩ := asKernel hp hp0 hp1
    refine ⟨(μ ⊗ₘ κ).toProbabilityMeasure, ?_, ?_⟩
    · apply Subtype.ext
      exact Measure.fst_compProd μ κ
    · funext i j
      unfold F
      rw [moment_kernel (hf j) (measurableSet_singleton _)]
      simp_rw [he, hpa]
  · rintro ⟨ρ,hρ,rfl⟩
    refine ⟨fun i ω ↦ (ρ.toMeasure.condKernel ω).real {i}, ?_, ?_, ?_, ?_⟩
    · exact fun i ↦ (ρ.toMeasure.condKernel.measurable_coe (measurableSet_singleton i)).ennreal_toReal
    · exact fun _ _ ↦ measureReal_nonneg
    · intro ω
      simp
    · exact fun i j ↦ (moment_cond (hf j) (measurableSet_singleton _) hρ).symm

theorem responseSet_convex (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ)
    (f : ι → Ω → ℝ) (hf : ∀ j, Continuous (f j)) : Convex ℝ (responseSet μ n f) := by
  rintro x ⟨p,hp,hp0,hp1,hpx⟩ y ⟨q,hq,hq0,hq1,hqy⟩ a b ha hb hab
  refine ⟨fun i ω ↦ a * p i ω + b * q i ω, ?_, ?_, ?_, ?_⟩
  · exact fun i ↦ (measurable_const.mul (hp i)).add (measurable_const.mul (hq i))
  · exact fun i ω ↦ add_nonneg (mul_nonneg ha (hp0 i ω)) (mul_nonneg hb (hq0 i ω))
  · intro ω
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp1, hq1, mul_one, mul_one, hab]
  · intro i j
    have hi := integrable_weight (μ := μ) hp hp0 hp1 (hf j) i
    have hj := integrable_weight (μ := μ) hq hq0 hq1 (hf j) i
    simp only [add_mul, mul_assoc]
    rw [integral_add (hi.const_mul a) (hj.const_mul b), integral_const_mul,
      integral_const_mul, hpx, hqy]
    rfl

end C1

