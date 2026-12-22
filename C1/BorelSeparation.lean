import C1.BorelFinite
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Duality for finite postprocessing

One deterministic measurable optimizer suffices for each support direction.
Compactness permits an arbitrary family of tests, by imposing finitely many
at a time.
-/

noncomputable section

open MeasureTheory Set
namespace C1

variable {Ω ι : Type*} [MeasurableSpace Ω] [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} [NeZero n]

namespace Borel

theorem optimizer (u : Fin n → Ω → ℝ) (hu : ∀ i, Continuous (u i)) :
    ∃ p : Fin n → Ω → ℝ, (∀ i, Measurable (p i)) ∧ (∀ i ω, 0 ≤ p i ω) ∧
      (∀ ω, ∑ i, p i ω = 1) ∧
      ∀ ω, ∑ i, p i ω * u i ω = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ u i ω) := by
  classical
  let M (ω : Ω) := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ u i ω)
  have hM : Continuous M :=
    Continuous.finset_sup'_apply Finset.univ_nonempty (fun i _ ↦ hu i)
  let v (k : ℕ) : Fin n := if h : k < n then ⟨k,h⟩ else 0
  have hex (ω) : ∃ k : ℕ, M ω = u (v k) ω := by
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ u i ω)
    exact ⟨i.val, by simpa only [v, dif_pos i.isLt] using hi⟩
  let k (ω : Ω) := v (Nat.find (hex ω))
  have hk : Measurable k :=
    (measurable_from_nat (f := v)).comp (measurable_find hex
      (fun i ↦ measurableSet_eq_fun hM.measurable (hu (v i)).measurable))
  refine ⟨fun i ω ↦ if k ω = i then 1 else 0, ?_, ?_, ?_, ?_⟩
  · exact fun i ↦ Measurable.ite (measurableSet_eq_fun hk measurable_const)
      measurable_const measurable_const
  · intro i ω
    dsimp only
    split <;> simp
  · intro ω
    simp
  · intro ω
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact (Nat.find_spec (hex ω)).symm

theorem sum_pairing [Fintype ι] (g : (Fin n → ι → ℝ) →L[ℝ] ℝ) :
    ∃ c : Fin n → ι → ℝ, ∀ x, (∑ i, ∑ j, c i j * x i j) = g x := by
  classical
  let E (i : Fin n) (j : ι) : Fin n → ι → ℝ :=
    fun k l ↦ if k = i then if l = j then 1 else 0 else 0
  refine ⟨fun i j ↦ g (E i j), fun x ↦ ?_⟩
  have hx : ∑ i, ∑ j, x i j • E i j = x := by
    funext i j
    simp [E, Finset.sum_apply, mul_ite]
  calc
    _ = g (∑ i, ∑ j, x i j • E i j) := by simp [map_sum, mul_comm]
    _ = g x := congrArg g hx

theorem pairing [Fintype ι] (f : ι → Ω → ℝ) (hf : ∀ j, Continuous (f j))
    {p : Fin n → Ω → ℝ} (hp : ∀ i, Measurable (p i))
    (hp0 : ∀ i ω, 0 ≤ p i ω) (hp1 : ∀ ω, ∑ i, p i ω = 1)
    (c : Fin n → ι → ℝ) :
    (∑ i, ∑ j, c i j * ∫ ω, p i ω * f j ω ∂μ) =
      ∫ ω, ∑ i, p i ω * (∑ j, c i j * f j ω) ∂μ := by
  have hi (i) (j) : Integrable (fun ω ↦ c i j * (p i ω * f j ω)) μ :=
    (integrable_weight hp hp0 hp1 (hf j) i).const_mul _
  simp_rw [← integral_const_mul]
  calc
    _ = ∫ ω, ∑ i, ∑ j, c i j * (p i ω * f j ω) ∂μ := by
      rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hi i j))]
      simp_rw [integral_finsetSum _ (fun j _ ↦ hi _ j)]
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ω ↦ Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ mul_left_comm _ _ _

end Borel
open Borel

/-- Hahn–Banach separation, in a finite-dimensional space of arrays. -/
theorem mem_responseSet_of_support [Fintype ι] {f : ι → Ω → ℝ}
    (hf : ∀ j, Continuous (f j)) {a : Fin n → ι → ℝ}
    (h : ∀ c : Fin n → ι → ℝ, (∑ i, ∑ j, c i j * a i j) ≤
      ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j, c i j * f j ω) ∂μ) :
    a ∈ responseSet μ n f := by
  by_contra hnot
  obtain ⟨g,b,hb,hga⟩ := geometric_hahn_banach_closed_point (responseSet_convex μ n f hf)
    (responseSet_compact μ n f hf).isClosed hnot
  obtain ⟨c,hc⟩ := sum_pairing g
  let u (i : Fin n) (ω : Ω) := ∑ j, c i j * f j ω
  have hu (i) : Continuous (u i) :=
    continuous_finsetSum _ (fun j _ ↦ continuous_const.mul (hf j))
  obtain ⟨p,hp,hp0,hp1,hopt⟩ := optimizer u hu
  let x (i : Fin n) (j : ι) := ∫ ω, p i ω * f j ω ∂μ
  have hx : x ∈ responseSet μ n f := ⟨p,hp,hp0,hp1,fun _ _ ↦ rfl⟩
  have hle : g a ≤ g x := by
    rw [← hc, ← hc]
    unfold x
    rw [pairing f hf hp hp0 hp1]
    have he : (fun ω ↦ ∑ i, p i ω * u i ω) =
        (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ u i ω)) := funext hopt
    exact (h c).trans_eq (congrArg (fun w : Ω → ℝ ↦ ∫ ω, w ω ∂μ) he.symm)
  exact (hb x hx).not_ge (hga.le.trans hle)

/-- The finite test criterion holds for arbitrary test families. -/
theorem mem_responseSet_of_finite_support {f : ι → Ω → ℝ}
    (hf : ∀ j, Continuous (f j)) {a : Fin n → ι → ℝ}
    (h : ∀ (s : Finset ι) (c : Fin n → s → ℝ), (∑ i, ∑ j : s, c i j * a i j) ≤
      ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j : s, c i j * f j ω) ∂μ) :
    a ∈ responseSet μ n f := by
  classical
  let E (s : Finset ι) := {x : Fin n → ι → ℝ | ∀ i, ∀ j ∈ s, x i j = a i j}
  let K (s : Finset ι) := responseSet μ n f ∩ E s
  have hd : Antitone K :=
    fun _ _ hst _ hx ↦ ⟨hx.1,fun i j hj ↦ hx.2 i j (hst hj)⟩
  have hc (s) : IsCompact (K s) := by
    apply (responseSet_compact μ n f hf).inter_right
    simp only [E, setOf_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_eq ((continuous_apply j).comp (continuous_apply i)) continuous_const
  have hne (s) : (K s).Nonempty := by
    have hm : (fun i (j : s) ↦ a i j) ∈ responseSet μ n (fun j : s ↦ f j) :=
      mem_responseSet_of_support (μ := μ) (a := fun i (j : s) ↦ a i j)
        (f := fun j : s ↦ f j) (fun j ↦ hf j) (h s)
    obtain ⟨p,hp,hp0,hp1,hpa⟩ := hm
    exact ⟨fun i j ↦ ∫ ω, p i ω * f j ω ∂μ, ⟨p,hp,hp0,hp1,fun _ _ ↦ rfl⟩,
      fun i j hj ↦ hpa i ⟨j,hj⟩⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K
    (fun I J ↦ ⟨I ∪ J,hd Finset.subset_union_left,hd Finset.subset_union_right⟩)
    hne hc (fun I ↦ (hc I).isClosed)
  have he : x = a := funext fun i ↦ funext fun j ↦
    (mem_iInter.mp hx {j}).2 i j (Finset.mem_singleton_self _)
  exact he ▸ (mem_iInter.mp hx ∅).1

end C1

