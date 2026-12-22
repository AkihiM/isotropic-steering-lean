import C1.TwoCopiesScore
import Mathlib.Analysis.Matrix.Normed

/-! Finite settings via a continuous partition of unity on the basis space. -/
noncomputable section
open MeasureTheory Filter
open scoped ComplexOrder Matrix.Norms.Elementwise
namespace C1.TwoCopies

/-- A finite probability rule approximating a family uniformly from below. -/
theorem finite_rule {X Y : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (f : X → Y → ℝ)
    (hf : Continuous (Function.uncurry f)) {ε : ℝ} (he : 0 < ε) :
    ∃ (s : Finset X) (p : X → ℝ), (∀ x, 0 ≤ p x) ∧ (∑ x ∈ s, p x) = 1 ∧
      ∀ y, (∫ x, f x y ∂μ) - ε ≤ ∑ x ∈ s, p x * f x y := by
  classical
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hf) ε he
  obtain ⟨s,_,hs,hc⟩ := finite_cover_balls_of_compact (X := X) isCompact_univ hδ
  let t := hs.toFinset
  let u (z x : X) := max 0 (δ - dist x z)
  let g (x : X) := ∑ z ∈ t, u z x
  have hnon (z x) : 0 ≤ u z x := le_max_left _ _
  have hpos (x) : 0 < g x := by
    obtain ⟨z,hz,hx⟩ := Set.mem_iUnion₂.mp (hc (Set.mem_univ x))
    have hm : z ∈ t := hs.mem_toFinset.mpr hz
    exact (lt_max_of_lt_right (sub_pos.mpr (Metric.mem_ball.mp hx))).trans_le
      (Finset.single_le_sum (f := fun i ↦ u i x) (fun i _ ↦ hnon i _) hm)
  let w (z x : X) := u z x / g x
  have hw (z x) : 0 ≤ w z x := div_nonneg (hnon z x) (hpos x).le
  have hw1 (x) : ∑ z ∈ t, w z x = 1 := by
    rw [show (∑ z ∈ t, w z x) = g x / g x by simp only [w,← Finset.sum_div,g]]
    exact div_self (hpos x).ne'
  have hcont (z) : Continuous (u z) := by unfold u; fun_prop
  have cg : Continuous g := continuous_finsetSum t fun z _ ↦ hcont z
  have hi (z) : Integrable (w z) μ :=
    ((hcont z).div cg (fun x ↦ (hpos x).ne')).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine ⟨t,fun z ↦ ∫ x, w z x ∂μ,fun z ↦ integral_nonneg (hw z),?_,?_⟩
  · rw [← integral_finsetSum t (fun z _ ↦ hi z)]
    simp [hw1]
  intro y
  have hy : Integrable (fun x ↦ f x y) μ :=
    (hf.comp (f := fun x ↦ (x,y)) (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hfi (z) : Integrable (fun x ↦ w z x * f z y) μ := (hi z).mul_const _
  calc
    _ = ∫ x, f x y - ε ∂μ := by rw [integral_sub hy (integrable_const _)]; simp
    _ ≤ ∫ x, ∑ z ∈ t, w z x * f z y ∂μ := by
      apply integral_mono (hy.sub (integrable_const _))
        (integrable_finsetSum t (fun z _ ↦ hfi z))
      intro x
      calc
        _ = ∑ z ∈ t, w z x * (f x y - ε) := by rw [← Finset.sum_mul, hw1, one_mul]; rfl
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro z _
          by_cases h : dist x z < δ
          · have hxy : dist (x,y) (z,y) < δ := by simpa [Prod.dist_eq, hδ] using h
            have hv : |f x y - f z y| < ε := by simpa [Real.dist_eq] using hu hxy
            exact mul_le_mul_of_nonneg_left (by linarith [(abs_lt.mp hv).2]) (hw z x)
          · have hz : w z x = 0 := by
              simp [w,u,max_eq_left (sub_nonpos.mpr (not_lt.mp h))]
            rw [hz,zero_mul,zero_mul]
    _ = _ := by
      rw [integral_finsetSum t (fun z _ ↦ hfi z)]
      simp_rw [integral_mul_const]

variable {q : ℕ} [NeZero q]
open Necessity

def Violates (R : Bipartite q) (b : ℝ) :=
  ∃ (s : Finset (Bases q)) (p : Bases q → ℝ), (∀ U, 0 ≤ p U) ∧ (∑ U ∈ s, p U) = 1 ∧
    ∀ A : Mat q, A.PosSemidef → tr A = 1 →
      b * (∑ U ∈ s, p U * score A U) < ∑ U ∈ s, p U * quantum R U

/-- A single rule suffices uniformly for all hidden pure states, and hence
(by spectral decomposition) for all hidden mixed states. -/
theorem finite_violation (R : Bipartite q) (b : ℝ) (hb : 0 ≤ b)
    (hgap : b * (H q / q) < ∫ U, quantum R U ∂basisLaw q) :
    Violates R b := by
  have := compact_gaussianSphere q
  have hB : BorelSpace (Bases q) := basesBorel q
  have hC : CompactSpace (Bases q) := inferInstance
  let ε := ((∫ U, quantum R U ∂basisLaw q) - b * (H q / q)) / 2
  have he : 0 < ε := half_pos (sub_pos.mpr hgap)
  let f (U : Bases q) (y : Sphere q) := quantum R U - b * score (proj y.val) U
  have hf : Continuous (Function.uncurry f) := by
    have hc : Continuous (fun p : Bases q × Sphere q ↦ pureBasisScore p.1 (star p.2.val)) :=
      continuous_pureBasisScore.comp
        (f := fun p : Bases q × Sphere q ↦ (p.1,star p.2.val))
        (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd).star)
    simp only [f,score_proj]
    exact ((continuous_quantum R).comp continuous_fst).sub (continuous_const.mul hc)
  obtain ⟨s,p,hp,hp1,hf'⟩ := @finite_rule (Bases q) (Sphere q) _ _ hB _ hC (compact_gaussianSphere q) (basisLaw q) _ f hf _ he
  let Q := ∑ U ∈ s, p U * quantum R U
  have hy (v : Vec q) (hv : mass v = 1) :
      b * (∑ U ∈ s, p U * score (proj v) U) ≤ Q - ε := by
    have h := hf' ⟨v,hv⟩
    have hi := integrable_score_const (proj_psd _) ((tr_proj _).trans hv)
    have hq : Integrable (quantum R) (basisLaw q) :=
      (continuous_quantum R).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    dsimp only [f] at h
    rw [integral_sub hq (hi.const_mul b), integral_const_mul,pure_score_mean _ hv] at h
    simp only [mul_sub,Finset.sum_sub_distrib] at h
    simp_rw [mul_left_comm (p _) b,← Finset.mul_sum] at h
    unfold Q ε at *
    linarith
  refine ⟨s,p,hp,hp1,fun A ha ht ↦ ?_⟩
  obtain ⟨v,w,hv,hw,heq⟩ := psd_decomp ha
  have hsum : ∑ i, w i = 1 := by
    rw [heq, tr_sum] at ht
    simpa only [tr_smul, tr_proj, hv, mul_one] using ht
  calc
    _ ≤ b * ∑ U ∈ s, p U * (∑ i, w i * score (proj (v i)) U) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun U _ ↦
        mul_le_mul_of_nonneg_left ?_ (hp U)) hb
      rw [score, Finset.sup'_le_iff]
      intro i _
      rw [heq, quad_sum]
      exact Finset.sum_le_sum fun j _ ↦ by
        rw [quad_smul]
        exact mul_le_mul_of_nonneg_left (le_score _ _ _) (hw j)
    _ = ∑ i, w i * (b * ∑ U ∈ s, p U * score (proj (v i)) U) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun U _ ↦ by ring
    _ ≤ ∑ i, w i * (Q - ε) := Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (hy _ (hv i)) (hw i)
    _ < Q := by rw [← Finset.sum_mul,hsum,one_mul]; exact sub_lt_self _ he

/-- Arbitrarily large ratios with a finite weighted set of joint projective
settings, in every sufficiently large dimension. -/
theorem unbounded_finite_violation (b : ℝ) (hb : 0 ≤ b) :
    ∀ᶠ d : ℕ in atTop, ∀ [NeZero d], Violates (square (critical d)) b := by
  filter_upwards [ratio_unbounded.eventually (eventually_gt_atTop b)] with d hd
  intro _
  have hpos : 0 < (d ^ 2 : ℕ) := pow_pos (NeZero.pos _) _
  rw [← critical_violation] at hd
  exact finite_violation _ b hb ((lt_div_iff₀ (div_pos (H_pos hpos)
    (Nat.cast_pos.mpr hpos))).mp hd)

end C1.TwoCopies
