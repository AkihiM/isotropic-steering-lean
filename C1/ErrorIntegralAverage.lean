import C1.ErrorIntegralRest

/-! Passage from the two planar annuli to the two boundary circles. -/
noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology
namespace C1.ErrorIntegral

lemma weight_nonneg (p : ℝ × ℝ) : 0 ≤ weight p :=
  div_nonneg (mollifier_nonneg _) (by positivity)

lemma average_one : average (fun _ => 1) = 1 := by
  rw [average_angle (continuous_const (y := (1:ℝ)))]
  simp [show π - -π = 2*π by ring, Real.pi_pos.le, Real.pi_pos.ne']

lemma average_bound {f : ℝ × ℝ → ℝ} {B : ℝ}
    (h : ∀ p ∈ box, |f p| ≤ B) : |average f| ≤ B := by
  have hw := weight_cont.continuousOn.integrableOn_compact (μ := volume) box_compact
  have hn : (∫ p in box, weight p) = 1 := by simpa [average] using average_one
  unfold average
  refine abs_integral_le_integral_abs.trans ((setIntegral_mono_of_nonneg
    (fun _ _ => abs_nonneg _) (fun p hp => ?_) (hw.mul_const B)).trans_eq ?_)
  · rw [abs_mul, abs_of_nonneg (weight_nonneg p)]
    exact mul_le_mul_of_nonneg_left (h p hp) (weight_nonneg p)
  · rw [integral_mul_const, hn, one_mul]

lemma average_limit {f : ℕ → ℝ × ℝ → ℝ} {g : ℝ × ℝ → ℝ} {B : ℝ}
    (hf : ∀ k, Continuous (f k)) (hb : ∀ k p, p ∈ box → |f k p| ≤ B)
    (hl : ∀ p ∈ box, Tendsto (fun k => f k p) atTop (𝓝 (g p))) :
    Tendsto (fun k => average (f k)) atTop (𝓝 (average g)) := by
  unfold average
  apply tendsto_integral_of_dominated_convergence (fun p => weight p * B)
  · exact fun k => (weight_cont.mul (hf k)).aestronglyMeasurable
  · exact (weight_cont.continuousOn.integrableOn_compact box_compact).mul_const B
  · intro k
    filter_upwards [ae_restrict_mem box_meas] with p hp
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weight_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hb k p hp) (weight_nonneg p)
  filter_upwards [ae_restrict_mem box_meas] with p hp
  exact (hl p hp).const_mul _

lemma average_cont {Y : Type} [MetricSpace Y] [ProperSpace Y] {f : Y → ℝ × ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous (fun p => average (f p)) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨B,hB⟩ := ((isCompact_closedBall p 1).prod box_compact).exists_bound_of_continuousOn
    hf.continuousOn
  apply continuousAt_of_dominated (bound := fun q => weight q * B)
  · exact .of_forall fun p => (weight_cont.mul (hf.comp
      (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  · filter_upwards [Metric.closedBall_mem_nhds p (by norm_num : (0:ℝ)<1)] with r hr
    filter_upwards [ae_restrict_mem box_meas] with q hq
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg q)]
    exact mul_le_mul_of_nonneg_left (hB (r,q) ⟨hr,hq⟩) (weight_nonneg q)
  · exact (weight_cont.continuousOn.integrableOn_compact box_compact).mul_const B
  exact .of_forall fun q => (continuous_const.mul
    (hf.comp (continuous_id.prodMk continuous_const))).continuousAt

lemma ringPoint_limit (x : ℝ) (p : ℝ × ℝ) :
    Tendsto (fun k => ringPoint x k p) atTop (𝓝 (circle x p.2)) := by
  have he : Tendsto (fun k => x + width k * p.1) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add (width_limit.mul_const p.1)
  exact ((show Continuous (fun a => circle a p.2) by unfold circle; fun_prop).tendsto x).comp he

lemma ringPoint_le (x : ℝ) {p : ℝ × ℝ} (hp : p ∈ box) (k : ℕ) :
    ‖ringPoint x k p‖ ≤ √(x+1) := by
  rw [ringPoint, circle_norm]
  exact sqrt_le_sqrt (add_le_add le_rfl
    ((mul_le_of_le_one_right (width_pos k).le hp.1.2).trans (width_le k)))

end C1.ErrorIntegral

namespace C1.Frame
open ErrorIntegral
variable {d n : ℕ} (F : Frame d n) (S : Finset (Fin n))

lemma pairWeight_cont (i j : Fin n) (t : ℝ) :
    Continuous (fun p : ℂ × ℂ => F.pairWeight i j t p.1 p.2) := by
  unfold pairWeight ErrorIntegral.joint pairing
  fun_prop

lemma sectionMean_cont (T : Test) (i j : Fin n) (t : ℝ) :
    Continuous (fun p : ℂ × ℂ => F.sectionMean T S i j t p.1 p.2) :=
  (F.pairWeight_cont i j t).mul (F.restMean_cont S T i j t)

lemma uncurry_fix {U : ℂ → ℂ → ℝ} (hu : Continuous (Function.uncurry U)) (z : ℂ) :
    Continuous (U z) := by
  exact hu.comp (show Continuous (fun w : ℂ => (z,w)) by fun_prop)

lemma uncurry_shift {U : ℂ → ℂ → ℝ} (hu : Continuous (Function.uncurry U)) (x : ℝ) (k : ℕ) :
    Continuous (fun z => average (fun q => U z (ringPoint x k q))) := by
  apply average_cont
  exact hu.comp (show Continuous (fun q : ℂ × ℝ × ℝ => (q.1,ringPoint x k q.2)) by fun_prop)

theorem pair_average {x : ℝ} (hx : 0 < x) (k : ℕ) {i j : Fin n}
    (h : F.correlation i j < 1) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    F.smoothPair (shell x k) S i j t = average fun p => average fun q =>
      F.sectionMean (shell x k) S i j t (ringPoint x k p) (ringPoint x k q) := by
  let U := F.sectionMean (shell x k) S i j t
  have hu : Continuous (Function.uncurry U) := F.sectionMean_cont S _ _ _ _
  have hu' (z) : Continuous (U z) := uncurry_fix hu z
  have ha : Continuous (fun z => average (fun q => U z (ringPoint x k q))) :=
    uncurry_shift hu x k
  rw [F.pair_area x k S h ht]
  change shellAverage x k (fun z => shellAverage x k (U z)) = _
  simp_rw [fun z => shell_average hx k (hu' z)]
  exact shell_average hx k ha

def capPair (x : ℝ) (i j : Fin n) := (1 / (1-F.corr i j ^ 2)) * (x+1)

lemma sectionBound {x : ℝ} (hx : 0 < x) (k : ℕ) {i j : Fin n}
    (h : F.correlation i j < 1) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1)
    (p q : ℝ × ℝ) (hp : p ∈ box) (hq : q ∈ box) :
    |F.sectionMean (shell x k) S i j t (ringPoint x k p) (ringPoint x k q)| ≤
      F.capPair x i j := by
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
  have hv : 0 < 1-F.corr i j ^ 2 := by
    rw [F.corr_eq]
    unfold correlation at h
    nlinarith [norm_nonneg (star (F.v i) ⬝ᵥ F.v j)]
  have hr : ‖star (F.v j) ⬝ᵥ F.v i‖ ≤ 1 := by
    rw [reverse_inner, Complex.norm_conj]
    exact h.le
  rw [sectionMean, abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) (F.restMean_bound _ _ _ _ _ _ _)).trans ?_
  rw [pairWeight, abs_mul]
  refine mul_le_mul ((joint_le _ _ _ (F.mixGap_pos h ht')).trans
    (one_div_le_one_div_of_le hv (F.mixGap_lower h ht'))) ?_ (abs_nonneg _) (by positivity)
  refine (abs_pairing _ _).trans ?_
  rw [norm_mul]
  refine (mul_le_mul (ringPoint_le x hq k)
    ((mul_le_of_le_one_left (norm_nonneg _) hr).trans (ringPoint_le x hp k))
      (by positivity) (sqrt_nonneg _)).trans_eq ?_
  rw [← sq, Real.sq_sqrt (by positivity)]

lemma smoothPair_bound {x : ℝ} (hx : 0 < x) (k : ℕ) {i j : Fin n}
    (h : F.correlation i j < 1) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    |F.smoothPair (shell x k) S i j t| ≤ F.capPair x i j := by
  rw [F.pair_average S hx k h ht]
  exact average_bound fun p hp => average_bound fun q hq => F.sectionBound S hx k h ht p q hp hq

def circlePair (i j : Fin n) (x t : ℝ) (θ η : ℝ) :=
  F.pairWeight i j t (circle x θ) (circle x η) *
    F.rest S i j x t (circle x θ) (circle x η)

def boundaryPair (i j : Fin n) (x t : ℝ) :=
  average fun p => average fun q => F.circlePair S i j x t p.2 q.2

private lemma onRings_cont {U : ℂ → ℂ → ℝ} (hu : Continuous (Function.uncurry U))
    (x : ℝ) (k : ℕ) : Continuous (Function.uncurry (fun p q =>
      U (ringPoint x k p) (ringPoint x k q))) :=
  hu.comp (show Continuous (fun r : (ℝ × ℝ) × (ℝ × ℝ) =>
    (ringPoint x k r.1, ringPoint x k r.2)) by fun_prop)

private lemma uncurry_fix_real {U : (ℝ × ℝ) → (ℝ × ℝ) → ℝ}
    (hu : Continuous (Function.uncurry U)) (p : ℝ × ℝ) : Continuous (U p) :=
  hu.comp (show Continuous (fun q : ℝ × ℝ => (p,q)) by fun_prop)

theorem smoothPair_limit {x : ℝ} (hx : 0 < x) {i j : Fin n}
    (h : F.correlation i j < 1) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun k => F.smoothPair (shell x k) S i j t) atTop
      (𝓝 (F.boundaryPair S i j x t)) := by
  let Y (k : ℕ) (p q : ℝ × ℝ) := F.sectionMean (shell x k) S i j t
    (ringPoint x k p) (ringPoint x k q)
  have hc (k) : Continuous (Function.uncurry (Y k)) := by
    exact onRings_cont (U := F.sectionMean (shell x k) S i j t)
      (F.sectionMean_cont S (shell x k) i j t) x k
  have hb (k) (p q) := F.sectionBound S hx k h (show t ∈ Ioc (0:ℝ) 1 from ⟨ht.1, ht.2.le⟩) p q
  have he (k) : F.smoothPair (shell x k) S i j t =
      average (fun p => average (Y k p)) := F.pair_average S hx k h ⟨ht.1,ht.2.le⟩
  simp_rw [he]
  unfold boundaryPair
  refine average_limit (f := fun k p => average (Y k p)) (B := F.capPair x i j)
    (fun k => average_cont (hc k)) (fun k p hp => average_bound fun q hq => hb k p q hp hq) ?_
  intro p hp
  refine average_limit (f := fun k => Y k p) (B := F.capPair x i j) ?_
    (fun k q hq => hb k p q hp hq) ?_
  · intro k
    exact uncurry_fix_real (hc k) p
  intro q _
  have hw := ((F.pairWeight_cont i j t).tendsto (circle x p.2,circle x q.2)).comp
    ((ringPoint_limit x p).prodMk_nhds (ringPoint_limit x q))
  exact hw.mul (F.restMean_limit S h ht x (ringPoint_limit x p) (ringPoint_limit x q))

theorem boundaryPair_limit {x : ℝ} (hx : 0 < x) {i j : Fin n} (h : F.correlation i j < 1) :
    Tendsto (fun k => ∫ t in Ioc (0:ℝ) 1, F.smoothPair (shell x k) S i j t) atTop
      (𝓝 (∫ t in Ioc (0:ℝ) 1, F.boundaryPair S i j x t)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => F.capPair x i j)
  · intro k; exact (F.smoothPair_cont _ _ _ _).aestronglyMeasurable
  · exact integrableOn_const (by simp)
  · intro k
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs]
    exact F.smoothPair_bound S hx k h ht
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact F.smoothPair_limit S hx h ht

end C1.Frame
