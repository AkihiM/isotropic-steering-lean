import C1.ErrorIntegralPolar

/-! Residual tests converge at every pair of boundary values for 0<t<1.
Each remaining coordinate still has its own independent Gaussian noise,
so its conditional law assigns mass zero to the disk boundary. -/

noncomputable section
open MeasureTheory Set Real Matrix Finset Filter
open scoped Topology
namespace C1
open ErrorIntegral
variable {d n : ℕ}

lemma no_circle_atom {v : Vec d} (hv : 0 < mass v) (u : ℂ) (x : ℝ) :
    ∀ᵐ g ∂gaussian d, ‖star v ⬝ᵥ g + u‖^2 ≠ x := by
  let A := {z : ℂ | ‖z+u‖^2 = x}
  have hm : MeasurableSet A := by unfold A; measurability
  have hs := congrArg (fun μ : Measure ℂ => μ A) (inner_law v)
  change (gaussian d).map (fun g => star v ⬝ᵥ g) A = _ at hs
  simp only [Measure.map_apply (by unfold dotProduct; fun_prop : Measurable (fun g => star v ⬝ᵥ g)) hm,
    Measure.map_apply (by fun_prop : Measurable (fun z : ℂ => (√(mass v):ℂ)*z)) hm] at hs
  rw [ae_iff]
  simp only [not_not]
  refine hs.trans ?_
  have hr := Real.sqrt_pos.mpr hv
  have hr' : (√(mass v):ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  apply withDensity_absolutelyContinuous
  refine measure_mono_null (t := Metric.sphere (-u / (√(mass v):ℂ)) (√x / √(mass v))) ?_
    (Measure.addHaar_sphere _ _ _)
  intro y hy
  have he : ‖(√(mass v):ℂ)*y+u‖^2 = x := hy
  rw [Metric.mem_sphere, dist_eq_norm]
  have he' : y - -u / (√(mass v):ℂ) = ((√(mass v):ℂ)*y+u) / (√(mass v):ℂ) := by
    field_simp
    ring
  rw [he', norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, ← he,
    Real.sqrt_sq (norm_nonneg _)]

namespace ErrorIntegral

def diskBit (x : ℝ) (z : ℂ) := if ‖z‖^2 ≤ x then (1:ℝ) else 0
def accept (x : ℝ) (U : Finset (Fin n)) (p : Fin n → ℂ) := ∏ l ∈ U, diskBit x (p l)

lemma accept_le (x : ℝ) (U : Finset (Fin n)) (p : Fin n → ℂ) : |accept x U p| ≤ 1 := by
  rw [accept, Finset.abs_prod]
  refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => ?_)).trans_eq prod_const_one
  unfold diskBit; split <;> norm_num

lemma accept_meas (x : ℝ) (U : Finset (Fin n)) : Measurable (accept x U) := by
  unfold accept diskBit
  exact Finset.measurable_fun_prod _ fun i _ =>
    Measurable.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const measurable_const

lemma diskBit_cont {x : ℝ} {z : ℂ} (h : ‖z‖^2 ≠ x) : ContinuousAt (diskBit x) z := by
  have hc : Continuous (fun w : ℂ => ‖w‖^2) := by fun_prop
  apply tendsto_const_nhds.congr'
  rcases h.lt_or_gt with h | h
  · filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h)] with y hy
    simp [diskBit, hy.le, h.le]
  · filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h)] with y hy
    simp [diskBit, not_le.mpr hy, not_le.mpr h]

lemma shell_variable {x : ℝ} {z : ℂ} (h : ‖z‖^2 ≠ x) {u : ℕ → ℂ}
    (hu : Tendsto u atTop (𝓝 z)) :
    Tendsto (fun k => (shell x k).disk (u k)) atTop (𝓝 (diskBit x z)) := by
  have hu' := hu.norm.pow 2
  apply tendsto_const_nhds.congr'
  rcases h.lt_or_gt with h | h
  · filter_upwards [hu'.eventually (gt_mem_nhds h)] with k hk
    simp [diskBit, h.le, Test.disk, shell, smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hk.le) (width_pos k).le)]
  · have hw : Tendsto (fun k => x + width k) atTop (𝓝 x) := by
      simpa using (tendsto_const_nhds (x := x)).add width_limit
    obtain ⟨a,ha,hb⟩ := exists_between h
    filter_upwards [hw.eventually (gt_mem_nhds ha), hu'.eventually (lt_mem_nhds hb)] with k h₁ h₂
    have he : 1 ≤ (‖u k‖^2-x) / width k := by rw [le_div_iff₀ (width_pos k)]; linarith
    simp [diskBit, not_le.mpr h, Test.disk, shell, smoothTransition.one_of_one_le he]

end ErrorIntegral

namespace Frame
variable (F : Frame d n) (S : Finset (Fin n))

def rest (i j : Fin n) (x t : ℝ) (z w : ℂ) :=
  ∫ g, accept x ((S.erase i).erase j) (F.pinPoint i j t z w g) ∂gaussian (d+n)

lemma pin_cont_here (i j : Fin n) (t : ℝ) (z w : ℂ) :
    Continuous (F.pinPoint i j t z w) := by
  apply continuous_pi
  intro l
  unfold pinPoint dotProduct
  split_ifs <;> fun_prop

lemma pin_cont_both (i j : Fin n) (t : ℝ) (g : Vec (d+n)) :
    Continuous (fun p : ℂ × ℂ => F.pinPoint i j t p.1 p.2 g) := by
  apply continuous_pi
  intro l
  unfold pinPoint regShift
  split_ifs <;> fun_prop

lemma no_rest_boundary {i j : Fin n} (h : F.correlation i j < 1) {t : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1) (x : ℝ) (z w : ℂ) :
    ∀ᵐ g ∂gaussian (d+n), ∀ l ∈ (S.erase i).erase j, ‖F.pinPoint i j t z w g l‖^2 ≠ x := by
  rw [eventually_all_finset]
  intro l hl
  obtain ⟨hj,hi,_⟩ := (show l ≠ j ∧ l ≠ i ∧ l ∈ S by simpa [and_assoc] using hl)
  have hn : l ∉ ({i,j} : Finset (Fin n)) := by simp [hi,hj]
  simp only [pinPoint, hi, hj, ↓reduceIte]
  exact no_circle_atom (F.regDirection_positive h l hn ht) _ _

theorem rest_cont {i j : Fin n} (h : F.correlation i j < 1) {t : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1) (x : ℝ) :
    Continuous (fun p : ℂ × ℂ => F.rest S i j x t p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  unfold rest
  apply continuousAt_of_dominated (bound := fun _ => 1)
  · exact .of_forall fun _ => ((accept_meas _ _).comp
      (F.pin_cont_here _ _ _ _ _).measurable).aestronglyMeasurable
  · exact .of_forall fun _ => .of_forall fun g => by rw [Real.norm_eq_abs]; exact accept_le _ _ _
  · exact integrable_const _
  filter_upwards [F.no_rest_boundary S h ht x p.1 p.2] with g hg
  exact tendsto_finsetProd _ fun l hl => (diskBit_cont (hg l hl)).tendsto.comp
    (((continuous_apply l).comp (F.pin_cont_both i j t g)).continuousAt.tendsto)

theorem restMean_limit {i j : Fin n} (h : F.correlation i j < 1) {t : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1) (x : ℝ) {z w : ℂ} {a b : ℕ → ℂ}
    (ha : Tendsto a atTop (𝓝 z)) (hb : Tendsto b atTop (𝓝 w)) :
    Tendsto (fun k => F.restMean (shell x k) S i j t (a k) (b k)) atTop
      (𝓝 (F.rest S i j x t z w)) := by
  unfold restMean rest
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
  · intro k; exact ((Test.cont_prodTest _ _).comp (F.pin_cont_here _ _ _ _ _)).aestronglyMeasurable
  · exact integrable_const _
  · exact fun _ => .of_forall fun g => by rw [Real.norm_eq_abs]; exact Test.prod_le _ _ _
  filter_upwards [F.no_rest_boundary S h ht x z w] with g hg
  refine tendsto_finsetProd _ fun l hl => shell_variable (hg l hl) ?_
  simpa only [Function.comp_def] using (((continuous_apply l).comp
    (F.pin_cont_both i j t g)).tendsto (z,w)).comp (ha.prodMk_nhds hb)

lemma restMean_cont (T : Test) (i j : Fin n) (t : ℝ) :
    Continuous (fun p : ℂ × ℂ => F.restMean T S i j t p.1 p.2) := by
  unfold restMean
  apply continuous_of_dominated (bound := fun _ => 1)
  · exact fun _ => ((T.cont_prodTest _).comp (F.pin_cont_here _ _ _ _ _)).aestronglyMeasurable
  · exact fun _ => .of_forall fun g => by rw [Real.norm_eq_abs]; exact Test.prod_le _ _ _
  · exact integrable_const _
  exact .of_forall fun g => (T.cont_prodTest _).comp (F.pin_cont_both i j t g)

lemma restMean_bound (T : Test) (i j : Fin n) (t : ℝ) (z w : ℂ) :
    |F.restMean T S i j t z w| ≤ 1 := by
  unfold restMean
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
    (.of_forall fun _ => abs_nonneg _) (integrable_const 1)
    (.of_forall fun _ => T.prod_le _ _)).trans_eq ?_)
  simp

end Frame
end C1
