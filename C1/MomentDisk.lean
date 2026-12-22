import C1.MomentShell

/-! The integration-by-parts identity for one fixed positive-mass
volume sample. The disk event includes its boundary. -/
noncomputable section
open Matrix MeasureTheory Finset Real Filter
open scoped Topology
namespace C1.Frame
open ErrorIntegral Tie
variable {d n : ℕ} (F : Frame d n) (T : Mat d) (S : Sets n)

lemma accept_indicator (x : ℝ) (g : Vec d) (t : ℝ) :
    t * accept x S (Test.probe F.v g) =
      (F.disks x S).indicator (fun _ => t) g := by
  by_cases h : g ∈ F.disks x S
  · rw [Set.indicator_of_mem h,accept,prod_eq_one (fun j hj => ?_),mul_one]
    exact ite_eq_left (show ‖Test.probe F.v g j‖^2 ≤ x from h j hj)
  · obtain ⟨j,hj,h₀⟩ := not_forall₂.mp (show ¬∀ j ∈ S, F.X g j ≤ x from h)
    rw [Set.indicator_of_notMem h,accept,prod_eq_zero hj ?_,mul_zero]
    exact ite_eq_right (show ¬‖Test.probe F.v g j‖^2 ≤ x from h₀)

lemma disk_face_eq (i : Fin n) (hi : i ∈ S) (x : ℝ) (z : ℂ) :
    F.sharpFace T S i x z =
      ∫ g in F.face i x z S, F.field T i z (pin (F.v i) z g) ∂gaussian d := by
  have he : F.face i x z S = pin (F.v i) z ⁻¹' (F.disks x (S.erase i)) := by
    ext g
    simp [face,hi,disks]
  have hm : MeasurableSet (F.face i x z S) := he.symm ▸
    (F.pin_cont i z).measurable (F.disks_meas x (S.erase i))
  rw [sharpFace,← integral_indicator hm]
  refine integral_congr_ae (.of_forall fun g => ?_)
  dsimp only
  rw [F.accept_indicator]
  by_cases hh : g ∈ F.face i x z S
  · rw [Set.indicator_of_mem hh,Set.indicator_of_mem (show pin (F.v i) z g ∈
      F.disks x (S.erase i) from hh.2)]
  · rw [Set.indicator_of_notMem hh,Set.indicator_of_notMem (show pin (F.v i) z g ∉
      F.disks x (S.erase i) from fun h => hh ⟨hi,h⟩)]

lemma disk_limit (x : ℝ) :
    Tendsto (fun k => ∫ g, (quad T g - tr T) * Moment.value (shell x k) S F.v g ∂gaussian d)
      atTop (𝓝 (∫ g in F.disks x S, quad T g - tr T ∂gaussian d)) := by
  rw [← integral_indicator (F.disks_meas _ _)]
  apply tendsto_integral_of_dominated_convergence (fun g => |quad T g - tr T|)
  · intro k
    apply Continuous.aestronglyMeasurable
    unfold Moment.value quad mulVec dotProduct
    fun_prop
  · exact ((integrable_quad _).sub (integrable_const _)).abs
  · intro k
    filter_upwards with g
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) ((shell x k).prod_le _ _)
  filter_upwards with g
  have he : (F.disks x S).indicator (fun g => quad T g - tr T) g =
      (quad T g - tr T) * accept x S (Test.probe F.v g) := by
    rw [F.accept_indicator]
    by_cases h : g ∈ F.disks x S <;> simp [h]
  rw [he]
  refine Tendsto.const_mul _ ?_
  unfold Moment.value Test.prodTest accept
  exact tendsto_finsetProd _ fun i _ => shell_limit x _

theorem disk_ibp (hT : T.IsHermitian) (hp : 0 < Volume.prob F.v F.w S) {x : ℝ} (hx : 0 < x) :
    (∫ g in F.disks x S, quad T g - tr T ∂gaussian d) =
      -exp (-x) * ∑ i ∈ S, circleAverage (F.sharpFace T S i x) 0 (√x) := by
  have he (k) : 2 * (∫ g, (quad T g - tr T) * Moment.value (shell x k) S F.v g ∂gaussian d) =
      ∑ i ∈ S, F.momentFlux T S i (shell x k) := Moment.ibp_smooth _ S _ _ hT
  have ht := (F.disk_limit T S x).const_mul 2
  simp_rw [he] at ht
  have hh := tendsto_finsetSum S (fun i hi => F.flux_limit T S i hi hp hx)
  have h := tendsto_nhds_unique ht hh
  simp only [← Finset.mul_sum] at h
  linarith only [h]

end C1.Frame
