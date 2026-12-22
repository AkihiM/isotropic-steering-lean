import C1.MomentDirection
import C1.ErrorIntegralAverage
import C1.FlipChance

/-! On a positive-probability sample no other column is parallel to the
active column. Each other conditional coordinate therefore assigns mass
zero to its boundary circle, even without joint nonsingularity. -/
noncomputable section
open Matrix MeasureTheory Finset Real Filter
open scoped Topology
namespace C1.Frame
open ErrorIntegral Tie
variable {d n : ℕ} (F : Frame d n) (T : Mat d) (S : Sets n) (i : Fin n)

def momentGuard (R : ℝ) (g : Vec d) := R * len (T *ᵥ F.v i) * (R + len g)

lemma guard_int (R : ℝ) : Integrable (F.momentGuard T i R) (gaussian d) := by
  have hi : Integrable (fun g : Vec d => len g) (gaussian d) := by
    simpa only [one_mulVec,len] using length_int (1 : Mat d)
  exact ((integrable_const _).add hi).const_mul _

lemma field_guard {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) (g : Vec d) :
    |F.field T i z (pin (F.v i) z g)| ≤ F.momentGuard T i R g := by
  refine (lin_le _ _).trans ?_
  rw [len_smul,pin_formula]
  have hh : (1-proj (F.v i))ᴴ = 1-proj (F.v i) := by
    rw [conjTranspose_sub,conjTranspose_one,(proj_hermitian _).eq]
  have hl := projected_le _ hh (comp_idem _ (proj_idem _ (F.norm_one i))) g
  have hk : len (z • F.v i) ≤ R := by rw [len_smul,len_unit (F.norm_one i),mul_one]; exact hz
  exact mul_le_mul (mul_le_mul_of_nonneg_right hz (len_nn _))
    ((len_add _ _).trans (add_le_add hk hl)) (len_nn _)
    (mul_nonneg ((norm_nonneg _).trans hz) (len_nn _))

def smoothFace (D : Test) (z : ℂ) :=
  ∫ g, F.field T i z (pin (F.v i) z g) *
    D.prodTest (S.erase i) (Test.probe F.v (pin (F.v i) z g)) ∂gaussian d

def sharpFace (x : ℝ) (z : ℂ) :=
  ∫ g, F.field T i z (pin (F.v i) z g) *
    accept x (S.erase i) (Test.probe F.v (pin (F.v i) z g)) ∂gaussian d

lemma pin_field_cont :
    Continuous (fun p : ℂ × Vec d => F.field T i p.1 (pin (F.v i) p.1 p.2)) := by
  unfold field lin pin dotProduct
  fun_prop

lemma smoothFace_bound (D : Test) {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R) :
    |F.smoothFace T S i D z| ≤ ∫ g, F.momentGuard T i R g ∂gaussian d := by
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (.of_forall fun _ => abs_nonneg _) (F.guard_int T i R) (.of_forall fun g => ?_))
  dsimp only
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (D.prod_le _ _)).trans (F.field_guard T i hz g)

lemma smoothFace_cont (D : Test) : Continuous (F.smoothFace T S i D) := by
  rw [continuous_iff_continuousAt]
  intro z
  unfold smoothFace
  apply continuousAt_of_dominated (bound := F.momentGuard T i (‖z‖+1))
  · refine .of_forall fun w => Continuous.aestronglyMeasurable ?_
    exact ((F.pin_field_cont T i).comp (continuous_const.prodMk continuous_id)).mul
      ((D.cont_prodTest _).comp ((Test.probe_cont _).comp (F.pin_cont _ _)))
  · filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds
      (show ‖z‖ < ‖z‖+1 by linarith))] with w hw
    refine .of_forall fun g => ?_
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (D.prod_le _ _)).trans (F.field_guard T i hw.le g)
  · exact F.guard_int T i _
  · refine .of_forall fun g => Continuous.continuousAt ?_
    exact ((F.pin_field_cont T i).comp (continuous_id.prodMk continuous_const)).mul
      ((D.cont_prodTest _).comp ((Test.probe_cont _).comp (by unfold pin; fun_prop)))

lemma face_no_boundary (hi : i ∈ S) (hp : 0 < Volume.prob F.v F.w S) (x : ℝ) (z : ℂ) :
    ∀ᵐ g ∂gaussian d, ∀ j ∈ S.erase i, ‖Test.probe F.v (pin (F.v i) z g) j‖^2 ≠ x := by
  rw [eventually_all_finset]
  intro j hj
  have hc := F.pair_used i j S hi hj hp
  let u := F.v j - (star (F.v i) ⬝ᵥ F.v j) • F.v i
  have hu : 0 < mass u := by
    rw [show u = F.v j - _ from rfl,mass_residual _ _ (F.norm_one i),F.norm_one]
    change 0 < 1 - F.correlation i j ^ 2
    nlinarith only [hc,show 0 ≤ F.correlation i j from norm_nonneg _]
  have he (g : Vec d) : Test.probe F.v (pin (F.v i) z g) j =
      star u ⬝ᵥ g + z * (star (F.v j) ⬝ᵥ F.v i) := by
    simp only [Test.probe,pin,dotProduct_add,dotProduct_smul,u,star_sub,star_smul,
      sub_dotProduct,smul_dotProduct,smul_eq_mul,Complex.star_def,← reverse_inner (F.v j) (F.v i)]
    ring
  simp_rw [he]
  exact no_circle_atom hu _ _


lemma sharpFace_cont (hi : i ∈ S) (hp : 0 < Volume.prob F.v F.w S) (x : ℝ) :
    Continuous (F.sharpFace T S i x) := by
  rw [continuous_iff_continuousAt]
  intro z
  unfold sharpFace
  apply continuousAt_of_dominated (bound := F.momentGuard T i (‖z‖+1))
  · refine .of_forall fun w => Measurable.aestronglyMeasurable ?_
    exact ((F.pin_field_cont T i).comp (continuous_const.prodMk continuous_id)).measurable.mul
      ((accept_meas _ _).comp ((Test.probe_cont _).comp (F.pin_cont _ _)).measurable)
  · filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds
      (show ‖z‖ < ‖z‖+1 by linarith))] with w hw
    refine .of_forall fun g => ?_
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (accept_le _ _ _)).trans (F.field_guard T i hw.le g)
  · exact F.guard_int T i _
  filter_upwards [F.face_no_boundary S i hi hp x z] with g hg
  have ht : Continuous (fun w => Test.probe F.v (pin (F.v i) w g)) :=
    (Test.probe_cont _).comp (by unfold pin; fun_prop)
  refine ContinuousAt.mul ((F.pin_field_cont T i).comp
    (continuous_id.prodMk continuous_const)).continuousAt ?_
  exact tendsto_finsetProd _ fun j hj => (diskBit_cont (hg j hj)).tendsto.comp
    (((continuous_apply j).comp ht).tendsto _)

lemma smooth_point_cont (D : Test) (z : ℂ) :
    Continuous (fun g => F.field T i z (pin (F.v i) z g) *
      D.prodTest (S.erase i) (Test.probe F.v (pin (F.v i) z g))) := by
  have hc : Continuous (fun g => F.field T i z (pin (F.v i) z g)) := by
    unfold field lin pin dotProduct; fun_prop
  exact hc.mul ((D.cont_prodTest (S.erase i)).comp ((Test.probe_cont F.v).comp
      (F.pin_cont i z)))

lemma smooth_point_le (D : Test) {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) (g : Vec d) :
    ‖F.field T i z (pin (F.v i) z g) * D.prodTest (S.erase i)
      (Test.probe F.v (pin (F.v i) z g))‖ ≤ F.momentGuard T i R g := by
  rw [Real.norm_eq_abs,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (D.prod_le _ _)).trans
    (F.field_guard T i hz g)

lemma smoothFace_limit (hi : i ∈ S) (hp : 0 < Volume.prob F.v F.w S)
    (x : ℝ) {u : ℕ → ℂ} {R : ℝ} {z : ℂ} (hb : ∀ k, ‖u k‖ ≤ R) (hu' : Tendsto u atTop (𝓝 z)) :
    Tendsto (fun k => F.smoothFace T S i (shell x k) (u k)) atTop
      (𝓝 (F.sharpFace T S i x z)) := by
  unfold smoothFace sharpFace
  refine tendsto_integral_of_dominated_convergence
    (F := fun k g => F.field T i (u k) (pin (F.v i) (u k) g) *
      (shell x k).prodTest (S.erase i) (Test.probe F.v (pin (F.v i) (u k) g)))
    (f := fun g => F.field T i z (pin (F.v i) z g) *
      accept x (S.erase i) (Test.probe F.v (pin (F.v i) z g))) (F.momentGuard T i R)
    (fun k => (F.smooth_point_cont T S i (shell x k) (u k)).aestronglyMeasurable)
    (F.guard_int T i R) (fun k => ae_of_all _ (F.smooth_point_le T S i (shell x k) (hb k))) ?_
  filter_upwards [F.face_no_boundary S i hi hp x z] with g hg
  have ht : Continuous (fun w => Test.probe F.v (pin (F.v i) w g)) :=
    (Test.probe_cont _).comp (by unfold pin; fun_prop)
  have hu : Continuous (fun w => F.field T i w (pin (F.v i) w g)) := by
    unfold field lin pin dotProduct; fun_prop
  have hz : Tendsto (fun k => (shell x k).prodTest (S.erase i)
      (Test.probe F.v (pin (F.v i) (u k) g))) atTop
      (𝓝 (accept x (S.erase i) (Test.probe F.v (pin (F.v i) z g)))) := by
    unfold Test.prodTest accept
    refine tendsto_finsetProd _ fun j hj => shell_variable (hg j hj) ?_
    exact (((continuous_apply j).comp ht).tendsto _).comp hu'
  exact ((hu.tendsto _).comp hu').mul hz

end C1.Frame
