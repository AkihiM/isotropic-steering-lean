import C1.FaceChange

/-! The first variation at a circle and its diagonal approximation. -/
noncomputable section
open MeasureTheory Real Matrix
namespace C1
open ErrorIntegral Tie
variable {d n : ℕ}

lemma circle_close {f : ℂ → ℝ} {x b M : ℝ} (hx : 0 < x) (hf : CircleIntegrable f 0 (√x))
    (h : ∀ z, ‖z‖^2 = x → |f z - b| ≤ M) :
    |circleAverage f 0 (√x) - b| ≤ M := by
  have h' (z : ℂ) (hz : z ∈ Metric.sphere (0:ℂ) |√x|) : |f z-b| ≤ M := by
    apply h z
    rw [Metric.mem_sphere,dist_zero_right,abs_of_nonneg (sqrt_nonneg x)] at hz
    rw [hz,Real.sq_sqrt hx.le]
  refine abs_le.mpr ⟨?_,?_⟩
  · have he : b-M ≤ circleAverage f 0 (√x) := by
      rw [← circleAverage_const (b-M) 0 (√x)]
      exact circleAverage_mono (circleIntegrable_const _ _ _) hf fun z hz =>
        by linarith only [(abs_le.mp (h' z hz)).1]
    linarith
  · have he : circleAverage f 0 (√x) ≤ b+M :=
      circleAverage_mono_on_of_le_circle hf (fun z hz =>
        by linarith only [(abs_le.mp (h' z hz)).2])
    linarith

def faceCoeff (C K : ℝ) := 720*C*flipConstant + 24*K
lemma faceCoeff_nn {C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) : 0 ≤ faceCoeff C K := by
  have : 0 < flipConstant := by linarith [flipConstant_ge]
  unfold faceCoeff; positivity

namespace Frame
variable (F : Frame d n)

def radRow (T : Mat d) (i : Fin n) :=
  len (T *ᵥ F.v i) * (√(F.defect i) + √F.D)

lemma face_scalar (hd : 2 ≤ d) (hL : 2 ≤ log d) (T : Mat d) {c K : ℝ}
    (hK : 0 ≤ K) (hs : F.RestoredScalar c K) (i : Fin n) {x : ℝ} (hx : 0 < x) :
    |x * quad T (F.v i) * (F.cleanProb i x - (1-exp (-x))^(d-1))| ≤
      24*K * (1+x) * F.radRow T i * core c d x := by
  have ht := len_nn (T *ᵥ F.v i)
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (F.compressed_control hd (by linarith) i).1 hK)
    (core_nonneg hd c hx.le)
  rw [abs_mul,abs_mul,abs_of_pos hx]
  have h1 := mul_le_mul (by linarith : x ≤ 1+x) (F.field_diag T i)
    (abs_nonneg _) (by linarith)
  refine (mul_le_mul h1 ((hs i x hx).trans h) (abs_nonneg _) (by positivity)).trans_eq ?_
  unfold radRow; ring

variable [NeZero d] [NeZero n]
lemma face_average (hd : 2 ≤ d) (hL : 2 ≤ log d) (T : Mat d) {c C K : ℝ}
    (hC : 0 < C) (hK : 0 ≤ K) (h : F.FlipSmall c C) (hs : F.RestoredScalar c K)
    (i : Fin n) {x : ℝ} (hx : 0 < x) (hi : CircleIntegrable (F.faceAmount T i x) 0 (√x)) :
    |circleAverage (F.faceAmount T i x) 0 (√x) - F.w i * (x * quad T (F.v i) *
      (1-exp (-x))^(d-1))| ≤ faceCoeff C K * (1+x) * core c d x * (F.w i * F.radRow T i) := by
  apply circle_close hx hi
  intro z hz
  have ha := F.face_flip hd hL T hC h i z (hz.symm ▸ hx)
  rw [hz] at ha
  have hk := core_nonneg hd c hx.le
  have ht := len_nn (T *ᵥ F.v i)
  have hp : 0 < flipConstant := by linarith [flipConstant_ge]
  have hh : |F.faceAmount T i x z / F.w i - x * quad T (F.v i) * F.cleanProb i x| ≤
      720*C*flipConstant * (1+x) * F.radRow T i * core c d x := by
    refine ha.trans (mul_le_mul_of_nonneg_right ?_ hk)
    rw [mul_assoc (720*C*flipConstant*(1+x))]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (sqrt_nonneg _)) ht) (by positivity)
  have he := F.face_scalar hd hL T hK hs i hx
  have hw := F.pos i
  have hb : F.faceAmount T i x z - F.w i * (x * quad T (F.v i) * (1-exp (-x))^(d-1)) =
      F.w i * ((F.faceAmount T i x z / F.w i - x*quad T (F.v i)*F.cleanProb i x) +
      x*quad T (F.v i)*(F.cleanProb i x-(1-exp (-x))^(d-1))) := by field_simp; ring
  rw [hb,abs_mul,abs_of_pos hw]
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hh he)) hw.le).trans_eq ?_
  unfold faceCoeff
  ring

end Frame
end C1
