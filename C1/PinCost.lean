import C1.PinGeometry
import C1.PinMoment

/-! Perturbations at a nearby pinned column, §5. -/
noncomputable section
open MeasureTheory Matrix Real
namespace C1.Frame
variable {d n : ℕ} (F : Frame d n)

lemma scaled_proj (i j : Fin n) (hL : 1 ≤ log d) (hs' : F.distance i j ≤ 256) :
    √(log d) * hs (proj (F.v i) - proj (F.v j)) ≤ 32 := by
  have he : (√(log d) * hs (proj (F.v i) - proj (F.v j)))^2 ≤ 512 := by
    rw [mul_pow,sq_sqrt (by linarith),F.hs_diff_proj]
    unfold distance at hs'
    linarith
  nlinarith only [he]

lemma off_length' (A : Fin n → Mat d) (j : Fin n) :
    hs ((1-proj (F.v j))*A j*proj (F.v j)) = F.offLength A j := by
  rw [hs_mul_proj _ (F.norm_one j),← mulVec_mulVec]; rfl

lemma pin_diag (A : Fin n → Mat d) (hA : F.Centered A) (i j : Fin n) (hL : 1 ≤ log d)
    (hs' : F.distance i j ≤ 256) :
    log d * |quad (A j) (F.v i) - quad (A j) (F.v j)| ≤
      1024 * hs (A j) + 64 * (√(log d)*F.offLength A j) := by
  have h := F.diagonal_compare (A j) (hA.1 j) i j
  rw [F.off_length'] at h
  have hc := mul_le_mul_of_nonneg_right (F.scaled_proj i j hL hs')
    (mul_nonneg (sqrt_nonneg (log d)) (F.offLength_nn A j))
  have hsq := sq_sqrt (show 0 ≤ log d by linarith)
  unfold distance at hs'
  refine (mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ log d)).trans ?_
  linarith only [hc,mul_le_mul_of_nonneg_right hs' (hs_nn (A j)),
    congrArg (fun r => r * hs (proj (F.v i) - proj (F.v j)) * F.offLength A j) hsq]

lemma pin_off (A : Fin n → Mat d) (i j : Fin n) (hL : 1 ≤ log d)
    (hs' : F.distance i j ≤ 256) (z : ℂ) (hz : ‖z‖^2 ≤ 2*log d) :
    2 * ‖z‖ * hs ((1-proj (F.v i)) * A j * proj (F.v i)) ≤
      4 * (√(log d) * F.offLength A j) + 256 * hs (A j) := by
  have h := F.off_compare (A j) i j
  rw [F.off_length'] at h
  have hz' : 2 * ‖z‖ ≤ 4 * √(log d) := by
    nlinarith only [hz,hL,sq_sqrt (by linarith : 0 ≤ log d),sqrt_nonneg (log d)]
  refine (mul_le_mul hz' h (hs_nn _) (by positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right (F.scaled_proj i j hL hs') (hs_nn (A j))]

lemma pin_cost [NeZero d] (A : Fin n → Mat d) (hA : F.Centered A) (i j : Fin n)
    (hL : 1 ≤ log d) (hs' : F.distance i j ≤ 256) {B : ℝ} (hB : 0 ≤ B) (z : ℂ)
    (hl : log d ≤ ‖z‖^2) (hu : ‖z‖^2 ≤ log d+B+1) (hz : ‖z‖^2 ≤ 2*log d) :
    (∫ g, |quad (A j) (pin (F.v i) z g)| ∂gaussian d) ≤ (1300+B) * F.size A j := by
  let b := quad (A j) (F.v i)
  let c := quad (A j) (F.v j)
  have hb : |b| ≤ hs (A j) := quad_le_hs _ _ (F.norm_one i)
  have he : tr (A j) + (‖z‖^2-1)*b =
      F.beta A j + (‖z‖^2 - log d)*b + (log d-1)*(b-c) := by
    unfold beta b c; ring
  have h₁ : |(‖z‖^2 - log d)*b| ≤ (B+1)*hs (A j) := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hl)]
    exact mul_le_mul (by linarith) hb (abs_nonneg _) (by linarith)
  have h₂ : |(log d-1)*(b-c)| ≤ 1024*hs (A j) + 64*(√(log d)*F.offLength A j) := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hL)]
    exact (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (abs_nonneg _)).trans
      (F.pin_diag A hA i j hL hs')
  refine (pin_abs (A j) (hA.1 j) _ (F.norm_one i) z).trans ?_
  rw [he]
  refine (add_le_add (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl h₁)) h₂)) le_rfl)
    (F.pin_off A i j hL hs' z hz)).trans ?_
  change _ ≤ (1300+B)*(|F.beta A j| + hs (A j) + √(log d)*F.offLength A j)
  have hh := mul_nonneg (sqrt_nonneg (log d)) (F.offLength_nn A j)
  have ha := abs_nonneg (F.beta A j)
  linarith only [hh,ha,mul_nonneg hB hh,mul_nonneg hB ha,hs_nn (A j)]

end C1.Frame
