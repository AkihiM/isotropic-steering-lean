import C1.Window
import C1.WindowTailFar

/-! Applying the exact conditional projection law to the tail bounds. -/
noncomputable section
open MeasureTheory Filter Real Matrix
namespace C1.Frame
variable {d n : ℕ} (F : Frame d n)

lemma pin_law (i : Fin n) (z : ℂ) (B : ℝ) (hz : ‖z‖^2 ≤ log d + B + 2) :
    F.WindowLaw (fun j => (gaussian d).real {g | log d+B < F.X (pin (F.v i) z g) j}) B i := by
  intro j
  refine ⟨(star (F.v j) ⬝ᵥ F.v i) * z, ?_, (F.pin_tail i j z _).le⟩
  rw [norm_mul,mul_pow,F.ov_symm i j]
  exact mul_le_mul_of_nonneg_left hz (F.ov_nonneg j i)

lemma pin_over (i j : Fin n) (z : ℂ) (x : ℝ) :
    (gaussian d).real {g | x ≤ F.X (pin (F.v i) z g) j} =
      gaussianLine.real {ζ | x ≤ ‖(star (F.v j) ⬝ᵥ F.v i) * z +
        (√(1 - F.ov i j) : ℂ) * ζ‖ ^ 2} := by
  let s := {a : ℂ | x ≤ ‖a‖ ^ 2}
  have hs : MeasurableSet s := by unfold s; measurability
  have he := congrArg (fun μ : Measure ℂ => μ.real s)
    (inner_pin_law _ _ (F.norm_one i) (F.norm_one j) z)
  have hm : Measurable (fun g => star (F.v j) ⬝ᵥ pin (F.v i) z g) := by
    unfold pin dotProduct; fun_prop
  dsimp only [Measure.real] at he
  rw [Measure.map_apply hm hs, Measure.map_apply (by fun_prop) hs] at he
  exact he

theorem far_eventually {K : ℝ} (hK : 256 ≤ K) :
    ∀ᶠ d : ℕ in atTop, ∀ {n : ℕ} [NeZero n] (F : Frame d n),
      F.FarEstimate K (bandFactor (8+1) / 2) := by
  filter_upwards [eventually_gt_atTop 0,window_far hK (by norm_num : (8:ℝ) ≤ 8)]
    with d hd hf n hn F
  have : NeZero d := ⟨hd.ne'⟩
  apply F.gap_from_pinned (by norm_num)
  intro i z h1 h2
  exact hf F i (pin (F.v i) z) (F.pin_cont i z).measurable
    (fun u => by rw [F.X_pin]; exact h1) (F.pin_law i z 8 h2)

end C1.Frame
