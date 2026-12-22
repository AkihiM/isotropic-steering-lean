import C1.Assembly
import C1.WindowBridge
import C1.PinCost
import C1.WindowTailNear

/-! Uniform near and far gains of §5, with the same cutoff. -/
noncomputable section
open MeasureTheory Matrix Real Filter
namespace C1
namespace Frame
variable {d n : ℕ} [NeZero n] (F : Frame d n)

lemma pin_switch_int (A : Fin n → Mat d) (hA : F.Centered A) (i j : Fin n) (z : ℂ)
    (S : Sets n) :
    Integrable (fun u => F.switch A i j S (pin (F.v i) z u)) (gaussian d) := by
  let g := pin (F.v i) z
  have hi (k) : Integrable (fun u => F.X (g u) k + quad (A k) (g u)) (gaussian d) := by
    have h : Integrable (fun u => F.X (g u) k) (gaussian d) := by
      simpa only [X, g, quad_proj] using pin_quad_int (proj (F.v k)) (proj_hermitian _) (F.v i) z
    exact h.add (pin_quad_int (A k) (hA.1 k) _ _)
  have hs : MeasurableSet {u | F.winner S (g u) = i} :=
    measurableSet_eq_fun ((F.winner_measurable S).comp (F.pin_cont i z).measurable) measurable_const
  refine ((((hi j).sub (hi i)).sup (integrable_zero _ _ _)).indicator hs).congr
    (ae_of_all _ fun u => ?_)
  by_cases he : F.winner S (g u) = i <;> simp [switch,← show g = pin (F.v i) z from rfl,he]

end Frame

/-- The two windows need not have the same location. Both bounds work
simultaneously in every sufficiently large dimension. -/
theorem windows : UniformWindows := by
  obtain ⟨ε,hε,he⟩ := WindowTail.near (le_refl (256:ℝ))
  obtain ⟨B,hB,hs⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (Frame.window_included_small (half_pos hε))).exists
  let C := 1300+B
  have h₁ := bandFactor_pos B
  have h₂ := bandFactor_pos (8+1)
  refine ⟨256,bandFactor B * (ε/2),bandFactor B * C,bandFactor (8+1) / 2,
    by norm_num,by positivity,by unfold C; positivity,by positivity,?_⟩
  have hL := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,hs,hL.eventually (eventually_ge_atTop (2*256)),
    hL.eventually (eventually_ge_atTop (B+1)),Frame.far_eventually (le_refl (256:ℝ))]
    with d hd hs hL hBL hf n hn F A hA
  have : NeZero d := ⟨hd.ne'⟩
  change 2 * 256 ≤ log d at hL
  change B+1 ≤ log d at hBL
  refine ⟨F.near_from_pinned A hB ?_,hf F⟩
  intro i j hij z hl hu
  have hx : log d ≤ ‖z‖^2 := by linarith
  have hx' : ‖z‖^2 ≤ 2*log d := by linarith
  refine F.window_near A i j (pin (F.v i) z) (F.pin_cont i z).measurable
    (x0 := log d + B) (fun u => by rw [F.X_pin]; exact hl) ?_
    (hs F i _ (fun _ => measureReal_nonneg) (F.pin_law i z B (by linarith)))
    (pin_quad_int _ (hA.1 i) _ _) (pin_quad_int _ (hA.1 j) _ _) ?_
    (F.pin_switch_int A hA i j z)
  · simp only [F.X_pin]
    rw [F.pin_over]
    refine he hL hx hx' (sub_nonneg.mpr (F.ov_le_one i j))
      (sub_le_self _ (F.ov_nonneg i j)) hij ?_
    rw [sub_sub_cancel, norm_mul, mul_pow, F.ov_symm i j]
    rfl
  · rw [mul_add]
    exact add_le_add
      (F.pin_cost A hA i i (by linarith) (by simp [Frame.distance]) hB z hx hu hx')
      (F.pin_cost A hA i j (by linarith) hij hB z hx hu hx')

end C1
