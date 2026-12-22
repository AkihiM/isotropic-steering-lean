import C1.PairAngular

/-! Integration of the two orientations of the strip around a tie.
We charge the sum of the runner-up gains twice, which only changes
the absolute constant. -/
noncomputable section
open MeasureTheory Real Matrix
open scoped ENNReal
namespace C1.Frame
open Tie
variable {d n : ℕ} [NeZero n] (F : Frame d n) (B : Fin n → Mat d)

def kernel (i j : Fin n) (a b : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (F.pinPrize B i j a b)

lemma kernel_eq (hB : F.Centered B) {i j : Fin n} (h : F.correlation i j < 1) (a b : ℂ) :
    F.kernel B i j a b =
      ∫⁻ g, ENNReal.ofReal (F.prize B i j (F.pairPinned i j a b g)) ∂gaussian d :=
  ofReal_integral_eq_lintegral_ofReal (F.pin_prize_int B hB i j a b)
    (ae_of_all _ fun _ => F.prize_nn B h _)

omit [NeZero n] in
lemma pairShift_continuous (i j : Fin n) :
    Continuous (fun p : ℂ × ℂ => F.pairShift i j p.1 p.2) := by
  have hm : Continuous (fun p : ℂ × ℂ => pairCoordinates i j p.1 p.2) := by
    apply continuous_pi
    intro k
    unfold pairCoordinates
    by_cases h : k.val = i <;> simp [h] <;> fun_prop
  have hu (M : Matrix ({i,j} : Sets n) ({i,j} : Sets n) ℂ) :
      Continuous (fun p : ℂ × ℂ => M *ᵥ pairCoordinates i j p.1 p.2) := by
    exact (show Continuous (fun v => M *ᵥ v) by unfold mulVec dotProduct; fun_prop).comp hm
  exact (show Continuous (fun v => Volume.columns F.v {i,j} *ᵥ v) by
    unfold mulVec dotProduct; fun_prop).comp (hu _)

lemma kernel_meas (hB : F.Centered B) {i j : Fin n} (h : F.correlation i j < 1) :
    Measurable (F.kernel B i j).uncurry := by
  have hm : Measurable (fun p : (ℂ × ℂ) × Vec d => F.pairPinned i j p.1.1 p.1.2 p.2) := by
    exact (show Measurable (fun p : (ℂ × ℂ) × Vec d => F.pairQ i j *ᵥ p.2) by
      unfold mulVec dotProduct; fun_prop).add
        ((F.pairShift_continuous i j).measurable.comp measurable_fst)
  change Measurable (fun p : ℂ × ℂ => F.kernel B i j p.1 p.2)
  simp_rw [F.kernel_eq B hB h]
  exact ((F.prize_measurable B i j).comp hm).ennreal_ofReal.lintegral_prod_right'

lemma area_upper (hB : F.Centered B) {i j : Fin n} (h : F.correlation i j ≤ tau d)
    {W : ℝ} (hL : 8 ≤ log d) (hWL : W+2 ≤ log d) :
    ENNReal.ofReal (minorant (log d + W)) ^ 2 * area (log d+W) (F.kernel B i j) ≤
      ENNReal.ofReal (∫ g, F.prize B i j g ∂gaussian d) := by
  have hc := h.trans_lt ((tau_small hL).2.1.trans_lt (show (1:ℝ)/4 < 1 by norm_num))
  refine (F.density_lower h hL hWL (F.kernel_meas B hB hc)).trans_eq ?_
  rw [ofReal_integral_eq_lintegral_ofReal (F.prize_int B i j) (ae_of_all _ (F.prize_nn B hc)),
    F.lintegral_pair hc (F.prize_measurable B i j).ennreal_ofReal]
  exact lintegral_congr fun a => lintegral_congr fun z => F.kernel_eq B hB hc a _

variable [NeZero d]

lemma area_lower (hB : F.Centered B) {i j : Fin n} {W ε δ : ℝ}
    (h : F.Allowed (tau d) (commonCutoff d) i j)
    (hL : 8 ≤ log d) (hW : 0 ≤ W) (hWL : W+2 ≤ log d)
    (hε : 0 < ε) (hε' : ε ≤ 1) (hd : 0 < δ) (he : exclusionBound d W ≤ δ^2) :
    ENNReal.ofReal (ε * F.stripWidth B i j * ((2*π)^2 *
      (F.tieMean B i j W - F.localCost B i j W ε δ))) ≤
      8 * area (log d+W) (F.kernel B i j) := by
  have hc := h.1.trans_lt ((tau_small hL).2.1.trans_lt (show (1:ℝ)/4 < 1 by norm_num))
  have hh : ε * F.stripWidth B i j ≤ 1 :=
    (mul_le_of_le_one_right hε.le (min_le_left _ _)).trans hε'
  refine signed_strip (x := log d+W) (by linarith) (mul_nonneg hε.le (F.stripWidth_nn B _ _))
    hh (F.continuous_phaseScore B hB _ _) (F.kernel_meas B hB hc) ?_
  intro r hr t ht α β
  exact (ENNReal.ofReal_le_ofReal (F.local_lower B hB h hL hW hWL hr.1 hr.2 hε hε'
    ht.1 ht.2 hd he α β)).trans ENNReal.ofReal_add_le

private lemma strip_factor {x m y : ℝ} {a : ℝ≥0∞}
    (hm : 0 ≤ m) (hy : 0 ≤ y)
    (hl : ENNReal.ofReal x ≤ 8*a) (hu : ENNReal.ofReal m ^ 2 * a ≤ ENNReal.ofReal y) :
    m^2 * x ≤ 8*y := by
  have hh : ENNReal.ofReal (m^2*x) ≤ ENNReal.ofReal (8*y) := by
    rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow hm, ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat]
    refine (mul_le_mul_right hl _).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_right hu _
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh

theorem pin_to_prize (hB : F.Centered B) {i j : Fin n} {W ε δ : ℝ}
    (h : F.Allowed (tau d) (commonCutoff d) i j)
    (hL : 8 ≤ log d) (hW : 0 ≤ W) (hWL : W+2 ≤ log d)
    (hε : 0 < ε) (hε' : ε ≤ 1) (hd : 0 < δ) (he : exclusionBound d W ≤ δ^2) :
    ε * F.stripWidth B i j * exp (-(W+3)) ^ 2 * (F.tieMean B i j W - F.localCost B i j W ε δ) ≤
      2 * (d:ℝ)^2 * (∫ g, F.prize B i j g ∂gaussian d) := by
  have hc := h.1.trans_lt ((tau_small hL).2.1.trans_lt (show (1:ℝ)/4 < 1 by norm_num))
  have hz := strip_factor (minorant_pos _).le (integral_nonneg (F.prize_nn B hc))
    (F.area_lower B hB h hL hW hWL hε hε' hd he) (F.area_upper B hB h.1 hL hWL)
  have hn : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hm : minorant (log d + W) * (2*π) * d = 2*exp (-(W+3)) := by
    rw [minorant,show -(log d + W + 3) = -(W+3) + -log d by ring,exp_add,exp_neg (log d), exp_log hn]
    field_simp
  have ht := mul_le_mul_of_nonneg_left hz (sq_nonneg (d:ℝ))
  linear_combination ht / 4 -
    (ε * F.stripWidth B i j * (F.tieMean B i j W - F.localCost B i j W ε δ)/4) *
      (congrArg (fun y : ℝ => y^2) hm)
end C1.Frame
