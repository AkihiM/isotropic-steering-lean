import C1.PairRadii
import Mathlib.MeasureTheory.Integral.CircleAverage

/-! The independent uniform phase average removes the four signs. -/
noncomputable section
open MeasureTheory Matrix Real Filter
open scoped Topology
namespace C1.Tie
variable {d : ℕ} [NeZero d]

theorem shift_difference (A Q : Mat d) (hA : A.IsHermitian) (hQ : Qᴴ = Q) (v w : Vec d) :
    |shifted A Q v - shifted A Q w| ≤
      |quad A v - quad A w| + 2 * (Real.sqrt (mass (Q *ᵥ (A *ᵥ (v-w)))) * firstMoment) := by
  have hv := (shift_int A Q hA hQ v).abs
  have hw := (shift_int A Q hA hQ w).abs
  have ht := ((lin_int (Q *ᵥ (A *ᵥ (v-w)))).abs).const_mul 2
  have hs := (integrable_const (μ := gaussian d) |quad A v - quad A w|)
  unfold shifted
  rw [← integral_sub hv hw]
  refine abs_integral_le_integral_abs.trans ((integral_mono (hv.sub hw).abs (hs.add ht) ?_).trans_eq ?_)
  · intro g
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    have he : quad A (Q *ᵥ g + v) - quad A (Q *ᵥ g + w) =
        quad A v - quad A w + 2 * lin (Q *ᵥ (A *ᵥ (v-w))) g := by
      rw [shift_quad A Q hA hQ, shift_quad A Q hA hQ, mulVec_sub,mulVec_sub]
      simp only [lin, star_sub, sub_dotProduct, Complex.sub_re]
      ring
    change |quad A (Q *ᵥ g + v) - quad A (Q *ᵥ g + w)| ≤ |quad A v - quad A w| +
      2 * |lin (Q *ᵥ (A *ᵥ (v-w))) g|
    rw [he]
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  · simp only [Pi.add_apply, integral_add hs ht, integral_const, probReal_univ, one_smul,
      integral_const_mul, lin_abs]

lemma continuous_shifted (A Q : Mat d) (hA : A.IsHermitian) (hQ : Qᴴ = Q) :
    Continuous (shifted A Q) := by
  rw [continuous_iff_continuousAt]
  intro w
  let b := fun v => |quad A v - quad A w| +
    2 * (Real.sqrt (mass (Q *ᵥ (A *ᵥ (v-w)))) * firstMoment)
  have hb : Continuous b := by unfold b quad mass mulVec dotProduct; fun_prop
  have hz : b w = 0 := by simp [b,mass]
  have ht : Tendsto b (𝓝 w) (𝓝 0) := hz ▸ hb.tendsto w
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun v => by rw [Real.dist_eq]; exact shift_difference A Q hA hQ v w) ht

def angles (f : ℂ → ℂ → ℝ) (R : ℝ) :=
  circleAverage (fun a => circleAverage (f a) 0 R) 0 R

lemma circle_neg (f : ℂ → ℝ) (R : ℝ) :
    circleAverage (fun z => f (-z)) 0 R = circleAverage f 0 R := by
  rw [← circleAverage_neg_radius (f := f)]
  simp [circleAverage,circleMap]

lemma continuous_inner {f : ℂ → ℂ → ℝ} (hf : Continuous f.uncurry) (R : ℝ) :
    Continuous (fun a => circleAverage (f a) 0 R) := by
  simp only [circleAverage, smul_eq_mul]
  apply continuous_const.mul
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact hf.comp (show Continuous (fun p : ℂ × ℝ => (p.1, circleMap 0 R p.2)) by
    fun_prop [circleMap])

lemma continuous_angles {f : ℂ → ℂ → ℝ} (hf : Continuous f.uncurry) : Continuous (angles f) := by
  unfold angles
  simp only [circleAverage, smul_eq_mul]
  apply continuous_const.mul
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  apply continuous_const.mul
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact hf.comp (show Continuous (fun p : (ℝ × ℝ) × ℝ =>
    (circleMap 0 p.1.1 p.1.2, circleMap 0 p.1.1 p.2)) by fun_prop [circleMap])



lemma angle_mid {f g : ℂ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {R : ℝ} (hR : 0 ≤ R) :
    circleAverage (fun z => (f z + g z)/2) 0 R =
    (circleAverage f 0 R + circleAverage g 0 R)/2 := by
  have hi : CircleIntegrable f 0 R := hf.continuousOn.circleIntegrable hR
  have hj : CircleIntegrable g 0 R := hg.continuousOn.circleIntegrable hR
  rw [← circleAverage_fun_add hi hj]
  simp only [circleAverage, smul_eq_mul, intervalIntegral.integral_div]
  ring

lemma angles_mid {f g : ℂ → ℂ → ℝ} (hf : Continuous f.uncurry) (hg : Continuous g.uncurry)
    {R : ℝ} (hR : 0 ≤ R) :
    angles (fun a b => (f a b + g a b)/2) R = (angles f R + angles g R)/2 := by
  have hf' (a) : Continuous (f a) := hf.comp (continuous_const.prodMk continuous_id)
  have hg' (a) : Continuous (g a) := hg.comp (continuous_const.prodMk continuous_id)
  have he (a) := angle_mid (hf' a) (hg' a) hR
  unfold angles
  simp_rw [he]
  exact angle_mid (continuous_inner hf R) (continuous_inner hg R) hR

lemma angles_const_le {f : ℂ → ℂ → ℝ} (hf : Continuous f.uncurry) {R u : ℝ} (hR : 0 ≤ R)
    (hu : ∀ a b : ℂ, ‖a‖ = R → ‖b‖ = R → u ≤ f a b) : u ≤ angles f R := by
  have hc : CircleIntegrable (fun _ => u) 0 R :=
    continuous_const.continuousOn.circleIntegrable hR
  have hf' (a) : Continuous (f a) := hf.comp (continuous_const.prodMk continuous_id)
  unfold angles
  rw [← circleAverage_const u 0 R]
  refine circleAverage_mono hc ((continuous_inner hf R).continuousOn.circleIntegrable hR) ?_
  intro a ha
  rw [← circleAverage_const u 0 R]
  refine circleAverage_mono hc ((hf' a).continuousOn.circleIntegrable hR) ?_
  intro b hb
  exact hu a b (by simpa [Metric.mem_sphere,abs_of_nonneg hR] using ha)
    (by simpa [Metric.mem_sphere,abs_of_nonneg hR] using hb)

omit [NeZero d] in
lemma signs_cancel {f : Vec d → ℝ} (hf : Continuous f) (v w : Vec d)
    {R : ℝ} (hR : 0 ≤ R) :
    angles (fun a b => ((f (a • v + b • w) + f (-(a • v + b • w)))/2 +
      (f (a • v - b • w) + f (-(a • v - b • w)))/2)/2) R =
    angles (fun a b => f (a • v + b • w)) R := by
  let g := fun a b : ℂ => f (a • v + b • w)
  let g₁ := fun a b : ℂ => g (-a) (-b)
  let g₂ := fun a b : ℂ => g a (-b)
  let g₃ := fun a b : ℂ => g (-a) b
  have hc : Continuous g.uncurry := by unfold g; apply hf.comp; fun_prop
  have hc₁ : Continuous g₁.uncurry := by
    exact hc.comp (show Continuous (fun p : ℂ × ℂ => (-p.1,-p.2)) by fun_prop)
  have hc₂ : Continuous g₂.uncurry :=
    hc.comp (show Continuous (fun p : ℂ × ℂ => (p.1,-p.2)) by fun_prop)
  have hc₃ : Continuous g₃.uncurry :=
    hc.comp (show Continuous (fun p : ℂ × ℂ => (-p.1,p.2)) by fun_prop)
  have he₁ : angles g₁ R = angles g R := by
    unfold angles g₁
    simp_rw [circle_neg]
    exact circle_neg (fun a => circleAverage (g a) 0 R) R
  have he₂ : angles g₂ R = angles g R := by unfold angles g₂; simp_rw [circle_neg]
  have he₃ : angles g₃ R = angles g R :=
    circle_neg (fun a => circleAverage (g a) 0 R) R
  have hh : angles (fun a b => ((g a b + g₁ a b)/2 + (g₂ a b + g₃ a b)/2)/2) R =
      angles g R := by
    have hh₁ : Continuous (fun a b => (g a b + g₁ a b)/2).uncurry := (hc.add hc₁).div_const _
    have hh₂ : Continuous (fun a b => (g₂ a b + g₃ a b)/2).uncurry := (hc₂.add hc₃).div_const _
    rw [angles_mid hh₁ hh₂ hR,angles_mid hc hc₁ hR,angles_mid hc₂ hc₃ hR,he₁,he₂,he₃]
    ring
  simpa only [g₁,g₂,g₃,g,neg_smul,neg_add,sub_eq_add_neg,neg_neg] using hh
end C1.Tie
