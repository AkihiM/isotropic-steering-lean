import C1.PairConditioning

/-! A density minorant on the whole bidisk containing both strips.
The affine complex dilation has Jacobian at most one, and the preimage
of either coordinate has squared modulus at most L+W+3. -/
noncomputable section
open MeasureTheory Matrix Real Set
open scoped ENNReal
namespace C1
namespace Tie

def disk (x : ℝ) := {a : ℂ | ‖a‖^2 ≤ x+2}
def minorant (x : ℝ) := exp (-(x+3)) / π
lemma disk_meas (x : ℝ) : MeasurableSet (disk x) := by unfold disk; measurability
lemma minorant_pos (x : ℝ) : 0 < minorant x := by unfold minorant; positivity

lemma affine_bound (x : ℝ) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (m : ℂ)
    (h : ∀ z : ℂ, m + (s:ℂ)*z ∈ disk x → ‖z‖^2 ≤ x+3)
    {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    ENNReal.ofReal (minorant x) * (∫⁻ z in disk x, f z) ≤
      ∫⁻ z, f (m + (s:ℂ)*z) ∂gaussianLine := by
  let g := (disk x).indicator f
  have hg : Measurable g := hf.indicator (disk_meas _)
  have hs₀ : 1 ≤ ENNReal.ofReal |(s^2)⁻¹| := by
    rw [ENNReal.one_le_ofReal,abs_of_pos (by positivity)]
    exact one_le_inv₀ (by positivity) |>.mpr (by nlinarith)
  have he : (∫⁻ z in disk x, f z) ≤ ∫⁻ z, g (m + (s:ℂ)*z) := by
    have h₁ := lintegral_map (μ := volume) (hg.comp (measurable_const_add m))
      (measurable_const_smul (α := ℂ) s)
    rw [Measure.map_addHaar_smul _ hs.ne',Complex.finrank_real_complex,lintegral_smul_measure] at h₁
    have h₂ := lintegral_map (μ := volume) hg (measurable_const_add m)
    rw [(measurePreserving_add_left volume m).map_eq] at h₂
    rw [← lintegral_indicator (disk_meas _)]
    change (∫⁻ z, g z) ≤ ∫⁻ z, g (m + s • z)
    rw [h₂]
    exact (le_mul_of_one_le_left' hs₀).trans_eq h₁
  refine (mul_le_mul_right he _).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,gaussianLine,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (g := fun z : ℂ => f (m+(s:ℂ)*z)) (by fun_prop)]
  refine lintegral_mono fun z => ?_
  simp only [Pi.mul_apply,g]
  by_cases hz : m + (s:ℂ)*z ∈ disk x
  · rw [Set.indicator_of_mem hz]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (Real.exp_le_exp.mpr (neg_le_neg (h z hz))) pi_pos.le)) _
  · rw [Set.indicator_of_notMem hz,mul_zero]
    exact zero_le

lemma first_bound (x : ℝ) {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    ENNReal.ofReal (minorant x) * (∫⁻ z in disk x, f z) ≤ ∫⁻ z, f z ∂gaussianLine := by
  have h (z : ℂ) : 0 + ((1:ℝ):ℂ)*z ∈ disk x → ‖z‖^2 ≤ x+3 := by
    simp only [disk,Complex.ofReal_one,one_mul,zero_add,Set.mem_ofPred_eq]
    intro hz; linarith
  simpa using affine_bound x one_pos le_rfl 0 h hf

lemma preimage_bound {x c s : ℝ} {a z : ℂ} (hc : 0 ≤ c) (hc' : c ≤ 1/4)
    (hs : s^2 = 1-c^2) (hs₀ : 0 ≤ s) (ht : 8*c*(x+2) ≤ 1)
    (ha : ‖a‖ ≤ c*√(x+2)) (hz : a + (s:ℂ)*z ∈ disk x) :
    ‖z‖^2 ≤ x+3 := by
  change ‖a + (s:ℂ)*z‖^2 ≤ x+2 at hz
  have hx : 0 ≤ x+2 := (sq_nonneg _).trans hz
  have hh : ‖a + (s:ℂ)*z‖ ≤ √(x+2) := (le_sqrt_of_sq_le hz)
  have he : s * ‖z‖ ≤ (1+c) * √(x+2) := by
    have h := norm_sub_le (a+(s:ℂ)*z) a
    rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs₀] at h
    linarith only [h,hh,ha]
  have hq := pow_le_pow_left₀ (mul_nonneg hs₀ (norm_nonneg _)) he 2
  rw [mul_pow,mul_pow,hs,sq_sqrt hx] at hq
  have h₁ : 0 < 1-c^2 := by nlinarith
  apply (mul_le_mul_iff_right₀ h₁).mp
  refine hq.trans ?_
  have hu : c^2 ≤ c := by nlinarith
  linarith only [ht,mul_le_mul_of_nonneg_right hu hx,hu,hc']

end Tie
namespace Frame
open Tie
variable {d n : ℕ} (F : Frame d n)

theorem density_lower {i j : Fin n} (h : F.correlation i j ≤ tau d)
    {W : ℝ} (hL : 8 ≤ log d) (hWL : W+2 ≤ log d)
    {f : ℂ → ℂ → ℝ≥0∞} (hf : Measurable f.uncurry) :
    ENNReal.ofReal (minorant (log d + W)) ^ 2 *
      (∫⁻ a in disk (log d+W), ∫⁻ b in disk (log d+W), f a b) ≤
      ∫⁻ a, ∫⁻ z, f a (F.secondCoord i j a z) ∂gaussianLine ∂gaussianLine := by
  let x := log d + W
  have hc := h.trans (tau_small hL).2.1
  have hc₀ : 0 ≤ F.correlation i j := norm_nonneg _
  have hp : 0 < 1 - F.correlation i j ^ 2 := by nlinarith
  have hs : 0 < F.noiseScale i j := Real.sqrt_pos.mpr hp
  have hs₁ : F.noiseScale i j ≤ 1 := Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))
  have ht : 8 * F.correlation i j * (x+2) ≤ 1 := by
    unfold x
    linarith only [mul_le_mul_of_nonneg_left hWL hc₀,
      mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ log d),(tau_small hL).2.2,
      mul_nonneg hc₀ (by linarith : 0 ≤ log d)]
  have hm : Measurable (fun a => ∫⁻ z, f a (F.secondCoord i j a z) ∂gaussianLine) := by
    have hu : Measurable (fun p : ℂ × ℂ => f p.1 (F.secondCoord i j p.1 p.2)) :=
      hf.comp (show Measurable (fun p : ℂ × ℂ => (p.1,F.secondCoord i j p.1 p.2)) by
        unfold secondCoord; fun_prop)
    exact hu.lintegral_prod_right'
  rw [sq,mul_assoc]
  refine le_trans ?_ (first_bound (log d + W) hm)
  refine mul_le_mul_right ?_ _
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' (disk_meas _)
  intro a ha
  have hv : ‖(star (F.v j) ⬝ᵥ F.v i) * a‖ ≤ F.correlation i j * √(x+2) := by
    rw [norm_mul,F.correlation_symm i j]
    exact mul_le_mul_of_nonneg_left (le_sqrt_of_sq_le ha) (norm_nonneg _)
  have hm' : Measurable (f a) := hf.comp (measurable_const.prodMk measurable_id)
  exact affine_bound x hs hs₁ _ (fun z =>
    preimage_bound hc₀ hc (Real.sq_sqrt hp.le) hs.le ht hv) hm'
end Frame
end C1
