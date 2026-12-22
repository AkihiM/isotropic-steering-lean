import C1.WindowTailSum

/-! Explicit uniform bounds for the two high-coordinate windows. -/
noncomputable section
open MeasureTheory Real Filter Finset
open scoped Topology
namespace C1.WindowTail

theorem base_limit (B : ℝ) : Tendsto (fun L ↦ base L B) atTop (𝓝 (exp (-B))) := by
  have h : Tendsto (fun L : ℝ ↦ 8/L^3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 3 ≠ 0))
  have h₁ : Tendsto (fun L : ℝ ↦ exp (8/L^3 - B)) atTop (𝓝 (exp (-B))) := by
    simpa only [zero_sub] using (h.sub_const B).rexp
  have h₂ : Tendsto (fun L : ℝ ↦ L^8 * exp (1-L/32)) atTop (𝓝 0) := by
    have ht : Tendsto (fun L : ℝ ↦ L/32) atTop atTop :=
      tendsto_id.atTop_div_const (by norm_num)
    have hh := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 8).comp ht
    have he (L : ℝ) : L^8 * exp (1-L/32) =
        (32^8 * exp 1) * ((L/32)^8 * exp (-(L/32))) := by
      rw [sub_eq_add_neg,exp_add]
      ring
    simp_rw [he]
    simpa [Function.comp_def] using hh.const_mul (32^8 * exp 1)
  simpa [base] using h₁.add h₂

theorem included_limit (B : ℝ) :
    Tendsto (fun d : ℕ ↦ included (log d) B) atTop (𝓝 (exp (-B))) := by
  have h : Tendsto (fun L : ℝ ↦ 32 * exp 1 / L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  simpa [included, Function.comp_def] using
    ((base_limit B).add h).comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem omitted_limit (B K : ℝ) :
    Tendsto (fun d : ℕ ↦ omitted (log d) B K) atTop (𝓝 (exp (-B) + 4*exp (1-K/16))) := by
  exact ((base_limit B).add_const (4*exp (1-K/16))).comp
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem window_requirements {K B : ℝ} (hK : 256 ≤ K) (hB : 8 ≤ B) :
    ∀ᶠ d : ℕ in atTop, 0 < d ∧ 4 ≤ log d ∧ B ≤ log d ∧ 2*K ≤ log d ∧
      included (log d) B + omitted (log d) B K ≤ 1/2 := by
  have hb : exp (-B) ≤ 1/9 := by
    rw [exp_neg,← one_div,div_le_div_iff₀ (exp_pos _) (by norm_num)]
    linarith [add_one_le_exp B]
  have hk : exp (1-K/16) ≤ 1/16 := by
    rw [← neg_sub,exp_neg,← one_div,div_le_div_iff₀ (exp_pos _) (by norm_num)]
    linarith [add_one_le_exp (K/16-1)]
  have he : exp (-B) + (exp (-B) + 4 * exp (1-K/16)) < 1/2 := by linarith
  have hL := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, hL.eventually (eventually_ge_atTop 4),
      hL.eventually (eventually_ge_atTop B), hL.eventually (eventually_ge_atTop (2*K)),
      ((included_limit B).add (omitted_limit B K)).eventually (gt_mem_nhds he)]
    with d hd h4 hL1 hL2 h3 using ⟨hd,h4,hL1,hL2,le_of_lt h3⟩

end C1.WindowTail

namespace C1.Frame
open WindowTail
theorem window_included_small {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ B : ℝ in atTop, ∀ᶠ d : ℕ in atTop,
      ∀ {n : ℕ} (F : Frame d n) (i : Fin n) (p : Fin n → ℝ), (∀ j, 0 ≤ p j) →
        F.WindowLaw p B i → ∑ j, F.w j * (1-F.ov i j) * p j ≤ ε := by
  filter_upwards [eventually_ge_atTop 0,
    tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds he)] with B hB hh
  have hL := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, hL.eventually (eventually_ge_atTop 4),
    hL.eventually (eventually_ge_atTop B), (included_limit B).eventually (gt_mem_nhds hh)]
    with d hd h4 hL1 hc n F i p hp h
  exact (F.window_included p hp h hB h4 hL1 hd).trans (le_of_lt hc)

end C1.Frame
