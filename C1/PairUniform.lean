import C1.PairEstimate

/-! Choice of absolute constants in §4. The two small parameters can be
taken equal, ε = δ = exp(1-W/2), for a sufficiently large fixed W. -/
noncomputable section
open Real Filter
open scoped Topology
namespace C1.Frame
open Tie

lemma select_window :
    ∃ W ε : ℝ, 0 ≤ W ∧ 0 < ε ∧ ε ≤ 1 ∧ exp (1-W) < ε^2 ∧
      96 * remainder W ε ε ≤ stripLeading W := by
  let f := fun t : ℝ => 96 * remainder (2*t) (exp (1-t)) (exp (1-t)) *
    (4 * coefficient * (1+2*t))
  have ht : Tendsto f atTop (𝓝 0) := by
    let p := fun k : ℕ => fun t : ℝ => t^k * exp (-t)
    have hp (k) : Tendsto (p k) atTop (𝓝 0) := tendsto_pow_mul_exp_neg_atTop_nhds_zero k
    have he (t : ℝ) : f t = 96 * 4 * coefficient * exp 1 *
        (2949 * p 0 t + 9994 * p 1 t + 8192 * p 2 t) := by
      unfold f remainder p
      rw [sub_eq_add_neg,exp_add]
      ring
    simp_rw [show f = _ from funext he]
    simpa only [mul_zero,add_zero] using
      ((((hp 0).const_mul 2949).add ((hp 1).const_mul 9994)).add
        ((hp 2).const_mul 8192)).const_mul (96 * 4 * coefficient * exp 1)
  obtain ⟨t,ht₁,ht₂⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (ht.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)))).exists
  refine ⟨2*t,exp (1-t),by linarith,exp_pos _,exp_le_one_iff.mpr (by linarith),?_,?_⟩
  · rw [sq,← exp_add,exp_lt_exp]; linarith
  · rw [stripLeading,le_div_iff₀ (show 0 < 4 * coefficient * (1+2*t) from
      mul_pos (by linarith [coefficient_le]) (by linarith))]
    exact ht₂.le

lemma scale_limit : Tendsto (fun d : ℕ => 4096 * tau d * log d) atTop (𝓝 0) := by
  have hl := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h : Tendsto (fun d : ℕ => 4096/(log d)^3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp hl)
  refine h.congr' ?_
  filter_upwards [hl.eventually (eventually_gt_atTop 0)] with d hd
  change 0 < log d at hd
  unfold tau
  field_simp

/-- Uniform local pair estimates with coefficients usable directly by
`gain_pair_eventually`. -/
theorem uniform_pairs :
    ∃ a b C : ℝ, 0 < a ∧ 0 ≤ b ∧ 96*b ≤ a ∧ 0 ≤ C ∧
      ∀ᶠ d : ℕ in atTop, ∀ (n : ℕ) [NeZero n] (F : Frame d n) (B : Fin n → Mat d),
        F.Centered B → F.PairEstimate B a b C := by
  obtain ⟨W,ε,hW,hε,hε',he,hr⟩ := select_window
  have hs : 0 < stripFactor W ε := by unfold stripFactor; positivity
  have hh : 0 < coefficient := by linarith [coefficient_le]
  refine ⟨stripFactor W ε * stripLeading W,stripFactor W ε * remainder W ε ε,
    stripFactor W ε * 2056,mul_pos hs (by unfold stripLeading; positivity),
    mul_nonneg hs.le (by unfold remainder; positivity),?_,by positivity,?_⟩
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hr hs.le
  have hl := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,hl.eventually (eventually_ge_atTop 8),
    hl.eventually (eventually_ge_atTop (W+2)),(exclusion_limit W).eventually (gt_mem_nhds he),
    scale_limit.eventually (gt_mem_nhds hε)] with d hd hL hWL he' ht n hn F B hB
  have : NeZero d := ⟨hd.ne'⟩
  exact F.pair_estimate B hB hL hW hWL hε hε' hε hε' he'.le ht.le

/-- §4 `G ≳ R`, with a dimension-independent positive constant. -/
theorem pair_gain_uniform :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ d : ℕ in atTop, ∀ (n : ℕ) [NeZero n] (F : Frame d n)
      (B : Fin n → Mat d), F.Centered B → a * F.R B ≤ F.G B := by
  obtain ⟨a,b,C,ha,hb,hb',hC,h⟩ := uniform_pairs
  refine ⟨a/24, by positivity, ?_⟩
  filter_upwards [h,gain_pair_eventually ha hb hb' hC] with d he hg n hn F B hB
  exact hg n F B hB (he n F B hB)
end C1.Frame
