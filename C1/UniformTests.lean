import C1.UniformMoment
import C1.SmallResidual

/-! Use a single decay rate and one absolute constant for all tests in §7. -/
noncomputable section
open Filter Real
namespace C1
open ErrorIntegral

theorem uniform_tests (hx : UniformScalar) (hy : UniformMoment) : UniformTests := by
  obtain ⟨c,C,hc,hC,hs⟩ := hx
  obtain ⟨b,B,hb,hB,hm⟩ := hy
  obtain ⟨q,Q,hq,hQ,hf⟩ := uniform_flip_small
  let u := min (c/2) (min (b/2) q)
  have hu : 0 < u := by unfold u; positivity
  have uc : 2*u ≤ c := by linarith [show u ≤ c/2 from min_le_left _ _]
  have ub : 2*u ≤ b := by
    linarith [show u ≤ b/2 from (min_le_right _ _).trans (min_le_left _ _)]
  have uq : u ≤ q := (min_le_right _ _).trans (min_le_right _ _)
  have hk : 0 < flipConstant := by linarith [flipConstant_ge]
  let K := 4*C + 4*B + 7200*Q*flipConstant
  have hk' : 0 ≤ 7200*Q*flipConstant := by positivity
  refine ⟨u,K,hu,by unfold K; positivity,?_⟩
  filter_upwards [eventually_ge_atTop 3, log_large, later_succ hs, later_succ hm, hf]
    with d hd hL hs hm hf n hn F
  cases d with
  | zero => omega
  | succ d =>
    have hd' : 2 ≤ d := by omega
    have he : 2 ≤ d+1 := by omega
    refine ⟨?_,?_,?_⟩
    · intro i x h
      have : NeZero d := ⟨by omega⟩
      obtain ⟨V⟩ := slice_exists _ (F.norm_one i)
      have hp := (F.lower i V).D_nonneg.trans (F.lower_D hd' i V)
      exact (F.restore_scalar hd' hu.le uc hC hs i x h).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (show 4*C ≤ K by unfold K; linarith) hp) (core_nonneg he u h.le))
    · intro i x h T ht hT
      exact (F.restore_moment hd' hu.le ub hB hm i x h T ht hT).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (show 4*B ≤ K by unfold K; linarith) (hs_nn T)) (sqrt_nonneg _)) (core_nonneg he u h.le))
    · intro A hA i z hz
      exact (F.flip_of_small A he hL hA hQ (F.flipSmall_mono (hf n F) hQ.le uq) i z hz).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (show 7200*Q*flipConstant ≤ K by unfold K; linarith)
          (mul_nonneg (F.size_nonneg A i) (sqrt_nonneg _))) (envelope_nonneg he u hz.le))

theorem scalar : UniformScalar := uniform_scalar uniform_boundary uniform_residual

theorem error_of_moment_formula (hi : UniformMomentFormula) : UniformError :=
  error_of_pinned scalar (uniform_pinned (uniform_tests scalar (uniform_moment scalar hi)))

end C1
