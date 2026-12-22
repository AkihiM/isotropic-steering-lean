import C1.Sample
import C1.ErrorIntegral

/-! From the scalar comparison in §6 to the mean error in X. The tail is
used in place of the distribution function. Their absolute errors agree. -/
noncomputable section
open MeasureTheory Set Real
namespace C1
open ErrorIntegral
variable {d n : ℕ}

def rightTail (d : ℕ) (f : Vec d → ℝ) (x : ℝ) := (gaussian d).real {g | x < f g}

lemma rightTail_integrable (f : Vec d → ℝ) (hf : Integrable f (gaussian d))
    (h0 : ∀ g, 0 ≤ f g) : IntegrableOn (rightTail d f) (Ioi 0) := by
  by_cases h : (∫ g, f g ∂gaussian d) = 0
  · have hz := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ h0) hf).mp h
    refine (integrable_zero _ _ _).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have he : {g | t < f g} =ᵐ[gaussian d] (∅ : Set (Vec d)) := by
      filter_upwards [hz] with g hg
      simp [show f g = 0 from hg, not_lt.mpr (mem_Ioi.mp ht).le]
    rw [rightTail, measureReal_congr he, measureReal_empty]
    rfl
  · apply Integrable.of_integral_ne_zero
    rw [hf.integral_eq_integral_meas_lt (ae_of_all _ h0)] at h
    exact h

namespace Frame
variable [NeZero n] (F : Frame d n)
def tail (x : ℝ) := ∑ S, Volume.prob F.v F.w S * rightTail d (F.selectedX S) x

lemma tail_int : IntegrableOn F.tail (Ioi 0) :=
  integrable_finsetSum _ fun S _ =>
    (rightTail_integrable _ (F.integrable_selectedX S) (fun _ => sq_nonneg _)).const_mul _

lemma tail_mean : (∫ t in Ioi 0, F.tail t) = F.sampleMean F.selectedX := by
  have hi (S) := rightTail_integrable _ (F.integrable_selectedX S) (fun _ => sq_nonneg _)
  unfold tail sampleMean
  rw [integral_finsetSum _ (fun S _ => (hi S).const_mul _)]
  apply Finset.sum_congr rfl
  intro S _
  rw [integral_const_mul, (F.integrable_selectedX S).integral_eq_integral_meas_lt
    (ae_of_all _ fun g => sq_nonneg _)]
  rfl

/-- Comparison input in dimension d. The additional factor 1+(1+x)/√d
is harmless and is already included in the integrable majorant. -/
def ScalarEstimate (c C : ℝ) : Prop :=
  ∀ x : ℝ, 0 < x →
    |F.tail x - (1 - (1 - exp (-x)) ^ d)| ≤ C * F.D * integrand c 2 0 d x

lemma scalar_error (hd : 2 ≤ d) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (h : F.ScalarEstimate c C) :
    |F.sampleMean F.selectedX - H d| ≤ C * F.D * (4 * coeff c 2 0 / log d) := by
  have : NeZero d := ⟨by omega⟩
  have hpos : 0 < H d := by
    unfold H
    exact Finset.sum_pos (fun i _ => by positivity) Finset.univ_nonempty
  have hi : IntegrableOn (fun t : ℝ => 1 - (1 - exp (-t))^d) (Ioi 0) := by
    apply Integrable.of_integral_ne_zero
    rw [integral_exp_max_tail]
    exact hpos.ne'
  have he := estimate hc 2 0 hd
  rw [← F.tail_mean, ← integral_exp_max_tail, ← integral_sub F.tail_int hi]
  refine (abs_integral_le_integral_abs).trans ?_
  have hm := integral_mono_ae (F.tail_int.sub hi).abs (he.1.const_mul (C * F.D))
    (show (fun t => |(F.tail - fun t : ℝ => 1 - (1 - exp (-t)) ^ d) t|) ≤ᵐ[volume.restrict (Ioi 0)]
      (fun t => C * F.D * integrand c 2 0 d t) from by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact h t ht)
  rw [integral_const_mul] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left he.2 (mul_nonneg hC F.D_nonneg))

end Frame
end C1
