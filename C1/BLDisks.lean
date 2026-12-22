import C1.BLCutoff

/-! Simultaneous exceedance bound, using the positive smooth majorants.
All centers and radii may be different. -/
noncomputable section
open Matrix MeasureTheory Real Finset
namespace C1.BL
variable {d n : ℕ}

theorem disks (v : Fin n → Vec d) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hu : ∀ i, w i ≠ 0 → mass (v i) = 1)
    (hb : ∀ g : Vec d, ∑ i, w i * ‖score (v i) g‖^2 ≤ mass g)
    (c : Fin n → ℂ) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    {A : ℝ} (hA : 0 ≤ A) {f : Vec d → ℝ}
    (hf : ∀ g, f g ≤ A * exp (-(∑ i, if x i < ‖score (v i) g - c i‖^2 then w i else 0))) :
    (∫ g, f g ∂gaussian d) ≤ A * exp (-(∑ i, w i * (exp (-(x i+2))/4))) := by
  by_cases hi : Integrable f (gaussian d)
  swap
  · rw [integral_undef hi]
    positivity
  choose T hlo ht he using fun i => cutoff (c i) (hx i)
  let F : Family d n := ⟨v,w,hw,hu,hb,T⟩
  have hJ (g) : F.J 0 g = exp (∑ i, w i * log ((T i).f (score (v i) g))) := by
    simp [F,Family.J,Family.total,Test.P,mix]
  have hl (g) : f g ≤ A * F.J 0 g := by
    refine (hf g).trans ?_
    rw [hJ,← sum_neg_distrib]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr (sum_le_sum fun i _ => ?_)) hA
    split
    · have h1 : -1 ≤ log ((T i).f (score (v i) g)) := by
        apply (le_log_iff_exp_le (lt_of_lt_of_le (by norm_num) (hlo i _))).mpr
        refine le_trans ?_ (hlo i _)
        rw [exp_neg,← one_div,div_le_div_iff₀ (exp_pos _) (by norm_num)]
        linarith [add_one_le_exp 1]
      simpa using mul_le_mul_of_nonneg_left h1 (hw i)
    · next h =>
      rw [ht i _ (not_lt.mp h),log_one,mul_zero,neg_zero]
  refine (integral_mono hi ((F.J_int 0).const_mul A) hl).trans ?_
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ hA
  simp_rw [hJ]
  refine F.inequality.trans (exp_le_exp.mpr ?_)
  rw [← sum_neg_distrib]
  exact sum_le_sum fun i _ => by simpa using mul_le_mul_of_nonneg_left (he i) (hw i)

end C1.BL
