import C1.FlipWeight
import C1.Compression

/-! Control of the flip sum by the square root of the row defect. -/
noncomputable section
open Real Finset
namespace C1.Frame
open ErrorIntegral
variable {d n : ℕ} (F : Frame d n)

lemma row_thin (hd : 2 ≤ d) (hL : 2 ≤ log d) {x : ℝ} (hx : 0 < x) (i : Fin n) :
    ∑ j, F.w j * thin (rho d x) (F.corr i j) ≤ √(d:ℝ) * √(F.defect i) := by
  let v j := thin (rho d x) (F.corr i j)
  have hb : ∑ j, F.w j * (v j)^2 ≤ F.defect i := by
    apply sum_le_sum
    intro j _
    unfold v thin
    split
    next h =>
      have hr := (rho_range hd hx.le).2
      have hr' : F.corr i j ≤ 1/10 :=
        h.trans ((le_mul_of_one_le_left (rho_range hd hx.le).1.le (by linarith : 1 ≤ 1+x)).trans hr)
      have hp : 0 ≤ F.corr i j := sqrt_nonneg _
      have hq : F.ov i j ≤ 1/4 := by rw [← F.corr_sq]; nlinarith
      rw [F.corr_sq, min_eq_left (by nlinarith : 1 ≤ log d*(1-F.ov i j)), mul_one]
    · simp only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]
      exact F.term_nonneg i j
  have h := sum_mul_sq_le_sq_mul_sq univ (fun j => √(F.w j)) (fun j => √(F.w j) * v j)
  simp only [← mul_assoc, ← sq, mul_pow, Real.sq_sqrt (F.pos _).le, F.sum_w] at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt (F.defect_nonneg _)]
  exact h.trans (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))

theorem flip_row (hd : 2 ≤ d) (hL : 2 ≤ log d) {x : ℝ} (hx : 0 < x) (i : Fin n) :
    (∑ j, F.compressedWeight i j * flipRate d x (F.corr i j)) ≤
    flipConstant * (1+m d x) * delta d x * √(F.defect i) := by
  let A := (1+x)*x*exp (-x)
  let C := flipConstant * delta d x
  have ha : 0 ≤ A := by unfold A; positivity
  have hδ := delta_nonneg hd hx.le
  have hk : 1 ≤ flipConstant := by linarith [flipConstant_ge]
  have hc : 0 ≤ C := mul_nonneg (by linarith) hδ
  have hh (j : Fin n) : F.compressedWeight i j * flipRate d x (F.corr i j) ≤
      A * (F.w j * thin (rho d x) (F.corr i j)) +
      C * (F.w j * F.ov i j * min 1 (log d * (1-F.ov i j))) := by
    unfold compressedWeight flipRate thin
    have hp : 0 ≤ F.corr i j := sqrt_nonneg _
    have hw := (F.pos j).le
    split
    next hr =>
      refine le_add_of_le_of_nonneg ?_ (mul_nonneg hc (F.term_nonneg _ _))
      refine (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hw
        (sub_le_self _ (F.ov_nonneg _ _))) (by positivity)).trans_eq ?_
      unfold A; ring
    next hr =>
      rw [mul_zero,mul_zero,zero_add,← F.corr_sq]
      refine (le_of_eq (mul_assoc _ _ _)).trans ?_
      refine (mul_le_mul_of_nonneg_left
        (flip_large hd hL hx hp (F.corr_le_one i j) (not_le.mp hr)) hw).trans_eq ?_
      unfold C; ring
  refine (sum_le_sum (s := univ) (fun j _ => hh j)).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have hb := mul_le_mul_of_nonneg_left (F.row_thin hd hL hx i) ha
  have hd' : F.defect i ≤ √(F.defect i) := by
    nlinarith only [Real.sq_sqrt (F.defect_nonneg i),sqrt_nonneg (F.defect i),
      Real.sqrt_le_one.mpr (F.defect_le_one i)]
  refine (add_le_add hb (mul_le_mul_of_nonneg_left hd' hc)).trans ?_
  rw [← mul_assoc A]
  have hl : A * √(d:ℝ) ≤ flipConstant * (m d x * delta d x) :=
    (flip_small hd hx).trans (le_mul_of_one_le_left (mul_nonneg (by unfold m; positivity) hδ) hk)
  refine (add_le_add (mul_le_mul_of_nonneg_right hl (sqrt_nonneg _)) le_rfl).trans_eq ?_
  unfold C; ring

end C1.Frame
