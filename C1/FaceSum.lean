import C1.FaceApprox

/-! Assembly of the centered boundary sum by weighted Cauchy–Schwarz. -/
noncomputable section
open Real Matrix Finset MeasureTheory
namespace C1.Frame
open ErrorIntegral Tie
variable {d n : ℕ} [NeZero d] (F : Frame d n)

lemma sum_defect_w : (∑ i, F.w i * F.defect i) = d * F.D := by
  rw [D,mul_sum]
  exact sum_congr rfl fun i _ => by
    rw [← mul_assoc,p,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne d))]

lemma sum_radRow (T : Mat d) :
    ∑ i, F.w i * F.radRow T i ≤ 2 * hs T * √(d:ℝ) * √F.D := by
  let b i := √(F.defect i) + √F.D
  have hb : ∑ i, F.w i * (b i)^2 ≤ 4 * (d:ℝ) * F.D := by
    calc
      _ ≤ ∑ i, F.w i * (2*F.defect i + 2*F.D) := by
        refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (F.pos i).le
        unfold b
        nlinarith only [sq_nonneg (√(F.defect i) - √F.D),sq_sqrt (F.defect_nonneg i),
          sq_sqrt F.D_nonneg]
      _ = _ := by
        simp only [mul_add,sum_add_distrib,← sum_mul,mul_left_comm (F.w _) 2,
          ← mul_sum,F.sum_defect_w,F.sum_w]
        ring
  have he : ∑ i, F.w i * (len (T *ᵥ F.v i))^2 = (hs T)^2 := by
    simp_rw [len_sq,mass_mul]
    rw [F.sum_quad,hs_sq_trace]
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun i => √(F.w i)*len (T *ᵥ F.v i))
    (fun i => √(F.w i)*b i)
  have hp (i) : √(F.w i)*len (T *ᵥ F.v i) * (√(F.w i)*b i) = F.w i * F.radRow T i := by
    rw [mul_mul_mul_comm,← sq,sq_sqrt (F.pos i).le]; rfl
  simp only [hp,mul_pow,Real.sq_sqrt (F.pos _).le,he] at hc
  have hn := hs_nn T
  apply le_of_sq_le_sq _ (by positivity)
  refine hc.trans ((mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans_eq ?_)
  rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt F.D_nonneg]; ring

variable [NeZero n]

lemma moment_sum (hd : 2 ≤ d) (hL : 2 ≤ log d) (hm : F.MomentFormula)
    {c C K : ℝ} (hC : 0 < C) (hK : 0 ≤ K) (h : F.FlipSmall c C)
    (hs : F.RestoredScalar c K) (T : Mat d) (ht : T.IsHermitian) {x : ℝ} (hx : 0 < x) :
    |F.diskMoment x T + x*exp (-x)*(1-exp (-x))^(d-1)*tr T| ≤
      exp (-x) * (faceCoeff C K*(1+x)*core c d x * (2*C1.hs T*√(d:ℝ)*√F.D)) := by
  obtain ⟨hi,he⟩ := hm x hx T ht
  let r i := circleAverage (F.faceAmount T i x) 0 (√x)
  let s i := F.w i * (x * quad T (F.v i) * (1-exp (-x))^(d-1))
  have hq : ∑ i, s i = x * tr T * (1-exp (-x))^(d-1) := by
    rw [← F.sum_quad T, mul_sum, sum_mul]
    exact sum_congr rfl fun i _ => by unfold s; ring
  have heq : F.diskMoment x T + x*exp (-x)*(1-exp (-x))^(d-1)*tr T =
      -exp (-x) * ∑ i, (r i-s i) := by
    rw [he,sum_sub_distrib,hq]; unfold r; ring
  rw [heq,abs_mul,abs_neg,abs_of_pos (exp_pos _)]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (fun i _ => F.face_average hd hL T hC hK h hs i hx (hi i))).trans ?_)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (F.sum_radRow T)
    (mul_nonneg (mul_nonneg (faceCoeff_nn hC.le hK) (by positivity)) (core_nonneg hd c hx.le))

end C1.Frame
