import C1.PairLengths

/-! Exact shift for two prescribed coordinates. Its displacement is
estimated by applying the Hilbert–Schmidt error in the approximate
projection to the exact shift itself. This bypasses explicit inversion
of a two by two matrix in the estimates. -/
noncomputable section
open Matrix Real
namespace C1.Frame
open Tie
variable {d n : ℕ} (F : Frame d n)

def pairCoordinates (i j : Fin n) (a b : ℂ) (k : ({i,j} : Finset (Fin n))) :=
  if k.val = i then a else b

def pairShift (i j : Fin n) (a b : ℂ) :=
  Volume.columns F.v {i,j} *ᵥ
    ((Volume.gram F.v {i,j})⁻¹ *ᵥ pairCoordinates i j a b)

lemma shift_killed {i j : Fin n} (h : F.correlation i j < 1) (a b : ℂ) :
    F.pairQ i j *ᵥ F.pairShift i j a b = 0 := by
  rw [pairShift,pairQ,mulVec_mulVec,Volume.Q_kills _ _ (F.gram_pair_unit h),Matrix.zero_mulVec]

lemma shift_values {i j : Fin n} (h : F.correlation i j < 1) (a b : ℂ) :
    star (F.v i) ⬝ᵥ F.pairShift i j a b = a ∧ star (F.v j) ⬝ᵥ F.pairShift i j a b = b := by
  have he : (Volume.columns F.v {i,j})ᴴ *ᵥ F.pairShift i j a b = pairCoordinates i j a b := by
    rw [pairShift,mulVec_mulVec,← Volume.gram_columns,mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (F.gram_pair_unit h)),one_mulVec]
  have hi := congrFun he ⟨i,by simp⟩
  have hj := congrFun he ⟨j,by simp⟩
  simpa only [pairCoordinates, (F.pair_distinct h).symm, ↓reduceIte] using! And.intro hi hj

lemma shift_unique {i j : Fin n} {v : Vec d} {a b : ℂ}
    (hi : star (F.v i) ⬝ᵥ v = a) (hj : star (F.v j) ⬝ᵥ v = b) (hq : F.pairQ i j *ᵥ v = 0) :
    v = F.pairShift i j a b := by
  have he : (Volume.columns F.v {i,j})ᴴ *ᵥ v = pairCoordinates i j a b := by
    funext k
    change star (F.v k.val) ⬝ᵥ v = _
    unfold pairCoordinates
    split_ifs with h
    · rw [h,hi]
    · have hh : k.val = j := by simpa only [Finset.mem_insert, Finset.mem_singleton, h, false_or] using k.property
      rw [hh,hj]
  rw [pairQ,Volume.Q,sub_mulVec,one_mulVec,← mulVec_mulVec,he,← mulVec_mulVec] at hq
  exact sub_eq_zero.mp hq

lemma shift_projection_error {i j : Fin n} (h : F.correlation i j < 1) (a b : ℂ) :
    len (F.pairShift i j a b - (a • F.v i + b • F.v j)) ≤
      2 * F.correlation i j * len (F.pairShift i j a b) := by
  let u := F.pairShift i j a b
  have he : F.tieGap i j *ᵥ u = u - (a • F.v i + b • F.v j) := by
    simp only [u,tieGap,sub_mulVec,one_mulVec,F.shift_killed h,proj_mul,
      (F.shift_values h a b).1,(F.shift_values h a b).2]
    abel
  rw [← he]
  exact (len_apply _ _).trans (mul_le_mul_of_nonneg_right (F.pairQ_error h) (len_nn _))

lemma combo_le (i j : Fin n) (a b : ℂ) : len (a • F.v i + b • F.v j) ≤ ‖a‖ + ‖b‖ := by
  refine (len_add _ _).trans_eq ?_
  rw [len_smul,len_smul,len_unit (F.norm_one i),len_unit (F.norm_one j),mul_one,mul_one]

lemma shift_length {i j : Fin n} (h : F.correlation i j ≤ 1/4) (a b : ℂ) :
    len (F.pairShift i j a b) ≤ 2 * (‖a‖ + ‖b‖) := by
  let u := F.pairShift i j a b
  let v := a • F.v i + b • F.v j
  have hi : len u ≤ len (u-v) + len v := by simpa using len_add (u-v) v
  have he := F.shift_projection_error (show F.correlation i j < 1 by linarith) a b
  change len (u-v) ≤ 2 * F.correlation i j * len u at he
  have hv : len v ≤ ‖a‖ + ‖b‖ := F.combo_le i j a b
  change len u ≤ _
  linarith only [hi,he,hv,mul_le_mul_of_nonneg_right h (len_nn u)]

lemma shift_displacement {i j : Fin n} (h : F.correlation i j ≤ 1/4) {a b x y : ℂ}
    {L t : ℝ} (hL : 1 ≤ L) (hx : ‖x‖ ≤ 2*√L) (hy : ‖y‖ ≤ 2*√L)
    (hax : √L * ‖x-a‖ ≤ t) (hby : √L * ‖y-b‖ ≤ t) :
    √L * len (F.pairShift i j x y - (a • F.v i + b • F.v j)) ≤
      16 * F.correlation i j * L + 2 * t := by
  let u := F.pairShift i j x y
  let v := a • F.v i + b • F.v j
  let w := x • F.v i + y • F.v j
  have hh := F.shift_projection_error (show F.correlation i j < 1 by linarith) x y
  have h₁ : len u ≤ 8 * √L := (F.shift_length h x y).trans (by linarith only [hx,hy])
  have h₂ : √L * len (u-w) ≤ 16 * F.correlation i j * L := by
    refine (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left h₁
      (show 0 ≤ 2 * F.correlation i j from mul_nonneg (by norm_num) (norm_nonneg _))))
      (sqrt_nonneg _)).trans_eq ?_
    linear_combination (16 * F.correlation i j) * Real.sq_sqrt (zero_le_one.trans hL)
  have h₃ : √L * len (w-v) ≤ 2 * t := by
    rw [show w-v = (x-a) • F.v i + (y-b) • F.v j by
      unfold w v; rw [sub_smul,sub_smul]; abel]
    refine (mul_le_mul_of_nonneg_left (F.combo_le _ _ _ _) (sqrt_nonneg _)).trans ?_
    linarith only [hax,hby]
  have h₄ : len (u-v) ≤ len (u-w) + len (w-v) := by simpa using len_add (u-w) (w-v)
  refine (mul_le_mul_of_nonneg_left h₄ (sqrt_nonneg _)).trans ?_
  rw [mul_add]
  exact add_le_add h₂ h₃

end C1.Frame
