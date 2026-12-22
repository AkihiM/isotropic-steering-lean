import C1.PairShift

/-! Bounds on the deterministic and linear coefficients of the ideal
tie. They retain the small off-diagonal component of each frame entry. -/
noncomputable section
open Matrix Real
namespace C1.Frame
open Tie
variable {d n : ℕ} (F : Frame d n) (B : Fin n → Mat d)

lemma pairA_hs (i j : Fin n) : hs (pairA B i j) ≤ F.pairU B i j :=
  (hs_sub _ _).trans (add_le_add (F.hs_le_size B i) (F.hs_le_size B j))

lemma pairA_diag (i j : Fin n) :
    |F.tieSlope B i j| ≤ 2 * F.pairU B i j := by
  rw [two_mul,tieSlope]
  exact (abs_add_le _ _).trans (add_le_add
    ((quad_le_hs _ _ (F.norm_one i)).trans (F.pairA_hs B i j))
    ((quad_le_hs _ _ (F.norm_one j)).trans (F.pairA_hs B i j)))

lemma pairU_beta (i j : Fin n) : |F.beta B i - F.beta B j| ≤ F.pairU B i j := by
  refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;>
    exact (le_add_of_nonneg_right (hs_nn _)).trans (le_add_of_nonneg_right
      (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)))

lemma pairU_off (i j : Fin n) :
    √(log d) * (F.offLength B i + F.offLength B j) ≤ F.pairU B i j := by
  rw [mul_add]
  exact add_le_add (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (hs_nn _)))
    (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (hs_nn _)))

lemma mixed_at (hB : F.Centered B) (i j : Fin n) (a b : ℂ) :
    |lin (pairA B i j *ᵥ (a • F.v i)) (b • F.v j)| ≤ ‖a‖ * ‖b‖ * F.pairE B i j := by
  have he : lin (pairA B i j *ᵥ (a • F.v i)) (b • F.v j) =
      lin (a • F.v i) (B i *ᵥ (b • F.v j)) - lin (B j *ᵥ (a • F.v i)) (b • F.v j) := by
    rw [pairA,sub_mulVec,lin,star_sub,sub_dotProduct,star_mulVec (B i),← dotProduct_mulVec,
      (hB.1 i).eq,Complex.sub_re]
    rfl
  rw [he]
  refine (abs_sub _ _).trans ((add_le_add (lin_le _ _) (lin_le _ _)).trans_eq ?_)
  simp only [mulVec_smul,len_smul,len_unit (F.norm_one _),mul_one]
  unfold pairE len
  ring

lemma tie_offset_upper (hB : F.Centered B) {i j : Fin n} (h : F.correlation i j < 1)
    {W r : ℝ} (hL : 1 ≤ log d) (hr : log d ≤ r) (hR : r ≤ log d + W + 1)
    (hr' : r ≤ 2 * log d) {a b : ℂ} (ha : ‖a‖^2 = r) (hb : ‖b‖^2 = r) :
    |tr (F.tieBlock B i j) + quad (pairA B i j) (a • F.v i + b • F.v j)| ≤
      (5+2*W) * F.pairU B i j + 5 * log d * F.pairE B i j := by
  have hA : (pairA B i j).IsHermitian := (hB.1 i).sub (hB.1 j)
  let x := lin (pairA B i j *ᵥ (a • F.v i)) (b • F.v j)
  have he : tr (F.tieBlock B i j) + quad (pairA B i j) (a • F.v i + b • F.v j) =
      F.tieAffine B i j + (r-log d) * F.tieSlope B i j + 2*x := by
    rw [qplus _ hA,qscale_complex,qscale_complex,ha,hb,tieAffine,tieSlope]
    unfold x
    ring
  have hu := F.pairU_nn B i j
  have hE := F.pairE_nn B i j
  have h₁ : |F.tieAffine B i j| ≤ 3 * F.pairU B i j + log d * F.pairE B i j := by
    have hh := F.tieAffine_cost B h hL
    rw [abs_le] at hh
    have ht := F.pairU_beta B i j
    rw [abs_le] at ht ⊢
    constructor <;> linarith only [ht,hh,hE,mul_le_mul_of_nonneg_right h.le hu]
  have h₂ : |(r-log d) * F.tieSlope B i j| ≤ (W+1) * (2 * F.pairU B i j) := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hr)]
    exact mul_le_mul (by linarith) (F.pairA_diag B i j) (abs_nonneg _) (by linarith)
  have h₃ : |2*x| ≤ 4 * log d * F.pairE B i j := by
    have hx : |x| ≤ ‖a‖ * ‖b‖ * F.pairE B i j := F.mixed_at B hB i j a b
    have hn : ‖a‖ * ‖b‖ ≤ 2 * log d := by
      nlinarith only [ha,hb,hr',sq_nonneg (‖a‖-‖b‖)]
    rw [abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    linarith only [hx,mul_le_mul_of_nonneg_right hn hE]
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  linarith only [h₁,h₂,h₃]

lemma projected_linear {i j : Fin n} (h : F.correlation i j < 1) :
    len (F.pairQ i j *ᵥ (pairA B i j *ᵥ F.v i)) ≤
      F.offLength B i + len (B j *ᵥ F.v i) := by
  have he : F.pairQ i j *ᵥ (B i *ᵥ F.v i) = F.pairQ i j *ᵥ F.off B i := by
    rw [off,mulVec_mulVec _ _ (1 - proj (F.v i)),Matrix.mul_sub,Matrix.mul_one,F.pairQ_kills h i (by simp),sub_zero]
  rw [pairA,sub_mulVec,mulVec_sub,he]
  exact (len_sub _ _).trans (add_le_add
    (projected_le _ (F.pairQ_star _ _) (F.pairQ_idem h) _)
    (projected_le _ (F.pairQ_star _ _) (F.pairQ_idem h) _))

lemma tie_linear_upper {i j : Fin n} (h : F.correlation i j < 1) (hL : 1 ≤ log d)
    {a b : ℂ} (ha : ‖a‖ ≤ 2 * √(log d)) (hb : ‖b‖ ≤ 2 * √(log d)) :
    len (F.pairQ i j *ᵥ (pairA B i j *ᵥ (a • F.v i + b • F.v j))) ≤
      2 * (F.pairU B i j + log d * F.pairE B i j) := by
  have hj := F.projected_linear B (show F.correlation j i < 1 by
    rw [F.correlation_symm]; exact h)
  rw [F.pairQ_symm j i,show pairA B j i = -pairA B i j by unfold pairA; abel,
    neg_mulVec,mulVec_neg,show ∀ x : Vec d, len (-x) = len x from fun x => by simp [len,mass]] at hj
  simp only [mulVec_add,mulVec_smul]
  refine (len_add _ _).trans ?_
  rw [len_smul,len_smul]
  have hp := mul_nonneg (show 0 ≤ (2:ℝ) by norm_num) (sqrt_nonneg (log d))
  refine (add_le_add (mul_le_mul ha (F.projected_linear B h) (len_nn _) hp)
    (mul_le_mul hb hj (len_nn _) hp)).trans ?_
  have hs : √(log d) ≤ log d := by nlinarith only [hL,Real.sq_sqrt (zero_le_one.trans hL)]
  have ht := mul_le_mul_of_nonneg_right hs (F.pairE_nn B i j)
  unfold pairE at ht ⊢
  unfold len
  linarith only [F.pairU_off B i j,ht]
end C1.Frame
