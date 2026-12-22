import C1.PairStrip
import C1.WindowTailLimit
import C1.ProjectionLaw

/-! Tails after two coordinates are prescribed. The true conditional
variance can be smaller than the variance after the first prescription.
Control the noise by either of the single-coordinate variances. -/
noncomputable section
open Matrix Real MeasureTheory
namespace C1
namespace Tie
open WindowTail

lemma tail_offset {L x w v : ℝ} {a : ℂ} (hL : 0 ≤ L) (hx : L ≤ x)
    (hw : 0 ≤ w) (hv : w ≤ v) (hv' : v ≤ 1) (ha : ‖a‖^2 ≤ (1-v)*(x+2)+1) :
    tail x a w ≤ exp (1-L*v/16) := by
  have hv₀ := hw.trans hv
  by_cases hs : L*v < 8
  · exact (tail_le_one _ _ _).trans (one_le_exp_iff.mpr (by linarith))
  have hsx : 8 ≤ x*v := (not_lt.mp hs).trans (mul_le_mul_of_nonneg_right hx hv₀)
  have hx' := hL.trans hx
  refine (triangle (t := L*v/16) (r := v/4) hx' (by positivity) hw
    (by positivity) (by linarith) ?_ ?_).trans (exp_le_exp.mpr (by linarith))
  · linarith only [ha,hsx,hv₀,mul_nonneg (sq_nonneg v) hx']
  · refine (mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ L*v/16)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg v)]

lemma tail_tiny {L x τ w : ℝ} {a : ℂ} (hL : 1 ≤ L) (hx : L ≤ x) (hx' : x ≤ 2*L)
    (hw : 0 ≤ w) (hw' : w ≤ 1) (ht : 0 ≤ τ) (ht' : 256 * τ * L ≤ 1)
    (ha : ‖a‖ ≤ 20 * τ * √L) : tail x a w ≤ exp (1-x) := by
  have hx₀ : 0 ≤ x := by linarith
  have ht₁ : 20*τ ≤ 1 := by linarith only [ht,ht',mul_le_mul_of_nonneg_left hL ht]
  rw [← neg_sub]
  refine triangle (r := 1-20*τ) hx₀ (by linarith) hw (by linarith) (by linarith) ?_ ?_
  · rw [sub_sub_cancel]
    refine (pow_le_pow_left₀ (norm_nonneg _) ha _).trans ?_
    rw [mul_pow,Real.sq_sqrt (by linarith : 0 ≤ L)]
    exact mul_le_mul_of_nonneg_left hx (sq_nonneg _)
  · refine (mul_le_of_le_one_left (by linarith : 0 ≤ x-1) hw').trans ?_
    linarith only [mul_le_mul_of_nonneg_left hx' ht, mul_nonneg (sq_nonneg τ) hx₀,ht',
      mul_nonneg ht (by linarith : 0 ≤ L)]

lemma perturbed_mean {L x τ q : ℝ} {a b : ℂ} (hL : 1 ≤ L)
    (ht : 0 ≤ τ) (ht' : 256 * τ * L ≤ 1)
    (hb : ‖b‖ ≤ 2*√L) (hb' : ‖b‖ ^ 2 ≤ q*(x+2)) (hab : ‖a-b‖ ≤ 18*τ*√L) :
    ‖a‖ ^ 2 ≤ q*(x+2)+1 := by
  have ht₁ : 18*τ ≤ 2 := by linarith only [ht,ht',mul_le_mul_of_nonneg_left hL ht]
  have ha : ‖a‖ - ‖b‖ ≤ 18*τ*√L := (norm_sub_norm_le _ _).trans hab
  have hh : ‖a‖ + ‖b‖ ≤ 6 * √L := by
    linarith only [ha,hb,mul_le_mul_of_nonneg_right ht₁ (Real.sqrt_nonneg L)]
  have hd := mul_le_mul ha hh (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (show 0 ≤ 18*τ*√L by positivity)
  have he : 18*τ*√L * (6*√L) = 108*τ*L := by
    linear_combination 108*τ * Real.sq_sqrt (zero_le_one.trans hL)
  linarith only [hd,he,hb',ht',mul_nonneg ht (zero_le_one.trans hL)]
end Tie

namespace Frame
open Tie WindowTail
variable {d n : ℕ} (F : Frame d n)

def pairVariance (i j k : Fin n) := mass (F.pairQ i j *ᵥ F.v k)
def pairMean (i j k : Fin n) (a b : ℂ) := star (F.v k) ⬝ᵥ F.pairShift i j a b
def pairTail (i j k : Fin n) (a b : ℂ) (W : ℝ) :=
  (gaussian d).real {g | log d + W < F.X (F.pairPinned i j a b g) k}

lemma pairTail_eq (i j k : Fin n) (a b : ℂ) (W : ℝ) :
    F.pairTail i j k a b W =
      tail (log d + W) (F.pairMean i j k a b) (F.pairVariance i j k) := by
  let m := F.pairMean i j k a b
  let s := {z : ℂ | log d + W < ‖m + z‖ ^ 2}
  have hs : MeasurableSet s := by unfold s; measurability
  have he := congrArg (fun μ : Measure ℂ => μ.real s)
    (inner_law (F.pairQ i j *ᵥ F.v k))
  have hm : Measurable (fun g => star (F.pairQ i j *ᵥ F.v k) ⬝ᵥ g) := by
    unfold dotProduct; fun_prop
  dsimp only [Measure.real] at he
  rw [Measure.map_apply hm hs, Measure.map_apply (by fun_prop) hs] at he
  have hx (g) : F.X (F.pairPinned i j a b g) k = ‖m + star (F.pairQ i j *ᵥ F.v k) ⬝ᵥ g‖ ^ 2 := by
    rw [X,pairPinned,dotProduct_add,add_comm,star_mulVec,← dotProduct_mulVec,F.pairQ_star]
    rfl
  simp_rw [pairTail,hx]
  exact he

lemma pairVariance_le {i j : Fin n} (h : F.correlation i j < 1)
    (k l : Fin n) (hl : l ∈ ({i,j} : Finset (Fin n))) :
    F.pairVariance i j k ≤ 1 - F.ov l k := by
  have he : F.pairQ i j *ᵥ ((1-proj (F.v l)) *ᵥ F.v k) = F.pairQ i j *ᵥ F.v k := by
    rw [mulVec_mulVec,Matrix.mul_sub,Matrix.mul_one,F.pairQ_kills h l hl,sub_zero]
  have hh := projected_le _ (F.pairQ_star _ _) (F.pairQ_idem h) ((1-proj (F.v l)) *ᵥ F.v k)
  rw [he] at hh
  have hn := pow_le_pow_left₀ (len_nn _) hh 2
  rw [len_sq,len_sq,sub_mulVec,one_mulVec,proj_mul,mass_residual _ _ (F.norm_one l),F.norm_one] at hn
  exact hn

lemma pairShift_symm {i j : Fin n} (h : F.correlation i j < 1) (a b : ℂ) :
    F.pairShift i j a b = F.pairShift j i b a := by
  refine F.shift_unique (F.shift_values h a b).2 (F.shift_values h a b).1 ?_
  rw [F.pairQ_symm j i,F.shift_killed h]

lemma pairMean_error {i j k : Fin n} {τ L : ℝ}
    (ht : 0 ≤ τ) (h : F.correlation i j ≤ τ) (ht' : τ ≤ 1/4) (hk : F.correlation j k ≤ τ)
    {a b : ℂ} (ha : ‖a‖ ≤ 2 * √L) (hb : ‖b‖ ≤ 2 * √L) :
    ‖F.pairMean i j k a b - a * (star (F.v k) ⬝ᵥ F.v i)‖ ≤ 18 * τ * √L := by
  let v := a • F.v i + b • F.v j
  have he : F.pairMean i j k a b - a * (star (F.v k) ⬝ᵥ F.v i) =
      star (F.v k) ⬝ᵥ (F.pairShift i j a b - v) + b * (star (F.v k) ⬝ᵥ F.v j) := by
    rw [pairMean,dotProduct_sub,show v = _ from rfl,dotProduct_add,dotProduct_smul,dotProduct_smul]
    simp only [smul_eq_mul]
    ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  have hx : 0 ≤ F.correlation i j := norm_nonneg _
  have hu : len (F.pairShift i j a b) ≤ 8 * √L :=
    (F.shift_length (h.trans ht') a b).trans (by linarith only [ha,hb])
  have hv := F.shift_projection_error (show F.correlation i j < 1 by linarith) a b
  have hu' := hv.trans (mul_le_mul (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
    hu (len_nn _) (by positivity))
  have h₁ := dot_le (F.v k) (F.pairShift i j a b - v)
  rw [len_unit (F.norm_one k),one_mul] at h₁
  have h₂ : ‖star (F.v k) ⬝ᵥ F.v j‖ ≤ τ := (F.correlation_symm k j).trans_le hk
  refine (add_le_add (h₁.trans hu') (mul_le_mul hb h₂ (norm_nonneg _) (by positivity))).trans_eq ?_
  ring
end Frame
end C1
