import C1.FlipChance
import C1.WinnerPinned
import C1.PairLengths

/-! Successive pins and second moments. No expansion in Hermite
polynomials is needed for the score in the paper. -/
noncomputable section
open MeasureTheory Real Matrix
namespace C1.Tie
variable {d : ℕ}

lemma pin_linear_rms (v u : Vec d) (hu : mass u = 1) (a : ℂ) :
    RMS (fun g => 2 * lin v (pin u a g)) (8 * (1+‖a‖^2) * len v) := by
  let Q := 1-proj u
  have hQ : Qᴴ = Q := compl_star _
  have hI : Q*Q = Q := comp_idem _ (proj_idem _ hu)
  have he : (fun g => 2 * lin v (pin u a g)) =
      (fun g => 2*lin v (a • u) + 2*lin (Q *ᵥ v) g) := by
    funext g
    rw [pin_formula,lin,lin,lin,dotProduct_add,star_mulVec,← dotProduct_mulVec,hQ,
      Complex.add_re,mul_add]
  have hh := lin_le v (a • u)
  rw [len_smul,len_unit hu,mul_one] at hh
  rw [he]
  refine ((RMS.const _).add (RMS.linear _)).mono ?_
  change 2 * (|2*lin v (a • u)| + 2*len (Q *ᵥ v)) ≤ _
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h : ‖a‖ ≤ 1+‖a‖^2 := by nlinarith [sq_nonneg (‖a‖-1)]
  linarith only [hh,projected_le Q hQ hI v,mul_le_mul_of_nonneg_left h (len_nn v),
    mul_nonneg (sq_nonneg ‖a‖) (len_nn v)]

lemma pin_center_rms (A : Mat d) (hA : A.IsHermitian) (u : Vec d) (hu : mass u = 1)
    (a : ℂ) : RMS (fun g => quad A (pin u a g) - tr A) (16 * (1+‖a‖^2) * hs A) := by
  let Q := 1 - proj u
  let M := Q*A*Q
  let v := Q *ᵥ A *ᵥ u
  have hQ : Qᴴ = Q := compl_star _
  have hI : Q*Q = Q := comp_idem _ (proj_idem _ hu)
  have hm : M.IsHermitian := by
    change (Q*A*Q)ᴴ = _
    rw [conjTranspose_mul,conjTranspose_mul,hQ,hA.eq,← Matrix.mul_assoc]
  have ht : tr M = tr A - quad A u := pin_tr A u hu
  have he : (fun g => quad A (pin u a g) - tr A) =
      fun g => (‖a‖^2 - 1)*quad A u + (quad M g - tr M) + 2*lin (a • v) g := by
    funext g
    rw [pin_expand A hA,ht]; unfold M v Q; ring
  rw [he]
  refine (((RMS.const _).add (RMS.centered _ hm)).add (RMS.linear _)).mono ?_
  have h1 : hs M ≤ hs A := (hs_project_right _ hQ hI _).trans (hs_project_left _ hQ hI _)
  have h2 : len v ≤ hs A := by
    refine (projected_le Q hQ hI _).trans ((len_apply A _).trans_eq ?_)
    rw [len_unit hu,mul_one]
  have h3 : |‖a‖^2-1| * |quad A u| ≤ (1+‖a‖^2) * hs A :=
    mul_le_mul (abs_le.mpr (by constructor <;> nlinarith [sq_nonneg ‖a‖]))
      (quad_le_hs _ _ hu) (abs_nonneg _) (by positivity)
  have h4 := mul_le_mul (by nlinarith [sq_nonneg (‖a‖-1)] : ‖a‖ ≤ 1+‖a‖^2)
    h2 (len_nn _) (by positivity)
  rw [abs_mul,← len,len_smul]
  linarith only [h1,h3,h4,mul_nonneg (sq_nonneg ‖a‖) (hs_nn A)]

end C1.Tie

namespace C1.Frame
open Tie
variable {d n : ℕ} (F : Frame d n)

lemma pin_twice_rms (A : Fin n → Mat d) (hA : F.Centered A) (hL : 1 ≤ log d)
    (i : Fin n) (z : ℂ) (u : Vec d) (hu : mass u = 1) (a : ℂ) :
    RMS (fun g => quad (A i) (pin (F.v i) z (pin u a g)))
      (100 * ((1+|‖z‖^2-log d|)*F.size A i) * (1+‖a‖^2)) := by
  let M := F.transverse A i
  let v := z • F.off A i
  let b := F.meanAt A i (‖z‖^2)
  let r := (1+|‖z‖^2-log d|)*F.size A i
  have he : (fun g => quad (A i) (pin (F.v i) z (pin u a g))) =
      fun g => b + (quad M (pin u a g) - tr M) + 2 * lin v (pin u a g) := by
    funext g
    rw [pin_expand _ (hA.1 i),show tr M = _ from pin_tr _ _ (F.norm_one i)]
    unfold b meanAt M transverse v off; ring
  have hv : len v ≤ r := F.pinned_linear_size A hL i z
  have hb : |b| ≤ r := F.meanAt_le A i _
  have hm : hs M ≤ r := (F.transverse_le' A i).trans (le_mul_of_one_le_left
    (F.size_nonneg _ _) (le_add_of_nonneg_right (abs_nonneg _)))
  have hr : 0 ≤ r := (abs_nonneg b).trans hb
  rw [he]
  refine (((RMS.const b).add (pin_center_rms M (F.trans_hermitian A hA i) u hu a)).add
    (pin_linear_rms v u hu a)).mono ?_
  change _ ≤ 100*r*(1+‖a‖^2)
  linarith only [hb,hr,mul_nonneg (sq_nonneg ‖a‖) hr,
    mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 1+‖a‖^2),
    mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 1+‖a‖^2)]

end C1.Frame
