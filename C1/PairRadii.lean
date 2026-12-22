import C1.PairSigns

/-! A lower bound for two sign-averaged tie scores, at squared radii
r and r+1/2. The phases may be chosen arbitrarily and independently
on each surface. This form can be integrated over any phase law. -/
noncomputable section
open MeasureTheory Matrix
namespace C1
namespace Tie

def coefficient : ℝ := 8 + 2 / firstMoment + 2 / firstMoment ^ 2

lemma coefficient_le : 8 ≤ coefficient := by
  unfold coefficient
  have := firstMoment_pos
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

lemma coefficient_first : 2 / firstMoment ≤ coefficient := by
  unfold coefficient
  exact (le_add_of_nonneg_left (by norm_num)).trans (le_add_of_nonneg_right (by positivity))

lemma coefficient_second : 2 / firstMoment ^ 2 ≤ coefficient := by
  unfold coefficient
  have := firstMoment_pos
  exact le_add_of_nonneg_left (by positivity)

private lemma affine_two {r L W X Y t s : ℝ} (hr : L ≤ r) (hR : r ≤ L+W+1)
    (hW : 0 ≤ W) (hx : |t+r*s| ≤ X) (hy : |t+(r+1/2)*s| ≤ Y) :
    |t+L*s| ≤ coefficient * (1+W) * ((X+Y)/2) ∧
    |s| ≤ coefficient * ((X+Y)/2) := by
  have hX := (abs_nonneg _).trans hx
  have hY := (abs_nonneg _).trans hy
  have hS : |s| ≤ 2 * (X+Y) := by
    rw [abs_le] at hx hy ⊢
    constructor <;> linarith only [hx,hy]
  have h1 := mul_le_mul_of_nonneg_right coefficient_le (div_nonneg (add_nonneg hX hY)
    (show (0:ℝ) ≤ 2 by norm_num))
  refine ⟨?_, by linarith only [hS,h1,hX,hY]⟩
  have he : t+L*s = t+r*s - (r-L)*s := by ring
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hr)]
  have h2 := mul_le_mul (show r-L ≤ 1+W by linarith) hS (abs_nonneg _) (by linarith)
  linarith only [h2,hx,hX,hY,mul_nonneg hW hX,mul_nonneg hW hY,
    mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1+W by linarith)]

end Tie

namespace Frame
open Tie
variable {d n : ℕ} [NeZero d] (F : Frame d n) (B : Fin n → Mat d)

def signRadius (i j : Fin n) (a b : ℂ) : ℝ :=
  signMean (pairA B i j) (F.pairQ i j) (a • F.v i) (b • F.v j)

lemma signRadius_bounds (hB : F.Centered B) (i j : Fin n) {a b : ℂ} {r : ℝ}
    (ha : ‖a‖ ^ 2 = r) (hb : ‖b‖ ^ 2 = r) :
    |tr (F.tieBlock B i j) + r * F.tieSlope B i j| ≤ F.signRadius B i j a b ∧
    hs (F.tieBlock B i j) * firstMoment ^ 2 ≤ F.signRadius B i j a b ∧
    Real.sqrt r * (F.tieLength B i j + F.tieLength B j i) *
      firstMoment ≤ F.signRadius B i j a b := by
  have hA : (pairA B i j).IsHermitian := (hB.1 i).sub (hB.1 j)
  have he : F.tieLength B j i =
      Real.sqrt (mass (F.pairQ i j *ᵥ (pairA B i j *ᵥ F.v j))) := by
    rw [tieLength, F.pairQ_symm j i, show pairA B j i = -pairA B i j by
      unfold pairA; abel, Matrix.neg_mulVec, Matrix.mulVec_neg]
    simp [mass]
  rw [he]
  exact radius_bounds _ _ hA (F.pairQ_star _ _) _ _ ha hb

/-- Two equally weighted radii and four equally weighted signs. -/
theorem tie_two_radii (hB : F.Centered B) {i j : Fin n} {τ W r : ℝ}
    (h : F.correlation i j ≤ τ) (ht : τ < 1) (hL : 1 ≤ Real.log d) (hW : 0 ≤ W)
    (hr : Real.log d ≤ r) (hR : r ≤ Real.log d + W + 1)
    {a b a' b' : ℂ} (ha : ‖a‖ ^ 2 = r) (hb : ‖b‖ ^ 2 = r)
    (ha' : ‖a'‖ ^ 2 = r + 1/2) (hb' : ‖b'‖ ^ 2 = r + 1/2) :
    F.pairM B i j / (4 * coefficient * (1 + W)) -
      8 * Real.log d * (F.pairE B i j + τ * F.pairU B i j) ≤
      (F.signRadius B i j a b + F.signRadius B i j a' b') / 2 := by
  obtain ⟨hx,hq,hl⟩ := F.signRadius_bounds B hB i j ha hb
  have hy := (F.signRadius_bounds B hB i j ha' hb').1
  obtain ⟨hA,hS⟩ := Tie.affine_two hr hR hW hx hy
  have hX := (abs_nonneg _).trans hx
  have hY := (abs_nonneg _).trans hy
  have hu := div_nonneg (add_nonneg hX hY) (show (0:ℝ) ≤ 2 by norm_num)
  refine F.tie_from_coefficients B hB h ht hL hW hu
    (le_trans (by norm_num : (1:ℝ) ≤ 8) coefficient_le) hA hS ?_ ?_
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right coefficient_second hu)
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos firstMoment_pos _)]
    linarith only [hq,hY]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right coefficient_first hu)
    rw [div_mul_eq_mul_div, le_div_iff₀ firstMoment_pos]
    have hp : 0 ≤ F.tieLength B i j + F.tieLength B j i := by
      unfold tieLength; positivity
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt hr) hp) firstMoment_pos.le).trans ?_
    linarith only [hl,hY]

end Frame
end C1
