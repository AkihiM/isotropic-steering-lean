import C1.SmallMix
import C1.FlipIntegral
import C1.PairConditioning

/-! Two-coordinate conditional survival for the switch between the original
and centered disk tests. Dropping the normalization from a centered test
can only enlarge its admissible set. -/
noncomputable section
open Matrix MeasureTheory Real Finset Filter
namespace C1.Frame
variable {d n : ℕ} (F : Frame d n)

lemma compressed_orthogonal (i j : Fin n) : F.compressedDirection i j = F.orthogonal i j := by
  rw [compressedDirection,Volume.singleton_projected F.v F.unit]; rfl

def secondTest (i j : Fin n) (z a : ℂ) (g : Vec d) (k : Fin n) :=
  star (F.v k) ⬝ᵥ pin (F.v i) z (pin (F.compressedDirection i j) a g)

lemma secondTest_expr {i j : Fin n} (h : F.correlation i j < 1) (z a : ℂ)
    (g : Vec d) (k : Fin n) :
    F.secondTest i j z a g k = BL.score (Volume.projected F.v {i,j} k) g +
      star (F.v k) ⬝ᵥ F.pairShift i j z (F.secondCoord i j z a) := by
  rw [secondTest,F.compressed_orthogonal,F.pin_orthogonal h,pairPinned,dotProduct_add,
    BL.score,Volume.projected,star_mulVec,← dotProduct_mulVec,Volume.Q_star]
  rfl

lemma secondTest_clean (i j : Fin n) (a : ℂ) (g : Vec d) (k : Fin n) :
    ‖F.secondTest i j 0 a g k‖^2 ≤
      ‖star (F.compressedDirection i k) ⬝ᵥ pin (F.compressedDirection i j) a g‖^2 := by
  rw [secondTest,F.coord_pin,mul_zero,zero_add]
  exact BL.scaled_bound _ (sqrt_nonneg _) (sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _)))

def secondMass (i j : Fin n) (x : ℝ) (z a : ℂ) (g : Vec d) :=
  F.smallMass {i,j} x (F.secondTest i j z a g)

lemma secondMass_integrable (i j : Fin n) (x : ℝ) (z a : ℂ) :
    Integrable (F.secondMass i j x z a) (gaussian d) := by
  unfold secondMass smallMass
  refine integrable_finsetSum _ fun S _ => ?_
  let A := {g | ({i,j} : Sets n) ⊆ S ∧ ∀ k ∈ S, k ∉ ({i,j} : Sets n) →
      ‖F.secondTest i j z a g k‖^2 ≤ x}
  have hm (k) : Measurable (fun g => F.secondTest i j z a g k) := by
    have hp : Measurable (pin (F.compressedDirection i j) a) := by unfold pin dotProduct; fun_prop
    have hn := (F.pin_cont i z).measurable
    exact (BL.score_meas _).comp (hn.comp hp)
  have hs : MeasurableSet A := by
    simp only [A,Set.ofPred_and,Set.ofPred_forall]
    exact (MeasurableSet.const _).inter (MeasurableSet.iInter fun k =>
      MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
        measurableSet_le ((hm k).norm.pow_const _) measurable_const)
  refine ((integrable_const (μ := gaussian d) (Volume.prob F.v F.w S)).indicator hs).congr
    (ae_of_all _ fun g => ?_)
  dsimp only
  by_cases hg : g ∈ A
  · rw [Set.indicator_of_mem hg,ite_eq_left (by exact hg)]
  · rw [Set.indicator_of_notMem hg,ite_eq_right (by exact hg)]

lemma secondMass_bound {i j : Fin n} (h : F.correlation i j < 1) {x : ℝ} (hx : 0 ≤ x)
    (z a : ℂ) :
    (∫ g, F.secondMass i j x z a g ∂gaussian d) ≤ F.pairMass i j *
      exp (BL.kappa * (2-ErrorIntegral.m d x)) := by
  have he : F.inclusionMass {i,j} = F.pairMass i j := F.pairMass_eq h
  have hk : (({i,j} : Sets n).card : ℝ) = 2 := by simp [F.pair_distinct h]
  rw [← he,← hk]
  refine F.small_shifted {i,j} (F.gram_pair_unit h)
    (fun k => star (F.v k) ⬝ᵥ F.pairShift i j z (F.secondCoord i j z a)) hx (fun g => ?_)
  rw [secondMass,show F.secondTest i j z a g = _ from funext (F.secondTest_expr h z a g)]

variable [NeZero n]
lemma survival_split {i j : Fin n} (h : F.correlation i j < 1) (z a : ℂ) (g : Vec d) :
    F.pairMass i j * F.survival i j z (pin (F.compressedDirection i j) a g) ≤
      F.secondMass i j (‖z‖^2) z a g + F.secondMass i j (‖z‖^2) 0 a g := by
  let y := pin (F.compressedDirection i j) a g
  unfold survival secondMass smallMass
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun S _ => ?_
  let P (b : ℂ) := ({i,j} : Sets n) ⊆ S ∧ ∀ k ∈ S, k ∉ ({i,j} : Sets n) →
    ‖F.secondTest i j b a g k‖^2 ≤ ‖z‖^2
  let q := Volume.prob F.v F.w S
  have hq : 0 ≤ q := Volume.prob_nonneg _ _ F.pos _
  have hp (b : ℂ) : 0 ≤ (if P b then q else 0) := by split <;> first | exact hq | exact le_rfl
  change F.pairMass i j * (F.pairLaw i j S * (F.survive i z S).indicator
    (fun _ => (1:ℝ)) y) ≤ (if P z then q else 0) + (if P 0 then q else 0)
  rw [← mul_assoc,pairLaw,mul_div_cancel₀ _ (F.pairMass_pos h).ne']
  by_cases hs : ({i,j} : Sets n) ⊆ S
  swap
  · rw [ite_eq_right hs,zero_mul]
    exact add_nonneg (hp z) (hp 0)
  rw [ite_eq_left hs]
  by_cases ht : y ∈ F.survive i z S
  swap
  · rw [Set.indicator_of_notMem ht,mul_zero]
    exact add_nonneg (hp z) (hp 0)
  rw [Set.indicator_of_mem ht,mul_one]
  rcases ht with hw|hc
  · have he : F.winner S (pin (F.v i) z y) = i := hw
    have hw' := (F.wins (show S.Nonempty from ⟨i,hs (by simp)⟩) (pin (F.v i) z y)).2
    rw [he,F.X_pin] at hw'
    have hpz : P z := ⟨hs,fun k hk _ => hw' k hk⟩
    rw [ite_eq_left hpz]
    exact le_add_of_nonneg_right (hp 0)
  · have hp0 : P 0 := by
      refine ⟨hs,fun k hk he => (F.secondTest_clean i j a g k).trans (hc.2 k ?_)⟩
      exact mem_erase.mpr ⟨fun hh => he (by simp [hh]),hk⟩
    rw [ite_eq_left hp0]
    exact le_add_of_nonneg_left (hp z)

theorem flip_small : F.FlipSmall (BL.kappa/2) (2*exp BL.kappa) := by
  intro i j h z hz a
  have hm : Measurable (pin (F.compressedDirection i j) a) := by unfold pin dotProduct; fun_prop
  have hi := F.survival_int h z hm
  have hh := F.secondMass_integrable i j (‖z‖^2)
  have hc := integral_mono (hi.const_mul (F.pairMass i j)) ((hh z a).add (hh 0 a))
    (F.survival_split h z a)
  simp only [Pi.add_apply,integral_const_mul,integral_add (hh z a) (hh 0 a)] at hc
  have hu := hc.trans (add_le_add (F.secondMass_bound h hz.le z a)
    (F.secondMass_bound h hz.le 0 a))
  apply (mul_le_mul_iff_right₀ (F.pairMass_pos h)).mp
  refine hu.trans ?_
  let m := ErrorIntegral.m d (‖z‖^2)
  have he : (2*exp BL.kappa * exp (-(BL.kappa/2)*m))^2 =
      4 * exp (BL.kappa*(2-m)) := by
    rw [mul_assoc,← exp_add,mul_pow,sq (exp _),← exp_add]
    congr 2 <;> ring
  rw [he]
  have hp := mul_pos (F.pairMass_pos h) (exp_pos (BL.kappa*(2-m)))
  unfold m at hp ⊢
  linarith

end C1.Frame

namespace C1
theorem uniform_flip_small :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ d : ℕ in atTop, ∀ (n : ℕ) [NeZero n]
      (F : Frame d n), F.FlipSmall c C :=
  ⟨BL.kappa/2,2*exp BL.kappa,half_pos BL.kappa_pos,by positivity,
    .of_forall fun _ _ _ F => F.flip_small⟩
end C1
