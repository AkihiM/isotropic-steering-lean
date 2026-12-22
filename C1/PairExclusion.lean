import C1.PairTailSum
import C1.PairGain

/-! The fraction of volume samples, conditional on both indices being
present, which have an additional coordinate above the threshold. -/
noncomputable section
open Matrix Real MeasureTheory Finset
namespace C1.Frame
variable {d n : ℕ} (F : Frame d n)

def pairMass (i j : Fin n) := F.w i * F.w j * (1 - F.correlation i j ^ 2)
def pairLaw (i j : Fin n) (S : Sets n) :=
  (if ({i,j} : Sets n) ⊆ S then Volume.prob F.v F.w S else 0) / F.pairMass i j

lemma pairMass_pos {i j : Fin n} (h : F.correlation i j < 1) : 0 < F.pairMass i j :=
  mul_pos (mul_pos (F.pos i) (F.pos j)) (sub_pos.mpr (by
    nlinarith only [h,show 0 ≤ F.correlation i j from norm_nonneg _]))

lemma pairMass_eq {i j : Fin n} (h : F.correlation i j < 1) :
    (∑ S : Sets n, if ({i,j} : Sets n) ⊆ S then Volume.prob F.v F.w S else 0) =
      F.pairMass i j := by
  simpa only [insert_subset_iff,singleton_subset_iff] using!
    Volume.pair _ _ F.unit F.tight i j (F.pair_distinct h)

lemma pairLaw_nn {i j : Fin n} (h : F.correlation i j < 1) (S : Sets n) :
    0 ≤ F.pairLaw i j S := by
  refine div_nonneg ?_ (F.pairMass_pos h).le
  split
  · exact Volume.prob_nonneg F.v F.w F.pos S
  · exact le_rfl

lemma pairLaw_total {i j : Fin n} (h : F.correlation i j < 1) :
    (∑ S, F.pairLaw i j S) = 1 := by
  unfold pairLaw
  rw [← sum_div,F.pairMass_eq h,div_self (F.pairMass_pos h).ne']

lemma pairLaw_inclusion {i j : Fin n} (h : F.correlation i j < 1) (k : Fin n) :
    (∑ S : Sets n, if k ∈ S \ {i,j} then F.pairLaw i j S else 0) ≤
      F.w k * F.pairVariance i j k := by
  by_cases hk : k ∈ ({i,j} : Sets n)
  · simp only [mem_sdiff,hk,not_true_eq_false,and_false,↓reduceIte,sum_const_zero]
    exact mul_nonneg (F.pos _).le (mass_nonneg _)
  have he := Volume.conditional_inclusion F.v F.w {i,j} {k}
    (F.gram_pair_unit h) F.pos F.tight (disjoint_singleton_right.mpr hk)
  have hd : (Volume.gram (Volume.projected F.v {i,j}) {k}).det.re = F.pairVariance i j k := by
    rw [det_unique]
    change (star (F.pairQ i j *ᵥ F.v k) ⬝ᵥ (F.pairQ i j *ᵥ F.v k)).re = _
    rw [dot_mass,Complex.ofReal_re]
    rfl
  rw [prod_singleton,hd,F.pairMass_eq h] at he
  refine le_of_eq (Eq.trans ?_ he)
  rw [sum_div]
  refine sum_congr rfl fun S _ => ?_
  simp only [mem_sdiff,hk,not_false_eq_true,and_true,union_subset_iff,singleton_subset_iff,pairLaw]
  split_ifs <;> simp_all only [and_true,and_false,zero_div,not_true_eq_false,
    not_false_eq_true]

lemma pairLaw_sum {i j : Fin n} (h : F.correlation i j < 1) (p : Fin n → ℝ)
    (hp : ∀ k, 0 ≤ p k) :
    (∑ S, F.pairLaw i j S * ∑ k ∈ S \ {i,j}, p k) ≤
      ∑ k, F.w k * (F.pairVariance i j k * p k) := by
  have he (S : Sets n) : F.pairLaw i j S * ∑ k ∈ S \ {i,j}, p k =
      ∑ k, (if k ∈ S \ {i,j} then F.pairLaw i j S else 0) * p k := by
    simp only [ite_mul,zero_mul,Finset.sum_ite_mem,mul_sum,univ_inter]
  simp_rw [he]
  rw [sum_comm]
  refine sum_le_sum fun k _ => ?_
  rw [← sum_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (F.pairLaw_inclusion h _) (hp _)

def extra (i j : Fin n) (W : ℝ) (S : Sets n) (g : Vec d) :=
  ∃ k ∈ S \ {i,j}, log d + W < F.X g k

lemma extra_measurable (i j : Fin n) (W : ℝ) (S : Sets n) :
    MeasurableSet {g | F.extra i j W S g} := by
  rw [show {g | F.extra i j W S g} =
    ⋃ k ∈ S \ {i,j}, {g | log d + W < F.X g k} by ext; simp [extra]]
  exact MeasurableSet.biUnion (Finset.countable_toSet _) fun k _ =>
    measurableSet_lt measurable_const (by unfold X dotProduct; fun_prop)

open Classical in
def loss (i j : Fin n) (W : ℝ) (g : Vec d) :=
  ∑ S, if F.extra i j W S g then F.pairLaw i j S else 0

lemma loss_bounds {i j : Fin n} (h : F.correlation i j < 1) (W : ℝ) (g : Vec d) :
    0 ≤ F.loss i j W g ∧ F.loss i j W g ≤ 1 := by
  classical
  unfold loss
  constructor
  · exact sum_nonneg fun S _ => ite_nonneg (F.pairLaw_nn h S) le_rfl
  · refine le_trans ?_ (F.pairLaw_total h).le
    refine sum_le_sum fun S _ => ?_
    split
    · exact le_rfl
    · exact F.pairLaw_nn h S

lemma extra_ub (i j : Fin n) (W : ℝ) (S : Sets n) (a b : ℂ) :
    (gaussian d).real {g | F.extra i j W S (F.pairPinned i j a b g)} ≤
      ∑ k ∈ S \ {i,j}, F.pairTail i j k a b W := by
  let s := fun k => {g | log d + W < F.X (F.pairPinned i j a b g) k}
  rw [show {g | F.extra i j W S (F.pairPinned i j a b g)} =
    ⋃ k ∈ S \ {i,j}, s k by ext; simp [extra,s]]
  exact measureReal_biUnion_finset_le _ _


lemma pairPinned_measurable (i j : Fin n) (a b : ℂ) :
    Measurable (F.pairPinned i j a b) := by
  unfold pairPinned mulVec dotProduct; fun_prop

lemma loss_integral (i j : Fin n) (W : ℝ) (a b : ℂ) :
    Integrable (fun g => F.loss i j W (F.pairPinned i j a b g)) (gaussian d) ∧
    (∫ g, F.loss i j W (F.pairPinned i j a b g) ∂gaussian d) =
      ∑ S, F.pairLaw i j S *
        (gaussian d).real {g | F.extra i j W S (F.pairPinned i j a b g)} := by
  classical
  let s := fun S => {g | F.extra i j W S (F.pairPinned i j a b g)}
  have hs (S) : MeasurableSet (s S) := (F.pairPinned_measurable i j a b) (F.extra_measurable i j W S)
  have hi (S) : Integrable ((s S).indicator (fun _ => F.pairLaw i j S)) (gaussian d) :=
    (integrable_const _).indicator (hs S)
  have he (g) : F.loss i j W (F.pairPinned i j a b g) =
      ∑ S, (s S).indicator (fun _ => F.pairLaw i j S) g := by
    unfold loss
    refine sum_congr rfl fun S _ => ?_
    by_cases h : F.extra i j W S (F.pairPinned i j a b g) <;> simp [s,h]
  simp_rw [he]
  refine ⟨integrable_finsetSum _ fun S _ => hi S,?_⟩
  rw [integral_finsetSum _ fun S _ => hi S]
  refine sum_congr rfl fun S _ => ?_
  rw [integral_indicator (hs S),setIntegral_const,smul_eq_mul,mul_comm]

theorem loss_le [NeZero d] {i j : Fin n} {W : ℝ} {a b : ℂ}
    (hL : 8 ≤ log d) (hW : 0 ≤ W) (hWL : W+2 ≤ log d)
    (h : F.Allowed (tau d) (commonCutoff d) i j)
    (ha : ‖a‖^2 ≤ log d+W+2) (hb : ‖b‖^2 ≤ log d+W+2) :
    (∫ g, F.loss i j W (F.pairPinned i j a b g) ∂gaussian d) ≤ exclusionBound d W := by
  have hc : F.correlation i j < 1 := h.1.trans_lt (((tau_small hL).2.1).trans_lt (by norm_num))
  rw [(F.loss_integral i j W a b).2]
  exact (sum_le_sum (s := univ) fun S _ => mul_le_mul_of_nonneg_left
    (F.extra_ub i j W S a b) (F.pairLaw_nn hc S)).trans
      ((F.pairLaw_sum hc (fun k => F.pairTail i j k a b W) (fun _ => measureReal_nonneg)).trans
        (F.pair_tail_sum hL hW hWL h ha hb))
end C1.Frame
