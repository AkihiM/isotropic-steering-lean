import C1.PairExclusion

/-! Averaged switching gain, conditional on sampling both indices.
Each of the two orientations yields the corresponding positive part,
up to the displacement, threshold and exclusion costs. -/
noncomputable section
open Matrix Real MeasureTheory Finset
namespace C1.Frame
open Tie
variable {d n : ℕ} (F : Frame d n) (B : Fin n → Mat d)

lemma pairPinned_values {i j : Fin n} (h : F.correlation i j < 1) (a b : ℂ) (g : Vec d) :
    F.X (F.pairPinned i j a b g) i = ‖a‖^2 ∧ F.X (F.pairPinned i j a b g) j = ‖b‖^2 := by
  have he (k : Fin n) (hk : k ∈ ({i,j} : Sets n)) :
      star (F.v k) ⬝ᵥ F.pairQ i j *ᵥ g = 0 := by
    have hc := Volume.Q_kills F.v _ (F.gram_pair_unit h)
    have hv : F.pairQ i j *ᵥ F.v k = 0 := by
      funext l
      exact congrArg (fun M => M l ⟨k,hk⟩) hc
    have ht := congrArg (fun w : Vec d => star w ⬝ᵥ g) hv
    simpa only [star_mulVec,← dotProduct_mulVec,F.pairQ_star,star_zero,zero_dotProduct] using ht
  simp only [X,pairPinned,dotProduct_add,he i (by simp),he j (by simp),zero_add,
    (F.shift_values h a b).1,(F.shift_values h a b).2,and_self]

variable [NeZero n]

def prize (i j : Fin n) (g : Vec d) :=
  ∑ S, F.pairLaw i j S * (F.runnerGain B i j S g + F.runnerGain B j i S g)

lemma runner_nn (i j : Fin n) (S : Sets n) (g : Vec d) : 0 ≤ F.runnerGain B i j S g := by
  unfold runnerGain switch
  split_ifs <;> first | exact le_max_right _ _ | exact le_rfl

lemma prize_nn {i j : Fin n} (h : F.correlation i j < 1) (g : Vec d) :
    0 ≤ F.prize B i j g := sum_nonneg fun S _ => mul_nonneg (F.pairLaw_nn h _)
      (add_nonneg (F.runner_nn B i j S g) (F.runner_nn B j i S g))

lemma prize_int (i j : Fin n) : Integrable (F.prize B i j) (gaussian d) :=
  integrable_finsetSum _ fun S _ =>
    ((F.integrable_runnerGain B i j S).add (F.integrable_runnerGain B j i S)).const_mul _

lemma runner_measurable (i j : Fin n) (S : Sets n) : Measurable (F.runnerGain B i j S) := by
  exact Measurable.ite (measurableSet_eq_fun (F.winner_measurable _) measurable_const)
    (Measurable.ite (measurableSet_eq_fun (F.winner_measurable _) measurable_const)
      (by unfold X quad mulVec dotProduct; fun_prop) measurable_const) measurable_const

lemma prize_measurable (i j : Fin n) : Measurable (F.prize B i j) :=
  Finset.measurable_fun_sum _ fun S _ =>
    ((F.runner_measurable B i j S).add (F.runner_measurable B j i S)).const_mul _

theorem prize_le {i j : Fin n} (h : F.correlation i j < 1) :
    F.pairMass i j * (∫ g, F.prize B i j g ∂gaussian d) ≤
      F.runnerMean B i j + F.runnerMean B j i := by
  have hi (S) : Integrable (fun g => F.runnerGain B i j S g + F.runnerGain B j i S g)
      (gaussian d) := (F.integrable_runnerGain B i j S).add (F.integrable_runnerGain B j i S)
  unfold prize runnerMean sampleMean
  rw [integral_finsetSum _ fun S _ => (hi S).const_mul _,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun S _ => ?_
  rw [integral_const_mul,integral_add (F.integrable_runnerGain B i j S)
    (F.integrable_runnerGain B j i S),← mul_assoc,pairLaw,mul_div_cancel₀ _ (F.pairMass_pos h).ne',
    ← mul_add]
  refine mul_le_mul_of_nonneg_right ?_ (add_nonneg
    (integral_nonneg (F.runner_nn B i j S)) (integral_nonneg (F.runner_nn B j i S)))
  split
  · exact le_rfl
  · exact Volume.prob_nonneg F.v F.w F.pos S

lemma runner_exact {i j : Fin n} (hne : i ≠ j) {W r t : ℝ} (hr : log d + W < r)
    (ht : 0 < t) {g : Vec d} (hi : F.X g i = r+t) (hj : F.X g j = r)
    {S : Sets n} (hS : ({i,j} : Sets n) ⊆ S) (hx : ¬ F.extra i j W S g) :
    max (quad (pairA B j i) g - t) 0 = F.runnerGain B i j S g := by
  have hm := hS (show i ∈ ({i,j} : Sets n) by simp)
  have hn := hS (show j ∈ ({i,j} : Sets n) by simp)
  have h₁ : F.winner S g = i := by
    obtain ⟨hw,hu⟩ := F.wins (show S.Nonempty from ⟨i,hm⟩) g
    by_contra he
    have hj' : F.winner S g ≠ j := by
      intro hh
      have hc := hu i hm
      rw [hh] at hc
      linarith
    exact hx ⟨_,mem_sdiff.mpr ⟨hw,by simp [he,hj']⟩,by linarith [hu i hm]⟩
  have h₂ : F.winner (S.erase i) g = j := by
    have hh : j ∈ S.erase i := mem_erase.mpr ⟨hne.symm,hn⟩
    obtain ⟨hw,hu⟩ := F.wins (show (S.erase i).Nonempty from ⟨j,hh⟩) g
    by_contra he
    obtain ⟨h₃,h₄⟩ := mem_erase.mp hw
    exact hx ⟨_,mem_sdiff.mpr ⟨h₄,by simp [h₃,he]⟩,by linarith [hu j hh]⟩
  rw [runnerGain,ite_eq_left h₂,switch,ite_eq_left h₁,hi,hj,pairA,quad_sub]
  congr 1
  ring

lemma pin_runner_int {i j : Fin n} (hB : F.Centered B) (a b : ℂ) (S : Sets n)
    (k l : Fin n) :
    Integrable (fun g => F.runnerGain B k l S (F.pairPinned i j a b g)) (gaussian d) := by
  let p := F.pairPinned i j a b
  have hm := F.pairPinned_measurable i j a b
  have hi (u : Fin n) : Integrable (fun g => F.X (p g) u + quad (B u) (p g)) (gaussian d) := by
    simp_rw [X,← quad_proj]
    exact (shift_int _ _ (proj_hermitian _) (F.pairQ_star i j) _).add
      (shift_int _ _ (hB.1 u) (F.pairQ_star i j) _)
  have hh (T : Sets n) (u : Fin n) : MeasurableSet {g | F.winner T (p g) = u} :=
    measurableSet_eq_fun ((F.winner_measurable _).comp hm) measurable_const
  have h₁ := ((hi l).sub (hi k)).sup (integrable_zero _ _ _)
  refine ((h₁.indicator (hh S k)).indicator (hh (S.erase k) l)).congr (ae_of_all _ fun g => ?_)
  by_cases h : F.winner (S.erase k) (p g) = l <;>
    by_cases h' : F.winner S (p g) = k <;> simp [p] at h h' ⊢ <;> simp [runnerGain,switch,h,h']

lemma pin_prize_int (hB : F.Centered B) (i j : Fin n) (a b : ℂ) :
    Integrable (fun g => F.prize B i j (F.pairPinned i j a b g)) (gaussian d) :=
  integrable_finsetSum _ fun S _ =>
    ((F.pin_runner_int (i := i) (j := j) B hB a b S i j).add (F.pin_runner_int (i := i) (j := j) B hB a b S j i)).const_mul _


lemma prize_side {i j : Fin n} (h : F.correlation i j < 1) {g : Vec d}
    {W r t σ : ℝ} (hr : log d + W < r) (ht : 0 < t)
    (hside : (σ = 1 ∧ F.X g i = r ∧ F.X g j = r+t) ∨
      (σ = -1 ∧ F.X g i = r+t ∧ F.X g j = r)) :
    max (σ * quad (pairA B i j) g) 0 ≤
      F.prize B i j g + t + F.loss i j W g * |quad (pairA B i j) g| := by
  classical
  let q := quad (pairA B i j) g
  have hn := F.pair_distinct h
  have hx (S : Sets n) (hS : ({i,j} : Sets n) ⊆ S) (he : ¬ F.extra i j W S g) :
      max (σ*q) 0 ≤ F.runnerGain B i j S g + F.runnerGain B j i S g + t := by
    have hm : max (σ*q) 0 ≤ max (σ*q-t) 0 + t :=
      max_le (by linarith [le_max_left (σ*q-t) 0]) (by linarith [le_max_right (σ*q-t) 0])
    refine hm.trans (add_le_add ?_ le_rfl)
    rcases hside with ⟨rfl,hi,hj⟩|⟨rfl,hi,hj⟩
    · have he' : ¬ F.extra j i W S g := by rw [extra,Finset.pair_comm]; exact he
      have hS' : ({j,i} : Sets n) ⊆ S := by rw [Finset.pair_comm]; exact hS
      rw [one_mul,show q = _ from rfl,F.runner_exact B hn.symm hr ht hj hi hS' he']
      exact le_add_of_nonneg_left (F.runner_nn B _ _ _ _)
    · rw [show (-1)*q = quad (pairA B j i) g by unfold q pairA; rw [quad_sub,quad_sub]; ring,
        F.runner_exact B hn hr ht hi hj hS he]
      exact le_add_of_nonneg_right (F.runner_nn B _ _ _ _)
  have hy : max (σ*q) 0 ≤ |q| := by
    rcases hside with ⟨rfl,_⟩|⟨rfl,_⟩
    · rw [one_mul]; exact max_le (le_abs_self _) (abs_nonneg _)
    · rw [neg_one_mul]; exact max_le (neg_le_abs _) (abs_nonneg _)
  have hz (S : Sets n) : F.pairLaw i j S * max (σ*q) 0 ≤
      F.pairLaw i j S * (F.runnerGain B i j S g + F.runnerGain B j i S g) +
      F.pairLaw i j S * t + (if F.extra i j W S g then F.pairLaw i j S else 0) * |q| := by
    by_cases hs : ({i,j} : Sets n) ⊆ S
    · by_cases he : F.extra i j W S g
      · rw [ite_eq_left he]
        exact (mul_le_mul_of_nonneg_left hy (F.pairLaw_nn h S)).trans
          (le_add_of_nonneg_left (add_nonneg (mul_nonneg (F.pairLaw_nn h S)
            (add_nonneg (F.runner_nn B _ _ _ _) (F.runner_nn B _ _ _ _)))
            (mul_nonneg (F.pairLaw_nn h S) ht.le)))
      · rw [ite_eq_right he,zero_mul,add_zero,← mul_add]
        exact mul_le_mul_of_nonneg_left (hx S hs he) (F.pairLaw_nn h S)
    · simp [pairLaw,hs]
  have ht' := sum_le_sum (s := univ) fun S _ => hz S
  simp only [sum_add_distrib,← sum_mul,F.pairLaw_total h,one_mul] at ht'
  exact ht'
end C1.Frame
