import C1.Dual
import C1.Volume

/-! The random variables in §§3–7. Ties on zero-probability events are resolved
by least index, and the value for the empty sample is immaterial for d > 0. -/
noncomputable section
open MeasureTheory Matrix
namespace C1
variable {d n : ℕ}

lemma measurable_argmax [NeZero n] (u : Fin n → Vec d → ℝ) (hu : ∀ i, Continuous (u i)) :
    ∃ k : Vec d → Fin n, Measurable k ∧ ∀ g i, u i g ≤ u (k g) g := by
  classical
  let M (g : Vec d) := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ u i g)
  have hM : Continuous M :=
    Continuous.finset_sup'_apply Finset.univ_nonempty (fun i _ ↦ hu i)
  let v (j : ℕ) : Fin n := if h : j < n then ⟨j,h⟩ else 0
  have hex (g) : ∃ j : ℕ, M g = u (v j) g := by
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ u i g)
    exact ⟨i.val, by simpa only [v, dite_eq_left i.isLt] using hi⟩
  refine ⟨fun g ↦ v (Nat.find (hex g)), ?_, ?_⟩
  · exact (measurable_from_nat (f := v)).comp (measurable_find hex
      (fun i ↦ measurableSet_eq_fun hM.measurable (hu (v i)).measurable))
  · intro g i
    exact (Finset.le_sup' (fun j => u j g) (Finset.mem_univ i)).trans_eq (Nat.find_spec (hex g))

lemma integrable_choice {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (u : Fin n → Ω → ℝ) (hu : ∀ i, Integrable (u i) μ)
    {k : Ω → Fin n} (hk : Measurable k) : Integrable (fun g => u (k g) g) μ := by
  have h (i : Fin n) : Integrable (fun g => if k g = i then u i g else 0) μ := by
    have hs : MeasurableSet {g | k g = i} := measurableSet_eq_fun hk measurable_const
    refine ((hu i).indicator hs).congr (ae_of_all _ fun g => ?_)
    by_cases h : k g = i <;> simp [h]
  simpa using integrable_finsetSum Finset.univ (fun i _ => h i)

namespace Frame
variable [NeZero n] (F : Frame d n)
abbrev Sets (n : ℕ) := Finset (Fin n)

def inside (S : Sets n) (i : Fin n) (g : Vec d) := if i ∈ S then F.X g i else -1

omit [NeZero n] in
lemma inside_cont (S : Sets n) (i : Fin n) : Continuous (F.inside S i) := by
  unfold inside
  by_cases hi : i ∈ S <;> simp only [hi, ↓reduceIte, X, dotProduct] <;> fun_prop

def winner (S : Sets n) : Vec d → Fin n :=
  (measurable_argmax (F.inside S) (F.inside_cont S)).choose

lemma winner_measurable (S : Sets n) : Measurable (F.winner S) :=
  (measurable_argmax (F.inside S) (F.inside_cont S)).choose_spec.1

lemma wins {S : Sets n} (hS : S.Nonempty) (g : Vec d) :
    F.winner S g ∈ S ∧ ∀ i ∈ S, F.X g i ≤ F.X g (F.winner S g) := by
  have hm : ∀ i, F.inside S i g ≤ F.inside S (F.winner S g) g :=
    (measurable_argmax (F.inside S) (F.inside_cont S)).choose_spec.2 g
  have hw : F.winner S g ∈ S := by
    by_contra h
    obtain ⟨i, hi⟩ := hS
    have h' := hm i
    simp only [inside, hi, h, ↓reduceIte, X] at h'
    exact (not_lt_of_ge h') (lt_of_lt_of_le (by norm_num : (-1:ℝ) < 0) (sq_nonneg _))
  exact ⟨hw, fun i hi => by simpa [inside, hw, hi] using hm i⟩

def sampleMean (f : Sets n → Vec d → ℝ) :=
  ∑ S, Volume.prob F.v F.w S * ∫ g, f S g ∂gaussian d
def selectedX (S : Sets n) (g : Vec d) := F.X g (F.winner S g)
def selectedY (B : Fin n → Mat d) (S : Sets n) (g : Vec d) :=
  quad (B (F.winner S g)) g
def regret (B : Fin n → Mat d) (S : Sets n) (g : Vec d) :=
  F.score B g - (F.selectedX S g + F.selectedY B S g)
def G (B : Fin n → Mat d) := F.sampleMean (F.regret B)

variable (B : Fin n → Mat d)
omit [NeZero n] in
lemma integrable_X (i : Fin n) : Integrable (fun g => F.X g i) (gaussian d) := by
  simpa only [X, ← quad_proj] using
    (show Integrable (fun g => quad (proj (F.v i)) g) (gaussian d) from integrable_quad _)

lemma integrable_selectedX (S : Sets n) : Integrable (F.selectedX S) (gaussian d) :=
  integrable_choice (fun i g => F.X g i) F.integrable_X (F.winner_measurable S)

lemma integrable_selectedY (S : Sets n) : Integrable (F.selectedY B S) (gaussian d) :=
  integrable_choice (fun i => quad (B i)) (fun i => integrable_quad (B i)) (F.winner_measurable S)

lemma integrable_score : Integrable (F.score B) (gaussian d) :=
  integrable_max _ _ (fun i g => F.X g i + quad (B i) g)
    fun i => (F.integrable_X i).add (integrable_quad _)

lemma integrable_regret (S : Sets n) : Integrable (F.regret B S) (gaussian d) :=
  (F.integrable_score B).sub ((F.integrable_selectedX S).add (F.integrable_selectedY B S))

lemma regret_nonneg (S : Sets n) (g : Vec d) : 0 ≤ F.regret B S g :=
  sub_nonneg.mpr (Finset.le_sup' (fun i => F.X g i + quad (B i) g)
    (Finset.mem_univ (F.winner S g)))

lemma G_nonneg : 0 ≤ F.G B := by
  unfold G sampleMean
  exact Finset.sum_nonneg fun S _ => mul_nonneg (Volume.prob_nonneg F.v F.w F.pos S)
    (integral_nonneg (F.regret_nonneg B S))

theorem G_eq : F.G B = F.value B - (F.sampleMean F.selectedX + F.sampleMean (F.selectedY B)) := by
  have he (S : Sets n) : (∫ g, F.regret B S g ∂gaussian d) =
      F.value B - ((∫ g, F.selectedX S g ∂gaussian d) + ∫ g, F.selectedY B S g ∂gaussian d) := by
    have h : Integrable (fun g => F.selectedX S g + F.selectedY B S g) (gaussian d) :=
      (F.integrable_selectedX S).add (F.integrable_selectedY B S)
    unfold regret value
    rw [integral_sub (F.integrable_score B) h,
      integral_add (F.integrable_selectedX S) (F.integrable_selectedY B S)]
  simp_rw [G, sampleMean, he, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, Volume.total F.v F.w F.tight, one_mul]

end Frame
end C1
