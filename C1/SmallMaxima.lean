import C1.SmallMix

/-! Lemma 3 with explicit constants. Conditioning occurs through the exact
probability of including K, and the law on d+n complex coordinates supplies
the independent noises even at the two endpoints. -/
noncomputable section
open Matrix MeasureTheory Real Finset Filter
namespace C1.Frame
open Volume
variable {d n : ℕ} (F : Frame d n) (K : Sets n)

theorem integrable_smallMass {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] (x : ℝ) (u : α → Vec n)
    (hu : ∀ i, Measurable fun g => u g i) :
    Integrable (fun g => F.smallMass K x (u g)) μ := by
  unfold smallMass
  refine integrable_finsetSum _ fun S _ => ?_
  let A := {g | K ⊆ S ∧ ∀ i ∈ S, i ∉ K → ‖u g i‖^2 ≤ x}
  have hs : MeasurableSet A := by
    simp only [A,Set.ofPred_and,Set.ofPred_forall]
    exact (MeasurableSet.const _).inter (MeasurableSet.iInter fun i =>
      MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
        measurableSet_le ((hu i).norm.pow_const _) measurable_const)
  refine ((integrable_const (μ := μ) (Volume.prob F.v F.w S)).indicator hs).congr
    (ae_of_all _ fun g => ?_)
  dsimp only
  by_cases hg : g ∈ A
  · rw [Set.indicator_of_mem hg,ite_eq_left (by exact hg)]
  · rw [Set.indicator_of_notMem hg,ite_eq_right (by exact hg)]

theorem integrable_small_maximum (a b : Fin n → ℂ) (x t : ℝ) :
    Integrable (fun g : Vec (d+n) => F.smallMass K x (fun i =>
      b i * ((√t:ℂ) * BL.score (projected F.v K i) (headBlock g)) +
      (√(1-t):ℂ) * tailBlock g i + a i)) (gaussian (d+n)) := by
  refine F.integrable_smallMass K x _ fun i => ?_
  unfold BL.score dotProduct headBlock tailBlock
  fun_prop

lemma smallMass_mono (x : ℝ) (u v : Vec n)
    (h : ∀ i ∉ K, ‖u i‖^2 ≤ x → ‖v i‖^2 ≤ x) :
    F.smallMass K x u ≤ F.smallMass K x v := by
  refine sum_le_sum fun S _ => ?_
  split
  next hh =>
    rw [ite_eq_left (show K ⊆ S ∧ ∀ j ∈ S, j ∉ K → ‖v j‖^2 ≤ x from
      ⟨hh.1,fun j hj he => h j he (hh.2 j hj he)⟩)]
  · split
    · exact Volume.prob_nonneg _ _ F.pos _
    · exact le_rfl

lemma small_rescale {z a b : ℂ} (hb : 1 ≤ ‖b‖) :
    ‖z + a/b‖^2 ≤ ‖b*z + a‖^2 := by
  have hn : b ≠ 0 := by intro h; norm_num [h] at hb
  rw [show b*z+a = b*(z+a/b) by rw [mul_add,mul_div_cancel₀ _ hn],norm_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (le_mul_of_one_le_left (norm_nonneg _) hb) _

variable (hK : (Volume.gram F.v K).det ≠ 0)

include hK in
theorem small_scaled (a b : Fin n → ℂ) (hb : ∀ i ∉ K, 1 ≤ ‖b i‖) {x : ℝ} (hx : 0 ≤ x)
    {f : Vec d → ℝ} (hf : ∀ g, f g ≤ F.smallMass K x
      (fun i => b i * BL.score (projected F.v K i) g + a i)) :
    (∫ g, f g ∂gaussian d) ≤ F.inclusionMass K *
      exp (BL.kappa * (K.card - (d:ℝ)*exp (-x))) := by
  refine F.small_shifted K hK (fun i => a i / b i) hx (fun g => (hf g).trans ?_)
  exact F.smallMass_mono K x _ _ fun i hi he => (small_rescale (hb i hi)).trans he

include hK in
theorem small_maxima {D : ℕ} (hD : D ≤ d+2) (hk : K.card ≤ 3)
    (a b : Fin n → ℂ) {x t : ℝ} (hx : 0 ≤ x) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hb : ∀ i ∉ K, b i = 1 ∨ t = 1 ∧ 1 ≤ ‖b i‖)
    (f : Vec (d+n) → ℝ)
    (hf : ∀ g, f g ≤ F.smallMass K x (fun i =>
      b i * ((√t:ℂ) * BL.score (projected F.v K i) (headBlock g)) +
      (√(1-t):ℂ) * tailBlock g i + a i)) :
    (∫ g, f g ∂gaussian (d+n)) / F.inclusionMass K ≤
      exp (5*BL.kappa) * exp (-BL.kappa*((D:ℝ)*exp (-x))) := by
  have h1 : (∫ g, f g ∂gaussian (d+n)) ≤ F.inclusionMass K *
      exp (BL.kappa * (K.card - (d:ℝ)*exp (-x))) := by
    refine F.small_mixed K hK (fun i => a i / b i) hx ht (fun g => (hf g).trans ?_)
    apply F.smallMass_mono K
    intro i hi he
    rw [F.smallMix_score]
    rcases hb i hi with h|⟨h,h'⟩
    · simpa [h] using he
    · subst t
      simp only [sub_self,sqrt_zero,Complex.ofReal_zero,zero_mul,add_zero] at he ⊢
      exact (small_rescale h').trans he
  rw [div_le_iff₀ (F.inclusionMass_pos K hK),mul_comm _ (F.inclusionMass K),← exp_add]
  refine h1.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (F.inclusionMass_pos K hK).le)
  have hk' : (K.card:ℝ) ≤ 3 := by exact_mod_cast hk
  have hd' : (D:ℝ) ≤ (d:ℝ) + 2 := by exact_mod_cast hD
  have he := exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  have hs : (K.card:ℝ) - d*exp (-x) ≤ 5-D*exp (-x) := by
    linarith [mul_le_mul_of_nonneg_right hd' (exp_pos (-x)).le]
  linarith only [mul_le_mul_of_nonneg_left hs BL.kappa_pos.le]

include hK in
theorem small_maximum_law {D : ℕ} (hD : D ≤ d+2) (hk : K.card ≤ 3)
    (a b : Fin n → ℂ) {x t : ℝ} (hx : 0 ≤ x) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hb : ∀ i ∉ K, b i = 1 ∨ t = 1 ∧ 1 ≤ ‖b i‖) :
    (∫ g, F.smallMass K x (fun i =>
      b i * ((√t:ℂ) * BL.score (projected F.v K i) (headBlock g)) +
      (√(1-t):ℂ) * tailBlock g i + a i) ∂gaussian (d+n)) / F.inclusionMass K ≤
      exp (5*BL.kappa) * exp (-BL.kappa*((D:ℝ)*exp (-x))) :=
  F.small_maxima K hK hD hk a b hx ht hb _ fun _ => le_rfl

end C1.Frame
