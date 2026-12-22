import C1.SmallProjector
import C1.Inputs

/-! The pair and triple conditional bounds required by the scalar error
estimate. Gaussian regression need not be performed again. The conditioning
event is unchanged by resampling the projected coordinates. -/
noncomputable section
open Matrix MeasureTheory Real Finset Filter
namespace C1.Frame
open ErrorIntegral
variable {d n : ℕ} (F : Frame d n) (K : Sets n)

lemma diskPass_le (x : ℝ) (s : Fin n → ℝ) (a z : Vec n) :
    F.diskPass K x s a z ≤ F.basisMass K := by
  unfold diskPass passMass basisMass
  refine sum_le_sum fun S _ => ?_
  split
  next h => rw [ite_eq_left h.1]
  · split
    · exact Volume.prob_nonneg _ _ F.pos _
    · exact le_rfl

lemma diskPass_join (hK : (Volume.gram F.v K).det ≠ 0)
    {i j : Fin n} (h : F.correlation i j < 1) (hi : i ∈ K) (hj : j ∈ K)
    {t : ℝ} (ht : t ∈ Set.Ioc (0:ℝ) 1) (x : ℝ) (a : Vec n) (g u : Vec (d+n)) :
    F.diskPass K x (F.regVariance i j t) a
      (F.regSample i j t ((F.remProj K hK).join g u)) ≤ F.smallMass K x
      (fun l => BL.score (F.smallMix K t l) u +
        (BL.score (F.regDirection i j t l) (g-F.remMap K g) + a l)) := by
  unfold diskPass passMass smallMass
  refine sum_le_sum fun S _ => ?_
  split
  next hs =>
    have hh : K ⊆ S ∧ ∀ l ∈ S, l ∉ K → ‖BL.score (F.smallMix K t l) u +
        (BL.score (F.regDirection i j t l) (g-F.remMap K g) + a l)‖^2 ≤ x := by
      refine ⟨hs.1,fun l hl he => ?_⟩
      rw [← add_assoc,← F.reg_join K hK h hi hj ht g u he]
      exact hs.2 l hl he
    rw [ite_eq_left hh]
  · split
    · exact Volume.prob_nonneg _ _ F.pos _
    · exact le_rfl

theorem reg_bound {i j : Fin n} (h : F.correlation i j < 1)
    (hi : i ∈ K) (hj : j ∈ K) {t x : ℝ} (ht : t ∈ Set.Ioc (0:ℝ) 1) (hx : 0 ≤ x)
    (a : Vec n) {E : Set (Vec n)} (hE : MeasurableSet E)
    (hfix : ∀ (hK : (Volume.gram F.v K).det ≠ 0) (g u : Vec (d+n)),
      F.regSample i j t ((F.remProj K hK).join g u) ∈ E ↔ F.regSample i j t g ∈ E) :
    (∫ z in E, F.diskPass K x (F.regVariance i j t) a z ∂F.regLaw i j t) ≤
      F.basisMass K * exp (BL.kappa*(K.card - m d x)) * (F.regLaw i j t).real E := by
  let μ := F.regLaw i j t
  have : IsProbabilityMeasure μ := F.regLaw_probability _ _ _
  let p := F.diskPass K x (F.regVariance i j t) a
  have hI : Integrable p μ := F.diskPass_integrable _ _ _ _ _
  by_cases hK : (Volume.gram F.v K).det ≠ 0
  swap
  · have hz : F.basisMass K = 0 := by
      rw [basisMass,Volume.inclusion _ _ F.tight,not_not.mp hK,Complex.zero_re,mul_zero]
    rw [hz,zero_mul,zero_mul]
    exact integral_nonpos fun z => (F.diskPass_le _ _ _ _ z).trans_eq hz
  let P := F.remProj K hK
  let G := F.regSample i j t
  let f (g) := E.indicator p (G g)
  let A := F.basisMass K * exp (BL.kappa*(K.card - m d x))
  have hG : MeasurePreserving G (gaussian (d+n)) μ := ⟨F.regSample_measurable i j t,rfl⟩
  have hf : Integrable f (gaussian (d+n)) := hG.integrable_comp_of_integrable (hI.indicator hE)
  have hm : MeasurableSet (G ⁻¹' E) := hG.measurable hE
  have hp : (∫ z in E, p z ∂μ) = ∫ g, f g ∂gaussian (d+n) := by
    rw [← integral_indicator hE]
    exact integral_map hG.measurable.aemeasurable (hI.indicator hE).aestronglyMeasurable
  have hh (g) : (∫ u, f (P.join g u) ∂gaussian (d+n)) ≤
      (G ⁻¹' E).indicator (fun _ => A) g := by
    by_cases he : G g ∈ E
    · rw [Set.indicator_of_mem (show g ∈ G ⁻¹' E from he)]
      refine F.small_mixed K hK (fun l => BL.score (F.regDirection i j t l)
        (g-F.remMap K g) + a l) hx ⟨ht.1.le,ht.2⟩ (fun u => ?_)
      rw [show f (P.join g u) = p (G (P.join g u)) from
        Set.indicator_of_mem ((hfix hK g u).mpr he) p]
      exact F.diskPass_join K hK h hi hj ht x a g u
    · rw [Set.indicator_of_notMem (show g ∉ G ⁻¹' E from he)]
      refine integral_nonpos fun u => ?_
      exact (Set.indicator_of_notMem (show G (P.join g u) ∉ E from
        mt (hfix hK g u).mp he) p).le
  change (∫ z in E, p z ∂μ) ≤ A * μ.real E
  rw [hp,P.split_integral hf]
  refine (integral_mono (P.split_integrable hf) ((integrable_const A).indicator hm) hh).trans_eq ?_
  rw [integral_indicator hm,setIntegral_const,hG.measureReal_preimage hE.nullMeasurableSet,
    smul_eq_mul,mul_comm]

end C1.Frame

namespace C1.Frame
open ErrorIntegral
variable {d n : ℕ} (F : Frame d n)

lemma reg_rate (K : Sets n) (hk : K.card ≤ 3) (x : ℝ) :
    exp (BL.kappa*(K.card - m d x)) ≤ exp (3*BL.kappa) * exp (-BL.kappa*m d x) := by
  rw [← exp_add,exp_le_exp]
  have h : (K.card:ℝ) ≤ 3 := by exact_mod_cast hk
  linarith only [mul_le_mul_of_nonneg_left h BL.kappa_pos.le]

lemma reg_pass {i j : Fin n} (h : F.correlation i j < 1)
    {t x : ℝ} (ht : t ∈ Set.Ioc (0:ℝ) 1) (hx : 0 ≤ x) (a : Vec n) :
    F.passProb {i,j} (F.regLaw i j t) x (F.regVariance i j t) a ≤
      exp (3*BL.kappa) * exp (-BL.kappa*m d x) := by
  let K := ({i,j} : Sets n)
  have hk : K.card ≤ 3 := by simp [K,F.pair_distinct h]
  have : IsProbabilityMeasure (F.regLaw i j t) := F.regLaw_probability i j t
  have he := F.reg_bound K h (by simp [K]) (by simp [K]) ht hx a MeasurableSet.univ
    (fun _ _ _ => Iff.rfl)
  rw [setIntegral_univ,probReal_univ,mul_one] at he
  rw [passProb,div_le_iff₀ (F.basisMass_pair_pos h),mul_comm _ (F.basisMass _)]
  exact he.trans (mul_le_mul_of_nonneg_left (reg_rate K hk x) (F.basisMass_nonneg _))

lemma reg_low {i j : Fin n} (h : F.correlation i j < 1)
    {t x : ℝ} (ht : t ∈ Set.Ioc (0:ℝ) 1) (hx : 0 ≤ x) (a : Vec n) :
    F.residualLow {i,j} (F.regLaw i j t) (exp (3*BL.kappa) * exp (-BL.kappa*m d x)) x
      (F.regVariance i j t) a := by
  intro l hl E hE
  let K := insert l ({i,j} : Sets n)
  have hi : i ∈ K := by simp [K]
  have hj : j ∈ K := by simp [K]
  have h₀ : l ∈ K := by simp [K]
  have hk : K.card ≤ 3 := by
    rw [show K = insert l ({i,j} : Sets n) from rfl,card_insert_of_notMem (mem_compl.mp hl)]
    simp [F.pair_distinct h]
  have hm : MeasurableSet {z : Vec n | z l ∈ E} := (measurable_pi_apply l) hE
  have he := F.reg_bound K h hi hj ht hx a hm (fun hK g u => by
    simp only [Set.mem_ofPred_eq,F.std_join K hK hi hj h₀])
  exact he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (reg_rate K hk x)
    (F.basisMass_nonneg K)) measureReal_nonneg)

theorem residual_small : F.ResidualSmall BL.kappa (exp (3*BL.kappa)) := by
  intro x hx i j h t ht
  constructor
  · intro θ _
    rw [boundaryH,ite_eq_left h]
    exact F.reg_pass h ht hx.le _
  · intro _
    exact ⟨F.reg_low h ht hx.le _,fun _ _ => F.reg_low h ht hx.le _⟩

end C1.Frame

namespace C1

theorem uniform_residual : UniformResidual :=
  ⟨BL.kappa,exp (3*BL.kappa),BL.kappa_pos,(exp_pos _).le,.of_forall fun _ _ _ F => F.residual_small⟩

end C1
