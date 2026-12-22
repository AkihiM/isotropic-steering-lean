import C1.ErrorIntegralBasis

/-! The conditional phase average equals the finite volume-weighted
sum over the bases containing the prescribed pair. -/
noncomputable section
open Real MeasureTheory Set Finset Matrix
namespace C1.Frame
open ErrorIntegral
variable {d n : ℕ} (F : Frame d n)

def pairProb (i j : Fin n) (S : Finset (Fin n)) :=
  if ({i,j} : Finset (Fin n)) ⊆ S then Volume.prob F.v F.w S else 0

lemma pairProb_nonneg (i j : Fin n) (S : Finset (Fin n)) : 0 ≤ F.pairProb i j S :=
  ite_nonneg (Volume.prob_nonneg F.v F.w F.pos S) le_rfl

lemma diskPass_unpacked {i j : Fin n} (h : F.correlation i j < 1) {t : ℝ}
    (ht : t ∈ Ioc (0:ℝ) 1) (x θ : ℝ) (g : Vec (d+n)) :
    F.diskPass {i,j} x (F.regVariance i j t) (F.boundaryShift i j x t θ) (F.regSample i j t g) =
      ∑ S, F.pairProb i j S * accept x ((S.erase i).erase j)
        (F.pinPoint i j t (√x:ℂ) (F.boundaryPhase i j x θ) g) := by
  classical
  unfold diskPass passMass
  refine sum_congr rfl fun S _ => ?_
  let p := F.pinPoint i j t (√x:ℂ) (F.boundaryPhase i j x θ) g
  have he (l : Fin n) (hl : l ∉ ({i,j} : Finset (Fin n))) :
      (√(F.regVariance i j t l):ℂ) * F.regSample i j t g l +
        F.boundaryShift i j x t θ l = p l := by
    have hi : l ≠ i := by intro e; exact hl (by simp [e])
    have hj : l ≠ j := by intro e; exact hl (by simp [e])
    unfold p
    rw [F.regSample_eq h hl ht, pinPoint, ite_eq_right hi, ite_eq_right hj]
    rfl
  have hiff : (∀ l ∈ S, l ∉ ({i,j} : Finset (Fin n)) →
      ‖(√(F.regVariance i j t l):ℂ) * F.regSample i j t g l +
        F.boundaryShift i j x t θ l‖^2 ≤ x) ↔
      ∀ l ∈ (S.erase i).erase j, ‖p l‖^2 ≤ x := by
    constructor
    · intro h l hl
      simp only [mem_erase] at hl
      have hn : l ∉ ({i,j} : Finset (Fin n)) := by simp [hl.1,hl.2.1]
      rw [← he l hn]
      exact h l hl.2.2 hn
    intro h l hl hn
    rw [he l hn]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    exact h l (mem_erase.mpr ⟨hn.2,mem_erase.mpr ⟨hn.1,hl⟩⟩)
  simp only [pairProb, accept, diskBit, prod_accept]
  by_cases hk : ({i,j} : Finset (Fin n)) ⊆ S
  · simp only [hk, ite_true, true_and, hiff, mul_ite, mul_one, mul_zero]
    rfl
  · simp [hk]

theorem phaseRest_sum {i j : Fin n} (h : F.correlation i j < 1) {t : ℝ}
    (ht : t ∈ Ioc (0:ℝ) 1) (x θ : ℝ) :
    F.basisMass {i,j} * F.boundaryH i j x t θ =
      ∑ S, F.pairProb i j S * F.phaseRest S i j x t θ := by
  have hm := F.basisMass_pair_pos h
  have : IsProbabilityMeasure (F.regLaw i j t) := F.regLaw_probability _ _ _
  let D := F.diskPass {i,j} x (F.regVariance i j t) (F.boundaryShift i j x t θ)
  have hi : Integrable D (F.regLaw i j t) := F.diskPass_integrable _ _ _ _ _
  have he : (∫ z, D z ∂F.regLaw i j t) =
      ∫ g, D (F.regSample i j t g) ∂gaussian (d+n) :=
    integral_map (F.regSample_measurable i j t).aemeasurable hi.aestronglyMeasurable
  rw [boundaryH, ite_eq_left h, passProb, mul_div_cancel₀ _ hm.ne', he]
  let p := F.pinPoint i j t (√x:ℂ) (F.boundaryPhase i j x θ)
  have hu (S : Finset (Fin n)) (_ : S ∈ Finset.univ) :
      Integrable (fun g => F.pairProb i j S * accept x ((S.erase i).erase j) (p g))
        (gaussian (d+n)) := by
    apply Integrable.const_mul
    exact (integrable_const 1).mono'
      (((accept_meas _ _).comp (F.pin_cont_here _ _ _ _ _).measurable).aestronglyMeasurable)
      (.of_forall fun g => by rw [Real.norm_eq_abs]; exact accept_le _ _ _)
  unfold D
  simp_rw [F.diskPass_unpacked h ht x θ]
  rw [integral_finsetSum _ hu]
  exact sum_congr rfl fun S _ => integral_const_mul _ _


theorem angular_sum {i j : Fin n} (h : F.correlation i j < 1) {t : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1) (x : ℝ) :
    F.basisMass {i,j} * angular x (t*F.corr i j) (F.boundaryH i j x t) =
      ∑ S, F.pairProb i j S * angular x (t*F.corr i j) (F.phaseRest S i j x t) := by
  let a (θ : ℝ) := cos θ * density (t*F.corr i j) x θ
  let Y (S : Finset (Fin n)) (θ : ℝ) := F.pairProb i j S * (a θ * F.phaseRest S i j x t θ)
  have hi (S : Finset (Fin n)) (_ : S ∈ Finset.univ) :
      IntegrableOn (Y S) (Ioc (-π) π) := by
    have hc : Continuous (Y S) :=
      continuous_const.mul ((show Continuous a by unfold a density; fun_prop).mul
        (F.phaseRest_cont S h ht x))
    exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have he (θ : ℝ) : F.basisMass {i,j} * (a θ * F.boundaryH i j x t θ) =
      ∑ S, Y S θ := by
    rw [mul_left_comm, F.phaseRest_sum h ⟨ht.1,ht.2.le⟩, Finset.mul_sum]
    exact sum_congr rfl fun S _ => mul_left_comm _ _ _
  rw [angular, ← mul_div_assoc, ← integral_const_mul]
  change (∫ θ in Ioc (-π) π, F.basisMass {i,j} * (a θ * F.boundaryH i j x t θ)) / _ = _
  simp_rw [he]
  rw [integral_finsetSum _ hi, Finset.sum_div]
  refine sum_congr rfl fun S _ => ?_
  rw [angular, ← mul_div_assoc, ← integral_const_mul]

theorem derivative_sum {i j : Fin n} (h : F.correlation i j < 1) {t : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1) {x : ℝ} (hx : 0 < x) :
    F.basisMass {i,j} * (F.corr i j * x *
      angular x (t*F.corr i j) (F.boundaryH i j x t)) =
      ∑ S, F.pairProb i j S * F.boundaryPair S i j x t := by
  rw [mul_left_comm, F.angular_sum h ht, Finset.mul_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [F.boundaryPair_eq S hx h ht, mul_left_comm]

theorem sum_boundary_pair [NeZero n] {i j : Fin n} (h : F.correlation i j < 1)
    {x : ℝ} (hx : 0 < x) :
    F.w i * F.w j * signedFlux x (F.corr i j) (F.boundaryH i j x) =
      ∑ S, F.pairProb i j S * ∫ t in Ioc (0:ℝ) 1, F.boundaryPair S i j x t := by
  rw [signedFlux, ← mul_assoc, ← F.pair_mass (F.pair_distinct h), ← integral_const_mul]
  let Y (S : Finset (Fin n)) (t : ℝ) := F.pairProb i j S * F.boundaryPair S i j x t
  have hi (S : Finset (Fin n)) (_ : S ∈ Finset.univ) : IntegrableOn (Y S) (Ioc (0:ℝ) 1) :=
    (F.boundaryPair_int S hx h).const_mul _
  refine Eq.trans (b := ∫ t in Ioc (0:ℝ) 1, ∑ S, Y S t) ?_ ?_
  · refine integral_congr_ae ?_
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact F.derivative_sum h ht hx
  rw [integral_finsetSum _ hi]
  exact sum_congr rfl fun S _ => integral_const_mul _ _

end C1.Frame
