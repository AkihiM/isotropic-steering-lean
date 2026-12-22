import C1.ErrorIntegralAngle

/-! Rotational symmetry removes the common boundary phase. -/
noncomputable section
open Real MeasureTheory Set Matrix Filter
open scoped Topology
namespace C1
open ErrorIntegral
variable {d n : ℕ}

theorem integral_rotate (f : Vec d → ℝ) {e : ℂ} (he : ‖e‖ = 1) :
    (∫ g, f (e • g) ∂gaussian d) = ∫ g, f g ∂gaussian d := by
  let T := (LinearEquiv.smulOfNeZero ℂ (Vec d) e
    (norm_ne_zero_iff.mp (he.trans_ne one_ne_zero))).restrictScalars ℝ
  have ht : MeasurePreserving T (gaussian d) (gaussian d) := by
    apply gaussian_linear
    intro g
    change (∑ l, ‖(e • g) l‖^2) = _
    simp [he]
  exact ht.integral_comp T.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding f

namespace Frame
variable (F : Frame d n) (S : Finset (Fin n))

lemma rest_turn (i j : Fin n) (x t : ℝ) {e : ℂ} (he : ‖e‖ = 1) (z w : ℂ) :
    F.rest S i j x t (e*z) (e*w) = F.rest S i j x t z w := by
  unfold rest
  rw [← integral_rotate _ he]
  refine integral_congr_ae (.of_forall fun g => Finset.prod_congr rfl fun l hl => ?_)
  have hu : F.pinPoint i j t (e*z) (e*w) (e • g) l = e * F.pinPoint i j t z w g l := by
    unfold pinPoint
    split
    · rfl
    split
    · rfl
    rw [dotProduct_smul, smul_eq_mul, regShift, regShift]
    ring
  rw [diskBit, diskBit, hu, norm_mul, he, one_mul]

def phaseRest (i j : Fin n) (x t θ : ℝ) :=
  F.rest S i j x t (√x:ℂ) (F.boundaryPhase i j x θ)

lemma phaseRest_cont {i j : Fin n} (h : F.correlation i j < 1) {t : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1) (x : ℝ) : Continuous (F.phaseRest S i j x t) := by
  have he : Continuous (fun θ => ((√x:ℂ),F.boundaryPhase i j x θ)) := by
    simp_rw [F.phase_eval]
    unfold circle; fun_prop
  unfold phaseRest
  simpa only [Function.comp_def] using (F.rest_cont S h ht x).comp he

lemma circlePair_cont {i j : Fin n} (h : F.correlation i j < 1) {t : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1) (x θ : ℝ) : Continuous (F.circlePair S i j x t θ) := by
  have he : Continuous (fun η => (circle x θ,circle x η)) := by unfold circle; fun_prop
  unfold circlePair
  simpa only [Function.comp_def] using!
    ((F.pairWeight_cont i j t).comp he).mul ((F.rest_cont S h ht x).comp he)

lemma circlePair_shift {x : ℝ} (hx : 0 < x) {i j : Fin n}
    (h : F.correlation i j < 1) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) (θ a : ℝ) :
    F.circlePair S i j x t θ (a+(θ+F.offset i j)) =
      F.corr i j * x * (cos a * density (t*F.corr i j) x a) * F.phaseRest S i j x t a := by
  have hz : circle x θ = turn θ * (√x:ℂ) := mul_comm _ _
  have hw : circle x (a+(θ+F.offset i j)) = turn θ * F.boundaryPhase i j x a := by
    rw [F.phase_eval]
    change (√x:ℂ) * turn _ = turn θ * (turn _ * ((√x:ℂ)*turn a))
    rw [turn_add, turn_add]
    ring
  rw [circlePair, hz, hw, F.pairWeight_turn i j t (turn_norm θ),
    F.rest_turn S i j x t (turn_norm θ), F.pairWeight_eval hx h ht]
  rfl

lemma circlePair_integral {x : ℝ} (hx : 0 < x) {i j : Fin n}
    (h : F.correlation i j < 1) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (θ : ℝ) :
    average (fun q => F.circlePair S i j x t θ q.2) =
      F.corr i j * x * angular x (t*F.corr i j) (F.phaseRest S i j x t) := by
  have hp : Function.Periodic (F.circlePair S i j x t θ) (2*π) := by
    intro a
    rw [circlePair, circlePair, circle_periodic]
  rw [average_angle (F.circlePair_cont S h ht x θ), ← angle_shift hp (θ + F.offset i j),
    angular, ← mul_div_assoc, ← integral_const_mul]
  refine congrArg (· / (2*π)) (integral_congr_ae (.of_forall fun a => ?_))
  simp only [F.circlePair_shift S hx h (show t ∈ Ioc (0:ℝ) 1 from ⟨ht.1,ht.2.le⟩)]
  ring

lemma boundaryPair_eq {x : ℝ} (hx : 0 < x) {i j : Fin n}
    (h : F.correlation i j < 1) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    F.boundaryPair S i j x t =
      F.corr i j * x * angular x (t*F.corr i j) (F.phaseRest S i j x t) := by
  rw [boundaryPair]
  simp_rw [F.circlePair_integral S hx h ht]
  unfold ErrorIntegral.average
  rw [integral_mul_const]
  have he : (∫ p in box, weight p) = 1 := by simpa [ErrorIntegral.average] using average_one
  rw [he, one_mul]

end Frame
end C1
