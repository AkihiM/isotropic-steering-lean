import C1.Compression
import C1.PinMoment
import C1.Winner

/-! The restored, centered test of §7. Keep the residual Gaussian in the
original coordinates. The compressed vectors already lie in the complement. -/
noncomputable section
open Matrix MeasureTheory Set Real
namespace C1.Frame
variable {d n : ℕ} (F : Frame d n)

def cleanSet (i : Fin n) (x : ℝ) (S : Sets n) : Set (Vec d) :=
  {g | i ∈ S ∧ ∀ k ∈ S.erase i, ‖star (F.compressedDirection i k) ⬝ᵥ g‖^2 ≤ x}

def cleanMean (i : Fin n) (x : ℝ) (f : Vec d → ℝ) : ℝ :=
  (∑ S, Volume.prob F.v F.w S * ∫ g in F.cleanSet i x S, f g ∂gaussian d) / F.w i

def cleanProb (i : Fin n) (x : ℝ) := F.cleanMean i x (fun _ => 1)
def cleanMoment (i : Fin n) (x : ℝ) (T : Mat d) :=
  F.cleanMean i x (fun g => quad T g - tr T)

def meanAt (A : Fin n → Mat d) (i : Fin n) (x : ℝ) :=
  tr (A i) + (x - 1) * quad (A i) (F.v i)

lemma clean_meas (i : Fin n) (x : ℝ) (S : Sets n) :
    MeasurableSet (F.cleanSet i x S) := by
  simp only [cleanSet, Set.setOf_and, Set.setOf_forall]
  refine MeasurableSet.inter (by by_cases h : i ∈ S <;> simp [h]) ?_
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => measurableSet_le
    (by unfold dotProduct; fun_prop) measurable_const

lemma clean_symm (i : Fin n) (x : ℝ) (S : Sets n) (g : Vec d) :
    -g ∈ F.cleanSet i x S ↔ g ∈ F.cleanSet i x S := by
  simp [cleanSet,dotProduct_neg]

lemma clean_linear_zero (i : Fin n) (x : ℝ) (S : Sets n) (v : Vec d) :
    (∫ g in F.cleanSet i x S, Tie.lin v g ∂gaussian d) = 0 := by
  let N : Vec d ≃ₗ[ℝ] Vec d := LinearEquiv.neg ℝ
  have hN : MeasurePreserving N (gaussian d) (gaussian d) :=
    gaussian_linear N (fun g => by simp [N])
  let f := (F.cleanSet i x S).indicator (Tie.lin v)
  have hi : Integrable f (gaussian d) := (Tie.lin_int v).indicator (F.clean_meas i x S)
  have he : ∀ g, f (N g) = - f g := by
    intro g
    change f (-g) = _
    by_cases h : g ∈ F.cleanSet i x S <;>
      simp [f, F.clean_symm, h, Tie.lin, dotProduct_neg]
  have hm : AEStronglyMeasurable f (Measure.map N (gaussian d)) := by
    rw [hN.map_eq]; exact hi.aestronglyMeasurable
  have h := integral_map hN.measurable.aemeasurable hm
  simp only [hN.map_eq,he,integral_neg] at h
  rw [← integral_indicator (F.clean_meas i x S)]
  change (∫ g, f g ∂gaussian d) = 0
  linarith

lemma clean_expand (A : Fin n → Mat d) (hA : F.Centered A) (i : Fin n) (z : ℂ) (x : ℝ)
    (hx : ‖z‖^2 = x) :
    F.cleanMean i x (fun g => quad (A i) (pin (F.v i) z g)) =
      F.meanAt A i x * F.cleanProb i x + F.cleanMoment i x (F.transverse A i) := by
  let T := F.transverse A i
  let v := z • F.off A i
  let b := F.meanAt A i x
  have ht : tr T = tr (A i) - quad (A i) (F.v i) := pin_tr _ _ (F.norm_one i)
  have he (g) : quad (A i) (pin (F.v i) z g) =
      b * 1 + (quad T g - tr T) + 2 * Tie.lin v g := by
    rw [ht,pin_expand _ (hA.1 i),hx]
    unfold b meanAt v off T transverse
    ring
  have hi : Integrable (fun g => quad T g - tr T) (gaussian d) :=
    (integrable_quad _).sub (integrable_const _)
  have h (S) : (∫ g in F.cleanSet i x S, quad (A i) (pin (F.v i) z g) ∂gaussian d) =
      b * (∫ _ in F.cleanSet i x S, (1:ℝ) ∂gaussian d) +
      (∫ g in F.cleanSet i x S, quad T g - tr T ∂gaussian d) := by
    have ht' : Integrable (fun g => b*1 + (quad T g - tr T)) (gaussian d) :=
      (integrable_const _).add hi
    simp_rw [he]
    rw [integral_add ht'.integrableOn ((Tie.lin_int v).const_mul (2:ℝ)).integrableOn,
      integral_const_mul,F.clean_linear_zero, mul_zero, add_zero,
      integral_add (integrable_const _) hi.integrableOn, integral_const_mul]
  simp only [cleanMean,cleanProb,cleanMoment,h,mul_add,Finset.sum_add_distrib,
    mul_left_comm (Volume.prob _ _ _) b, ← Finset.mul_sum,add_div,← mul_div_assoc]
  rfl

end C1.Frame
