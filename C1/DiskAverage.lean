import C1.Scalar
import C1.ResidualSample

/-! Expectations on the event that all columns in the volume sample pass
the centered disk test. No tie-breaking convention is needed. -/
noncomputable section
open MeasureTheory Real Matrix Finset
namespace C1.Frame
variable {d n : ℕ} (F : Frame d n)

def disks (x : ℝ) (S : Sets n) : Set (Vec d) := {g | ∀ j ∈ S, F.X g j ≤ x}

def diskAverage (x : ℝ) (f : Vec d → ℝ) :=
  ∑ S, Volume.prob F.v F.w S * ∫ g in F.disks x S, f g ∂gaussian d

def diskMoment (x : ℝ) (A : Mat d) := F.diskAverage x (fun g => quad A g - tr A)

lemma disks_meas (x : ℝ) (S : Sets n) : MeasurableSet (F.disks x S) := by
  simp only [disks,Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_le (by unfold X dotProduct; fun_prop) measurable_const

lemma disks_iff [NeZero n] (x : ℝ) {S : Sets n} (hs : S.Nonempty) (g : Vec d) :
    g ∈ F.disks x S ↔ F.selectedX S g ≤ x :=
  ⟨fun h => h _ (F.wins hs g).1,fun h j hj => ((F.wins hs g).2 j hj).trans h⟩

theorem disk_average_one [NeZero n] [NeZero d] (x : ℝ) :
    F.diskAverage x (fun _ => 1) = 1 - F.tail x := by
  rw [diskAverage,tail]
  conv_rhs => rw [← Volume.total F.v F.w F.tight,← sum_sub_distrib]
  refine sum_congr rfl fun S _ => ?_
  by_cases hS : S.Nonempty
  · have he : {g | x < F.selectedX S g} = (F.disks x S)ᶜ := by
      ext g
      simp [F.disks_iff x hS]
    rw [setIntegral_const,smul_eq_mul,mul_one,rightTail,he,measureReal_compl (F.disks_meas x S),
      probReal_univ]
    ring
  · simp [not_nonempty_iff_eq_empty.mp hS,Volume.prob,NeZero.ne' d]

end C1.Frame
