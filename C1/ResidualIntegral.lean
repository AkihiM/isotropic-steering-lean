import C1.DiskAverage
import C1.SliceForm

/-! Disintegration and reindexing for the restored probability and
quadratic moment in §7. -/
noncomputable section
open Matrix MeasureTheory Real Finset
namespace C1.Frame
variable {d n : ℕ} (F : Frame (d+1) n) (i : Fin n) (V : Slice (F.v i))

lemma lower_disks (x : ℝ) (T : Sets (F.remaining i)) :
    (fun g => V.Uᴴ *ᵥ g) ⁻¹' (F.lower i V).disks x T = F.cleanSet i x (F.extendSample i T) := by
  ext g
  simp only [Set.mem_preimage,disks,cleanSet,Set.mem_setOf_eq,F.erase_extend,
    show i ∈ F.extendSample i T from mem_insert_self _ _,true_and,mem_map]
  simp only [X,lower,V.inner (F.residual_orth i _)]
  constructor
  · rintro h k ⟨a,ha,rfl⟩; exact h a ha
  · intro h a ha; exact h _ ⟨a,ha,rfl⟩

lemma lower_transfer (x : ℝ) {f : Vec d → ℝ} (hi : Integrable f (gaussian d)) :
    (F.lower i V).diskAverage x f = F.cleanMean i x (fun g => f (V.Uᴴ *ᵥ g)) := by
  let h (S : Sets n) := ∫ g in F.cleanSet i x S, f (V.Uᴴ *ᵥ g) ∂gaussian (d+1)
  have hz (S) (hn : i ∉ S) : h S = 0 := by
    have he : F.cleanSet i x S = ∅ := by ext; simp [cleanSet,hn]
    simp [h,he]
  refine Eq.trans ?_ (F.lower_average i V h hz)
  apply sum_congr rfl
  intro T _
  congr 1
  let A := (F.lower i V).disks x T
  have ha : MeasurableSet A := (F.lower i V).disks_meas x T
  have hm : AEStronglyMeasurable (A.indicator f) (Measure.map V.Uᴴ.mulVec (gaussian (d+1))) := by
    rw [V.law.map_eq]; exact (hi.indicator ha).aestronglyMeasurable
  have hh := integral_map V.law.measurable.aemeasurable hm
  rw [V.law.map_eq,integral_indicator ha] at hh
  refine hh.trans ?_
  unfold h
  rw [← F.lower_disks i V,← integral_indicator (V.law.measurable ha)]
  rfl

lemma lower_clean [NeZero d] [NeZero (F.remaining i)] (x : ℝ) :
    F.cleanProb i x = 1 - (F.lower i V).tail x :=
  (F.lower_transfer i V x (integrable_const 1)).symm.trans ((F.lower i V).disk_average_one x)

lemma lower_moment (x : ℝ) (A : Mat (d+1)) (h : (1-proj (F.v i))*A*(1-proj (F.v i)) = A) :
    F.cleanMoment i x A = (F.lower i V).diskMoment x (V.form A) := by
  have hi : Integrable (fun g => quad (V.form A) g - tr (V.form A)) (gaussian d) :=
    (integrable_quad _).sub (integrable_const _)
  rw [diskMoment,F.lower_transfer i V x hi]
  simp_rw [V.tr_form A h,V.quad_form A h]
  rfl

end C1.Frame
