import C1.MomentDisk

/-! The first variation formula for the centered truncated quadratic
moment in §7, after averaging the fixed-sample identity. -/
noncomputable section
open Matrix MeasureTheory Finset Real
namespace C1.Frame
open ErrorIntegral
variable {d n : ℕ} (F : Frame d n) (T : Mat d)

private def faceTerm (x : ℝ) (i : Fin n) (S : Sets n) (z : ℂ) :=
  Volume.prob F.v F.w S * ∫ g in F.face i x z S,
    F.field T i z (pin (F.v i) z g) ∂gaussian d

private lemma faceTerm_eq (x : ℝ) (i : Fin n) (S : Sets n) (z : ℂ) :
    F.faceTerm T x i S z =
      if i ∈ S then Volume.prob F.v F.w S * F.sharpFace T S i x z else 0 := by
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi, F.disk_face_eq T S i hi]; rfl
  · have he : F.face i x z S = ∅ := by ext; simp [face,hi]
    simp [faceTerm,hi,he]

private lemma faceTerm_cont (x : ℝ) (i : Fin n) (S : Sets n) :
    Continuous (F.faceTerm T x i S) := by
  have hh : F.faceTerm T x i S = fun z =>
      if i ∈ S then Volume.prob F.v F.w S * F.sharpFace T S i x z else 0 :=
    funext (F.faceTerm_eq T x i S)
  rw [hh]
  by_cases hi : i ∈ S
  · rcases (Volume.prob_nonneg F.v F.w F.pos S).eq_or_lt with hz|hp
    · simp [← hz]; exact continuous_const
    · simp only [hi,↓reduceIte]
      exact continuous_const.mul (F.sharpFace_cont T S i hi hp x)
  · simp [hi]; exact continuous_const

lemma faceAmount_cont (i : Fin n) (x : ℝ) : Continuous (F.faceAmount T i x) :=
  continuous_finsetSum _ fun S _ => F.faceTerm_cont T x i S

private lemma faceTerm_avg (x : ℝ) (i : Fin n) :
    circleAverage (F.faceAmount T i x) 0 (√x) =
      ∑ S, if i ∈ S then Volume.prob F.v F.w S *
        circleAverage (F.sharpFace T S i x) 0 (√x) else 0 := by
  have hi (S : Sets n) : IntegrableOn (fun θ => F.faceTerm T x i S (circleMap 0 (√x) θ))
      (Set.Ioc 0 (2*π)) := ((F.faceTerm_cont T x i S).comp (show
        Continuous (circleMap 0 (√x)) by unfold circleMap; fun_prop)).integrableOn_Ioc
  have hh : F.faceAmount T i x = fun z => ∑ S, F.faceTerm T x i S z := rfl
  rw [hh,circleAverage,intervalIntegral.integral_of_le (by positivity),
    integral_finsetSum _ fun S _ => hi S,smul_sum]
  refine sum_congr rfl fun S _ => ?_
  simp_rw [F.faceTerm_eq]
  by_cases h : i ∈ S
  · simp only [h,↓reduceIte,integral_const_mul,circleAverage,
      intervalIntegral.integral_of_le (by positivity : 0 ≤ 2*π),smul_eq_mul]
    ring
  · simp [h]

/-- §7. Gaussian IBP on the sampled intersection of centered disks.
Positive-mass samples suffice, so repeated parallel directions cause no
unaccounted boundary term. -/
theorem moment_formula : F.MomentFormula := by
  intro x hx T hT
  refine ⟨fun i => (F.faceAmount_cont T i x).continuousOn.circleIntegrable (sqrt_nonneg x),?_⟩
  simp_rw [F.faceTerm_avg T x]
  rw [sum_comm,mul_sum]
  unfold diskMoment diskAverage
  refine sum_congr rfl fun S _ => ?_
  simp only [Finset.sum_ite_mem,univ_inter,← Finset.mul_sum]
  rcases (Volume.prob_nonneg F.v F.w F.pos S).eq_or_lt with hz|hp
  · rw [← hz,zero_mul,zero_mul,mul_zero]
  rw [F.disk_ibp T S hT hp hx]
  ring
end C1.Frame
