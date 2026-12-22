import C1.BLProjected
import C1.VolumeSmall
import C1.PairProjection
import C1.Sample

/-! Conditioning on the inclusion of arbitrary linearly independent columns.
The unnormalised projected frame has a Bessel bound of one and its total
loss of weight is exactly the number of conditioned columns. -/
noncomputable section
open Matrix MeasureTheory Real Finset
namespace C1.Frame
open Volume
variable {d n : ℕ} (F : Frame d n) (K : Sets n)

def inclusionMass := ∑ S : Sets n, if K ⊆ S then Volume.prob F.v F.w S else 0
def smallMass (x : ℝ) (u : Fin n → ℂ) :=
  ∑ S : Sets n, if K ⊆ S ∧ ∀ j ∈ S, j ∉ K → ‖u j‖^2 ≤ x then Volume.prob F.v F.w S else 0

variable (hK : (gram F.v K).det ≠ 0)

include hK in
lemma inclusionMass_pos : 0 < F.inclusionMass K := by
  rw [inclusionMass,inclusion _ _ F.tight]
  exact positive_mass _ _ _ hK F.pos

include hK in
lemma projected_kills {i : Fin n} (hi : i ∈ K) : projected F.v K i = 0 := by
  funext a
  exact congrArg (fun M => M a ⟨i,hi⟩) (Q_kills F.v K hK)

include hK in
lemma projected_trace : tr (1-Q F.v K) = K.card := by
  rw [Q,sub_sub_cancel,tr,trace_mul_comm,← Matrix.mul_assoc,← gram_columns,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hK),trace_one,Fintype.card_coe]
  simp

include hK in
lemma projected_deficit : ∑ i, F.w i * (1-mass (projected F.v K i)) = K.card := by
  have he : ∑ i, F.w i * mass (projected F.v K i) = tr (Q F.v K) := by
    have h : ∑ i, (F.w i:ℂ) • proj (projected F.v K i) = Q F.v K :=
      projected_tight _ _ _ hK F.tight
    rw [← h,tr_sum]
    simp only [tr_smul,tr_proj]
  simp only [mul_sub,mul_one,sum_sub_distrib,F.sum_w,he]
  rw [← F.projected_trace K hK,tr_sub',tr_one]

include hK in
lemma projected_contraction (v : Vec d) : quad (Q F.v K) v ≤ mass v := by
  have hh := mass_nonneg ((1-Q F.v K) *ᵥ v)
  rw [mass_mul,conjTranspose_sub,conjTranspose_one,Q_star,comp_idem _ (Q_idem _ _ hK),
    quad_sub,quad_one] at hh
  exact sub_nonneg.mp hh

include hK in
lemma projected_norm (i : Fin n) : mass (projected F.v K i) ≤ 1 := by
  rw [projected,mass_mul,Q_star,Q_idem _ _ hK]
  exact (F.projected_contraction K hK (F.v i)).trans_eq (F.norm_one i)

include hK in
lemma projected_bessel (g : Vec d) :
    (∑ i, F.w i * ‖BL.score (projected F.v K i) g‖^2) ≤ mass g := by
  have h : ∑ i, (F.w i:ℂ) • proj (projected F.v K i) = Q F.v K :=
    projected_tight _ _ _ hK F.tight
  refine le_trans (le_of_eq ?_) (F.projected_contraction K hK g)
  rw [← h,quad_sum]
  simp only [quad_smul,quad_proj,BL.score]

include hK in
theorem small_pointwise (x : ℝ) (u : Fin n → ℂ) :
    F.smallMass K x u ≤ F.inclusionMass K *
      exp (-(∑ i, if x < ‖u i‖^2 then F.w i * mass (projected F.v K i) else 0)) := by
  let J := univ.filter fun i => i ∉ K ∧ x < ‖u i‖^2
  have hd : Disjoint K J := Finset.disjoint_left.mpr fun _ hi hj => (mem_filter.mp hj).2.1 hi
  have he (S : Sets n) : Disjoint S J ↔ ∀ j ∈ S, j ∉ K → ‖u j‖^2 ≤ x := by
    rw [Finset.disjoint_left]
    simp only [J,mem_filter,mem_univ,true_and,not_and,not_lt]
  have h : F.smallMass K x u / F.inclusionMass K = conditionalAvoidance F.v F.w K J := by
    simp only [smallMass,inclusionMass,conditionalAvoidance,he]
  have he' : (∑ i, if x < ‖u i‖^2 then F.w i * mass (projected F.v K i) else 0) =
      ∑ i ∈ J, F.w i * ∑ a, ‖projected F.v K i a‖^2 := by
    unfold J
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ K
    · simp [hi,F.projected_kills K hK hi,mass]
    · simp only [hi,not_false_eq_true,true_and,mass]
  rw [he',mul_comm,← div_le_iff₀ (F.inclusionMass_pos K hK),h]
  exact conditionalAvoidance_le F.v F.w K J hK F.pos F.tight hd

include hK in
theorem small_shifted (a : Fin n → ℂ) {x : ℝ} (hx : 0 ≤ x) {f : Vec d → ℝ}
    (hf : ∀ g, f g ≤ F.smallMass K x (fun i => BL.score (projected F.v K i) g + a i)) :
    (∫ g, f g ∂gaussian d) ≤ F.inclusionMass K *
      exp (BL.kappa * (K.card - (d:ℝ)*exp (-x))) := by
  have hh := BL.projected_disks (projected F.v K) F.w (fun i => (F.pos i).le)
    (F.projected_norm K hK) (F.projected_bessel K hK) a hx (F.inclusionMass_pos K hK).le
    (fun g => (hf g).trans (F.small_pointwise K hK x _))
  rwa [F.projected_deficit K hK,F.sum_w] at hh

end C1.Frame
