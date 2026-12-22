import C1.ErrorIntegralConditioning

/-!
# The boundary formula, without a differentiability assumption on indicators

Take the smooth comparison identity on each basis, pass to the two disk
faces, then disintegrate the finite sum over the ordered pairs. Singular
subsets have mass zero. Parallel columns never appear together in a basis.
-/
noncomputable section
open Real MeasureTheory Set Finset Matrix
namespace C1.Frame
open ErrorIntegral
variable {d n : ℕ} (F : Frame d n)

def basisContribution (x : ℝ) (i j : Fin n) (S : Finset (Fin n)) :=
  if F.correlation i j < 1 then
    F.pairProb i j S * ∫ t in Ioc (0:ℝ) 1, F.boundaryPair S i j x t
  else 0

theorem basisContribution_sum [NeZero n] {x : ℝ} (hx : 0 < x) (i j : Fin n) :
    F.w i * F.w j * signedFlux x (F.corr i j) (F.boundaryH i j x) =
      ∑ S, F.basisContribution x i j S := by
  by_cases h : F.correlation i j < 1
  · simp only [basisContribution, h, ite_true, F.sum_boundary_pair h hx]
  have hc : F.corr i j = 1 :=
    le_antisymm (F.corr_le_one i j) (by rw [corr_eq]; exact not_lt.mp h)
  simp [basisContribution, h, hc, signedFlux]

lemma basisContribution_eq (x : ℝ) (S : Finset (Fin n)) (i j : Fin n) :
    F.basisContribution x i j S =
      if i ∈ S then if j ∈ S.erase i then
        Volume.prob F.v F.w S * ∫ t in Ioc (0:ℝ) 1, F.boundaryPair S i j x t
      else 0 else 0 := by
  rw [basisContribution, pairProb]
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ S.erase i
    · have h1 := Finset.mem_erase.mp hj
      have hu : ({i,j} : Finset (Fin n)) ⊆ S :=
        Finset.insert_subset_iff.mpr ⟨hi, Finset.singleton_subset_iff.mpr h1.2⟩
      rw [ite_eq_left hi, ite_eq_left hj, ite_eq_left hu]
      rcases (Volume.prob_nonneg F.v F.w F.pos S).eq_or_lt with hz | hs
      · simp [← hz]
      · rw [ite_eq_left (F.pair_on_basis S hs hi hj)]
    rw [ite_eq_left hi, ite_eq_right hj]
    by_cases he : j = i
    · subst j
      simp [correlation, dot_mass]
    have hn : j ∉ S := fun hm => hj (mem_erase.mpr ⟨he,hm⟩)
    simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, hn]
  simp [Finset.insert_subset_iff, hi]

variable [NeZero n]

theorem basisContribution_total (hd : 0 < d) {x : ℝ} (hx : 0 < x)
    (S : Finset (Fin n)) :
    (∑ i, ∑ j, F.basisContribution x i j S) =
      Volume.prob F.v F.w S * (1-rightTail d (F.selectedX S) x - (1-exp (-x))^d) := by
  have he (i : Fin n) : (∑ j, F.basisContribution x i j S) =
      if i ∈ S then ∑ j ∈ S.erase i,
        Volume.prob F.v F.w S * ∫ t in Ioc (0:ℝ) 1, F.boundaryPair S i j x t
      else 0 := by
    simp_rw [F.basisContribution_eq]
    by_cases hi : i ∈ S
    · simp only [hi, ite_true, Finset.sum_ite_mem_eq]
    simp [hi]
  simp_rw [he]
  rw [Finset.sum_ite_mem_eq]
  rcases (Volume.prob_nonneg F.v F.w F.pos S).eq_or_lt with hz | hs
  · simp [← hz]
  rw [F.boundary_on_basis S hd hs hx, Finset.mul_sum]
  exact sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm

theorem boundary_formula (hd : 0 < d) : F.BoundaryFormula := by
  intro x hx
  simp_rw [F.basisContribution_sum hx]
  rw [show (∑ i, ∑ j, ∑ S, F.basisContribution x i j S) =
      ∑ S, ∑ i, ∑ j, F.basisContribution x i j S from by
        simp_rw [show ∀ i, (∑ j, ∑ S, F.basisContribution x i j S) =
          ∑ S, ∑ j, F.basisContribution x i j S from fun i => Finset.sum_comm]
        exact Finset.sum_comm]
  simp_rw [F.basisContribution_total hd hx, mul_sub, mul_one, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, Volume.total F.v F.w F.tight, one_mul]
  rfl

theorem scalar_of_residual (hd : 2 ≤ d) (hL : 2 ≤ log d) {c C : ℝ} (hC : 0 ≤ C)
    (h : F.ResidualSmall c C) : F.ScalarEstimate c (48*C*scalarConst) :=
  F.scalar_of_boundary hd hL hC (F.boundary_formula (by omega)) h

end C1.Frame
