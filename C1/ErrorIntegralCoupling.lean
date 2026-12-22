import C1.ErrorIntegralDisk

/-!
# Conditional coupling for the remaining disks in §6

The finite volume sample is kept explicit throughout. If the two acceptance
events for the same residual vector disagree, some additional sampled column l
changes its disk test. Passing the other disks can then be estimated in the
sample conditioned on three columns. The new inclusion factor follows from
the Gram determinant, including the case of a singular triple.
-/
noncomputable section
open Real MeasureTheory Set Matrix Finset
namespace C1.Frame
open ErrorIntegral
variable {d n : ℕ} (F : Frame d n)

/-- The mass of bases containing K. -/
def basisMass (K : Finset (Fin n)) : ℝ :=
  ∑ S, if K ⊆ S then Volume.prob F.v F.w S else 0

/-- The unnormalized mass passing the tests outside K. -/
def passMass (K : Finset (Fin n)) (p : Fin n → Prop) : ℝ := by
  classical
  exact ∑ S, if K ⊆ S ∧ ∀ l ∈ S, l ∉ K → p l then Volume.prob F.v F.w S else 0

lemma basisMass_nonneg (K : Finset (Fin n)) : 0 ≤ F.basisMass K := by
  refine sum_nonneg fun S _ => ?_
  split
  · exact Volume.prob_nonneg F.v F.w F.pos S
  exact le_rfl

theorem basisMass_pair_pos {i j : Fin n} (h : F.correlation i j < 1) :
    0 < F.basisMass {i,j} := by
  rw [basisMass, Volume.inclusion F.v F.w F.tight]
  exact Volume.positive_mass F.v F.w _ (F.gram_pair_unit h) F.pos

/-- Inclusion of l after conditioning on a nonparallel pair. -/
theorem third_weight {i j l : Fin n} (h : F.correlation i j < 1)
    (hl : l ∉ ({i,j} : Finset (Fin n))) :
    F.basisMass (insert l {i,j}) / F.basisMass {i,j} =
      F.w l * (1 - F.spanLength i j l ^ 2) := by
  have hgram : (Volume.gram (Volume.projected F.v {i,j}) {l}).det.re =
      mass (F.pairQ i j *ᵥ F.v l) := by
    rw [Matrix.det_unique]
    simp only [Volume.gram, Matrix.of_apply, dot_mass, Complex.ofReal_re]
    rfl
  have he : mass (F.pairQ i j *ᵥ F.v l) = 1 - F.spanLength i j l ^ 2 := by
    rw [spanLength, Real.sq_sqrt (mass_nonneg _), mass_mul, mass_mul, conjTranspose_sub,
      conjTranspose_one, F.pairQ_star, F.pairQ_idem h, comp_idem _ (F.pairQ_idem h),
      quad_sub, quad_one, F.norm_one]
    ring
  rw [basisMass, basisMass, ← Finset.singleton_union, Finset.union_comm,
    Volume.conditional_inclusion F.v F.w _ _ (F.gram_pair_unit h) F.pos F.tight
      (Finset.disjoint_singleton_right.mpr hl), Finset.prod_singleton, hgram, he]

open scoped Classical in
theorem coupled_tests (K : Finset (Fin n)) (p q D : Fin n → Prop)
    (h : ∀ l, p l → ¬ q l → D l) :
    F.passMass K p - F.passMass K q ≤
      ∑ l ∈ Kᶜ, if D l then F.passMass (insert l K) p else 0 := by
  unfold passMass
  simp_rw [ite_sum_zero]
  rw [← sum_sub_distrib, sum_comm (s := Kᶜ)]
  refine sum_le_sum fun S _ => ?_
  have hp := Volume.prob_nonneg F.v F.w F.pos S
  by_cases h₁ : K ⊆ S ∧ ∀ l ∈ S, l ∉ K → p l
  · rw [ite_eq_left h₁]
    by_cases h₂ : K ⊆ S ∧ ∀ l ∈ S, l ∉ K → q l
    · rw [ite_eq_left h₂, sub_self]
      exact sum_nonneg fun _ _ => by split_ifs <;> first | exact hp | exact le_rfl
    rw [ite_eq_right h₂, sub_zero]
    have h₃ : ¬ ∀ l ∈ S, l ∉ K → q l := fun hq => h₂ ⟨h₁.1, hq⟩
    push Not at h₃
    obtain ⟨l,hl,hk,hq⟩ := h₃
    have hd := h l (h₁.2 l hl hk) hq
    have ht : insert l K ⊆ S ∧ ∀ k ∈ S, k ∉ insert l K → p k :=
      ⟨insert_subset_iff.mpr ⟨hl,h₁.1⟩, fun k he hf =>
        h₁.2 k he fun hg => hf (mem_insert_of_mem hg)⟩
    refine le_trans ?_ (single_le_sum
      (fun k _ => by split_ifs <;> first | exact hp | exact le_rfl)
      (show l ∈ Kᶜ from mem_compl.mpr hk))
    rw [ite_eq_left hd, ite_eq_left ht]
  · rw [ite_eq_right h₁]
    apply le_trans (b := 0)
    · split <;> linarith
    exact sum_nonneg fun _ _ => by split_ifs <;> first | exact hp | exact le_rfl

def diskPass (K : Finset (Fin n)) (x : ℝ) (s : Fin n → ℝ) (u : Vec n) (z : Vec n) : ℝ :=
  F.passMass K (fun l => ‖(√(s l) : ℂ) * z l + u l‖^2 ≤ x)

theorem diskPass_integrable (K : Finset (Fin n)) (x : ℝ) (s : Fin n → ℝ) (u : Vec n)
    (μ : Measure (Vec n)) [IsFiniteMeasure μ] : Integrable (F.diskPass K x s u) μ := by
  classical
  unfold diskPass passMass
  refine integrable_finsetSum _ fun S _ => ?_
  let A := {z : Vec n | K ⊆ S ∧ ∀ l ∈ S, l ∉ K → ‖(√(s l) : ℂ) * z l + u l‖^2 ≤ x}
  have hm : MeasurableSet A := by
    unfold A
    rw [ofPred_and]
    refine (MeasurableSet.const _).inter ?_
    simp_rw [ofPred_forall]
    exact .iInter fun l => .iInter fun _ => .iInter fun _ =>
      measurableSet_le (by fun_prop) measurable_const
  convert (integrable_const (μ := μ) (Volume.prob F.v F.w S)).indicator hm using 1
  funext z
  by_cases h : z ∈ A
  · rw [Set.indicator_of_mem h]
    exact ite_eq_left (by exact h)
  · rw [Set.indicator_of_notMem h]
    exact ite_eq_right (by exact h)

/-- Conditional small-maximum estimate on the remaining disks, as an
integral inequality on all measurable events of coordinate l. No choice of
a version of the conditional measure at an individual point is needed. -/
def residualLow (K : Finset (Fin n)) (μ : Measure (Vec n)) (M x : ℝ)
    (s : Fin n → ℝ) (u : Vec n) : Prop :=
  ∀ l ∈ Kᶜ, ∀ E : Set ℂ, MeasurableSet E →
    (∫ z in {z | z l ∈ E}, F.diskPass (insert l K) x s u z ∂μ) ≤
      F.basisMass (insert l K) * M * μ.real {z | z l ∈ E}

theorem measurable_flip (x s : ℝ) (u : ℂ) : MeasurableSet (flip x s u) :=
  ((measurableSet_le (by fun_prop) measurable_const).iff
    (measurableSet_le (by fun_prop) measurable_const)).compl

def passProb (K : Finset (Fin n)) (μ : Measure (Vec n)) (x : ℝ)
    (s : Fin n → ℝ) (u : Vec n) : ℝ :=
  (∫ z, F.diskPass K x s u z ∂μ) / F.basisMass K

private theorem one_side {i j : Fin n} (h : F.correlation i j < 1)
    {μ : Measure (Vec n)} [IsProbabilityMeasure μ]
    {M x : ℝ} (hM : 0 ≤ M) {s : Fin n → ℝ} {u v w : Vec n}
    (hμ : ∀ l ∉ ({i,j} : Finset (Fin n)), MeasurePreserving (fun z : Vec n => z l) μ gaussianLine)
    (hlow : F.residualLow {i,j} μ M x s v)
    (ht : ∀ l (z : ℂ), ‖(√(s l) : ℂ) * z + v l‖^2 ≤ x →
      ¬ ‖(√(s l) : ℂ) * z + w l‖^2 ≤ x → z ∈ flip x (s l) (u l)) :
    F.passProb {i,j} μ x s v - F.passProb {i,j} μ x s w ≤ M * F.diskChanges x i j s u := by
  classical
  let K : Finset (Fin n) := {i,j}
  let E (l : Fin n) := flip x (s l) (u l)
  let A (l : Fin n) := {z : Vec n | z l ∈ E l}
  let Y (l : Fin n) := (A l).indicator (F.diskPass (insert l K) x s v)
  have hm (l : Fin n) : MeasurableSet (A l) :=
    (show Measurable (fun z : Vec n => z l) by fun_prop) (measurable_flip _ _ _)
  have hi (l : Fin n) : Integrable (Y l) μ :=
    (F.diskPass_integrable _ _ _ _ _).indicator (hm l)
  have h1 : (∫ z, F.diskPass K x s v z ∂μ) - (∫ z, F.diskPass K x s w z ∂μ) ≤
      ∑ l ∈ Kᶜ, F.basisMass (insert l K) * M * gaussianLine.real (E l) := by
    rw [← integral_sub (F.diskPass_integrable _ _ _ _ _) (F.diskPass_integrable _ _ _ _ _)]
    refine le_trans (b := ∫ z, ∑ l ∈ Kᶜ, Y l z ∂μ) ?_ ?_
    · apply integral_mono
        ((F.diskPass_integrable _ _ _ _ _).sub (F.diskPass_integrable _ _ _ _ _))
        (integrable_finsetSum _ fun l _ => hi l)
      intro z
      have hp := F.coupled_tests K (fun l => ‖(√(s l) : ℂ) * z l + v l‖^2 ≤ x)
        (fun l => ‖(√(s l) : ℂ) * z l + w l‖^2 ≤ x) (fun l => z l ∈ E l)
        (fun l => ht l (z l))
      refine hp.trans_eq (sum_congr rfl fun l _ => ?_)
      by_cases hh : z ∈ A l
      · rw [ite_eq_left (show z l ∈ E l from hh)]
        exact (Set.indicator_of_mem hh (F.diskPass _ x s v)).symm
      · rw [ite_eq_right (show z l ∉ E l from hh)]
        exact (Set.indicator_of_notMem hh (F.diskPass _ x s v)).symm
    rw [integral_finsetSum _ fun l _ => hi l]
    refine sum_le_sum fun l hl => ?_
    rw [show Y l = _ from rfl, integral_indicator (hm l)]
    refine (hlow l hl (E l) (measurable_flip _ _ _)).trans_eq ?_
    rw [← (hμ l (mem_compl.mp hl)).measureReal_preimage
      (show MeasurableSet (E l) from measurable_flip _ _ _).nullMeasurableSet]
    rfl
  have hh : 0 < F.basisMass K := F.basisMass_pair_pos h
  rw [passProb, passProb, ← sub_div]
  refine (div_le_div_of_nonneg_right h1 hh.le).trans ?_
  rw [sum_div, diskChanges, Finset.mul_sum]
  refine le_trans (b := ∑ l ∈ Kᶜ, M * (F.w l *
      ((1-F.spanLength i j l ^ 2) * gaussianLine.real (E l)))) ?_ ?_
  · refine sum_le_sum fun l hl => ?_
    have he := F.third_weight h (show l ∉ ({i,j} : Finset (Fin n)) from mem_compl.mp hl)
    rw [mul_div_right_comm, mul_div_right_comm, show K = _ from rfl, he]
    exact le_of_eq (by ring)
  apply sum_le_sum_of_subset_of_nonneg (subset_univ Kᶜ)
  · intro l hl hu
    have hd : 0 ≤ 1 - F.spanLength i j l ^ 2 := by
      rw [spanLength, Real.sq_sqrt (mass_nonneg _), mass_mul, conjTranspose_sub,
        conjTranspose_one, F.pairQ_star, comp_idem _ (F.pairQ_idem h), quad_sub, quad_one, F.norm_one]
      have hq := mass_nonneg (F.pairQ i j *ᵥ F.v l)
      rw [mass_mul, F.pairQ_star, F.pairQ_idem h] at hq
      linarith
    exact mul_nonneg hM (mul_nonneg (F.pos l).le (mul_nonneg hd measureReal_nonneg))

/-- No independence assumption on the residual coordinates. Both tests
use exactly the same standardized Gaussian vector and volume sample. -/
theorem coupling {i j : Fin n} (h : F.correlation i j < 1)
    {μ : Measure (Vec n)} [IsProbabilityMeasure μ]
    {M x : ℝ} (hM : 0 ≤ M) {s : Fin n → ℝ} {u : Vec n}
    (hμ : ∀ l ∉ ({i,j} : Finset (Fin n)), MeasurePreserving (fun z : Vec n => z l) μ gaussianLine)
    (hu : F.residualLow {i,j} μ M x s u)
    (hz : F.residualLow {i,j} μ M x s 0) :
    |F.passProb {i,j} μ x s u - F.passProb {i,j} μ x s 0| ≤ M * F.diskChanges x i j s u := by
  rw [abs_sub_le_iff]
  refine ⟨F.one_side h hM hμ hu ?_, F.one_side h hM hμ hz ?_⟩
  · intro l z h1 h2
    simp only [Pi.zero_apply, add_zero] at h2
    exact fun he => h2 (he.mpr h1)
  · intro l z h1 h2
    simp only [Pi.zero_apply, add_zero] at h1
    exact fun he => h2 (he.mp h1)

variable [NeZero n]

/-- Interpolation formula and the two applications of the conditional
small-maximum estimate. In the low correlation range the standardized
residual law and the variances are the same for all boundary phases. -/
def CouplingEstimate (c C : ℝ) : Prop :=
  ∀ x : ℝ, 0 < x →
    ∃ h : Fin n → Fin n → ℝ → ℝ → ℝ,
      |F.tail x - (1 - (1 - exp (-x)) ^ d)| ≤
        ∑ i, ∑ j, F.w i * F.w j * flux x (F.corr i j) (h i j) ∧
      ∀ i j,
        (∀ t ∈ Ioc (0:ℝ) 1, ∀ θ ∈ Ioc (-π) π, |h i j t θ| ≤ C * exp (-c * m d x)) ∧
        (F.corr i j ≤ rho d x → ∀ t ∈ Ioc (0:ℝ) 1,
          ∃ (μ : Measure (Vec n)) (s : Fin n → ℝ),
            IsProbabilityMeasure μ ∧
            (∀ l ∉ ({i,j} : Finset (Fin n)),
              MeasurePreserving (fun z : Vec n => z l) μ gaussianLine) ∧
            (∀ l, 1-(F.spanLength i j l)^2 ≤ s l ∧ s l ≤ 1) ∧
            F.residualLow {i,j} μ (C * exp (-c * m d x)) x s 0 ∧
            ∀ θ ∈ Ioc (-π) π, ∃ u : Vec n,
              (∀ l, ‖u l‖ ≤ 2*F.spanLength i j l*√x) ∧
              h i j t θ = F.passProb {i,j} μ x s u ∧
              F.residualLow {i,j} μ (C * exp (-c * m d x)) x s u)

theorem disk_of_coupling (hd : 2 ≤ d) {c C : ℝ} (hC : 0 ≤ C) (h : F.CouplingEstimate c C) :
    F.DiskInterpolationEstimate c C := by
  intro x hx
  obtain ⟨f,hf,hh⟩ := h x hx
  refine ⟨f,hf,fun i j => ⟨(hh i j).1,?_⟩⟩
  intro hij t ht
  have hc : F.correlation i j < 1 := by
    rw [F.corr_eq] at hij
    unfold correlation
    have hρ := (rho_range hd hx.le).2
    nlinarith [show 0 ≤ rho d x from (rho_range hd hx.le).1.le]
  obtain ⟨μ,s,hμ,hp,hs,hz,hu⟩ := (hh i j).2 hij t ht
  refine ⟨F.passProb {i,j} μ x s 0, fun θ hθ => ?_⟩
  obtain ⟨u,h1,h2,h3⟩ := hu θ hθ
  refine ⟨s,u,hs,h1,?_⟩
  rw [h2]
  exact F.coupling hc (by positivity) hp h3 hz

end C1.Frame
