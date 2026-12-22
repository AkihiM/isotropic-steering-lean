import C1.TwoCopies

/-! The joint score as a steering functional. We use the same Born-rule
condition for general bipartite states and for the isotropic family. -/
noncomputable section
open Matrix MeasureTheory ProbabilityTheory Filter
open scoped ComplexOrder Kronecker
namespace C1.TwoCopies
open Necessity

variable {q : ℕ}

def HasStateLHS (R : Bipartite q) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (ρ : Ω → Mat q),
    IsProbabilityMeasure μ ∧ (∀ i j, Measurable fun ω ↦ ρ ω i j) ∧
    (∀ ω, (ρ ω).PosSemidef ∧ tr (ρ ω) = 1) ∧
    ∀ (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] (M : POVM q Y),
      ∃ κ : Kernel Ω Y, IsMarkovKernel κ ∧ ∀ s, MeasurableSet s → ∀ x : Vec q,
        (∫ ω, (κ ω).real s * quad (ρ ω) x ∂μ) = quad (conditional R (M.effect s)) x

theorem state_isotropic [NeZero q] (η : ℝ) :
    HasStateLHS (isotropic q η) ↔ HasLHS q η := by
  constructor
  · rintro ⟨Ω,m,μ,ρ,hμ,hm,hρ,h⟩
    refine ⟨Ω,m,μ,ρ,hμ,hm,hρ,?_⟩
    intro Y _ _ M
    obtain ⟨κ,hκ,hk⟩ := h Y M
    refine ⟨κ,hκ,fun s hs x ↦ ?_⟩
    rw [hk s hs,conditional_isotropic η _ (M.positive s hs).isHermitian]
  · rintro ⟨Ω,m,μ,ρ,hμ,hm,hρ,h⟩
    refine ⟨Ω,m,μ,ρ,hμ,hm,hρ,?_⟩
    intro Y _ _ M
    obtain ⟨κ,hκ,hk⟩ := h Y M
    refine ⟨κ,hκ,fun s hs x ↦ ?_⟩
    rw [hk s hs,conditional_isotropic η _ (M.positive s hs).isHermitian]

lemma trace_conditional (R : Bipartite q) (A B : Mat q) :
    (R * (A ⊗ₖ B)).trace = (conditional R A * B).trace := by
  simp only [trace,diag_apply,Matrix.mul_apply,conditional,of_apply,kroneckerMap_apply,
    Fintype.sum_prod_type_right,Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun a _ ↦
    Finset.sum_congr rfl fun c _ ↦ ?_
  ring

def conjugate (U : Bases q) : Bases q :=
  ⟨(U.valᴴ)ᵀ, by
    have h : ((U.valᴴ)ᵀ)ᴴ = U.valᵀ := by ext; simp
    have h1 : U.valᴴ * U.val = 1 := U.property.1
    have h2 : U.val * U.valᴴ = 1 := U.property.2
    change ((U.valᴴ)ᵀ)ᴴ * (U.valᴴ)ᵀ = 1 ∧ (U.valᴴ)ᵀ * ((U.valᴴ)ᵀ)ᴴ = 1
    rw [h,← transpose_mul,← transpose_mul,h1,h2,transpose_one]
    exact ⟨rfl,rfl⟩⟩

lemma conjugate_col (U : Bases q) (i : Fin q) :
    Necessity.col (conjugate U) i = star (Necessity.col U i) := rfl

theorem quantum_conditional (R : Bipartite q) (U : Bases q) :
    quantum R U = ∑ i, quad (conditional R ((basisPOVM (conjugate U)).effect {i}))
      (star (Necessity.col (conjugate U) i)) := by
  have he : operator U = ∑ i, (proj (Necessity.col U i))ᵀ ⊗ₖ proj (Necessity.col U i) := by
    ext a b
    simp only [Matrix.sum_apply]
    rfl
  have ht (x : Vec q) : proj (star x) = (proj x)ᵀ := by
    ext i j
    simp [proj,vecMulVec_apply,mul_comm]
  simp only [quantum,he,Finset.mul_sum,trace_sum,Complex.re_sum,trace_conditional,
    basis_singleton,conjugate_col,star_star,ht,← tr_mul_proj,tr]

/-- Restriction to a finite family of projective settings. The response kernels
can be different for each basis. -/
def HasBasisLHS (R : Bipartite q) (s : Finset (Bases q)) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (ρ : Ω → Mat q),
    IsProbabilityMeasure μ ∧ (∀ i j, Measurable fun ω ↦ ρ ω i j) ∧
    (∀ ω, (ρ ω).PosSemidef ∧ tr (ρ ω) = 1) ∧
    ∀ U ∈ s, ∃ κ : Kernel Ω (Fin q), IsMarkovKernel κ ∧ ∀ i (x : Vec q),
      (∫ ω, (κ ω).real {i} * quad (ρ ω) x ∂μ) =
        quad (conditional R ((basisPOVM U).effect {i})) x

theorem restrict_basis {R : Bipartite q} (h : HasStateLHS R) (s : Finset (Bases q)) :
    HasBasisLHS R s := by
  obtain ⟨Ω,m,μ,ρ,hμ,hm,hρ,h⟩ := h
  refine ⟨Ω,m,μ,ρ,hμ,hm,hρ,fun U _ ↦ ?_⟩
  obtain ⟨κ,hκ,hk⟩ := h (Fin q) (basisPOVM U)
  exact ⟨κ,hκ,fun i ↦ hk {i} (measurableSet_singleton i)⟩

variable [NeZero q] {Ω : Type} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ρ : Ω → Mat q}

lemma kernel_bound (hm : ∀ i j, Measurable fun ω ↦ ρ ω i j)
    (hρ : ∀ ω, (ρ ω).PosSemidef ∧ tr (ρ ω) = 1)
    {R : Bipartite q} (U : Bases q) (κ : Kernel Ω (Fin q)) [IsMarkovKernel κ]
    (hk : ∀ i (x : Vec q), (∫ ω, (κ ω).real {i} * quad (ρ ω) x ∂μ) =
      quad (conditional R ((basisPOVM (conjugate U)).effect {i})) x) :
    quantum R U ≤ ∫ ω, score (ρ ω) (conjugate U) ∂μ := by
  let V := conjugate U
  let w (i : Fin q) (ω : Ω) := (κ ω).real {i} * quad (ρ ω) (star (Necessity.col V i))
  have hw (i) : Integrable (w i) μ := by
    refine Integrable.of_bound ?_ 1 ?_
    · exact ((κ.measurable_coe (measurableSet_singleton i)).ennreal_toReal.mul
        (measurable_entry hm (U := fun _ ↦ V) (fun _ _ ↦ measurable_const) i)).aestronglyMeasurable
    · refine ae_of_all _ fun ω ↦ ?_
      unfold w
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg measureReal_nonneg
        (Necessity.quad_nonneg (hρ ω).1 _))]
      exact (mul_le_of_le_one_left (Necessity.quad_nonneg (hρ ω).1 _) measureReal_le_one).trans
        ((le_score _ _ _).trans (score_le_one (hρ ω).1 (hρ ω).2 _))
  calc
    _ = ∫ ω, ∑ i, w i ω ∂μ := by
      rw [quantum_conditional,integral_finsetSum _ (fun i _ ↦ hw i)]
      exact Finset.sum_congr rfl fun i _ ↦ (hk _ _).symm
    _ ≤ _ := by
      refine integral_mono (integrable_finsetSum _ (fun i _ ↦ hw i))
        (integrable_score hm hρ (U := fun _ ↦ V) (fun _ _ ↦ measurable_const)) (fun ω ↦ ?_)
      calc
        _ ≤ ∑ i : Fin q, (κ ω).real {i} * score (ρ ω) V :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (le_score _ _ _) measureReal_nonneg
        _ = _ := by rw [← Finset.sum_mul]; simp [V]

theorem finite_obstruction {R : Bipartite q} (h : Violates R 1) :
    ∃ s, ¬ HasBasisLHS R s := by
  classical
  obtain ⟨s,p,hp,_,hi⟩ := finite_witness h
  refine ⟨s.image conjugate,?_⟩
  rintro ⟨Ω,m,μ,ρ,hμ,hm,hρ,h⟩
  have he := hi μ ρ hm hρ
  have he' : (∫ ω, ∑ U ∈ s, p U * score (ρ ω) (conjugate U) ∂μ) <
      ∑ U ∈ s, p U * quantum R U := by
    simpa only [score,conjugate_col,star_star,one_mul] using he
  rw [integral_finsetSum _ (fun U _ ↦ (integrable_score hm hρ
    (U := fun _ ↦ conjugate U) (fun _ _ ↦ measurable_const)).const_mul _)] at he'
  refine he'.not_ge (Finset.sum_le_sum fun U hU ↦ ?_)
  obtain ⟨κ,hκ,hk⟩ := h (conjugate U) (Finset.mem_image_of_mem _ hU)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (kernel_bound hm hρ U κ hk) (hp U)

theorem no_hidden_state {R : Bipartite q} (h : Violates R 1) : ¬ HasStateLHS R := by
  obtain ⟨s,hs⟩ := finite_obstruction h
  exact fun hl ↦ hs (restrict_basis hl s)

theorem steering_activation (h : SteeringThreshold) :
    ∀ᶠ n : ℕ in atTop, HasStateLHS (critical n) ∧ ¬ HasStateLHS (square (critical n)) ∧
      ∃ s, ¬ HasBasisLHS (square (critical n)) s := by
  filter_upwards [activation h 1 zero_le_one] with n hn
  obtain ⟨h₀,h₁,_,_,hv⟩ := hn
  exact ⟨(state_isotropic _).mpr h₁,no_hidden_state hv,finite_obstruction hv⟩

end C1.TwoCopies

