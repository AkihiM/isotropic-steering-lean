import C1.BorelPOVM
import C1.HaarScore
import C1.Decomposition

/-!
# A projective steering witness

The response kernel is used for just one basis at a time. Only the score
with the maximum taken over its outcomes is averaged over bases.
-/
noncomputable section
open MeasureTheory Matrix ProbabilityTheory
open scoped ComplexOrder

namespace C1.Necessity

variable {d : ℕ}

theorem mass_col (U : unitary (Mat d)) (i : Fin d) : mass (col U i) = 1 := by
  apply Complex.ofReal_injective
  rw [← dot_mass]
  have h : (U : Mat d)ᴴ * (U : Mat d) = 1 := U.property.1
  simpa [Matrix.mul_apply, col, dotProduct, conjTranspose_apply] using
    congrArg (fun A : Mat d ↦ A i i) h

theorem sum_proj_col (U : unitary (Mat d)) : ∑ i, proj (col U i) = 1 := by
  have h : (U : Mat d) * (U : Mat d)ᴴ = 1 := U.property.2
  ext i j
  simpa [Matrix.sum_apply, proj, col, vecMulVec_apply, Matrix.mul_apply, conjTranspose_apply]
    using congrArg (fun A : Mat d ↦ A i j) h

theorem sum_proj_star_col (U : unitary (Mat d)) : ∑ i, proj (star (col U i)) = 1 := by
  have h (v : Vec d) : proj (star v) = (proj v)ᵀ := by
    ext i j
    simp [proj, vecMulVec_apply, mul_comm]
  simp_rw [h, ← Matrix.transpose_sum, sum_proj_col, transpose_one]

theorem quad_nonneg {A : Mat d} (ha : A.PosSemidef) (x : Vec d) : 0 ≤ quad A x :=
  (Complex.nonneg_iff.mp (ha.dotProduct_mulVec_nonneg x)).1

/-- Alice's sharp measurement in one basis, on the full finite sigma-algebra. -/
def basisPOVM (U : unitary (Mat d)) : POVM d (Fin d) where
  effect s := ∑ i, s.indicator (fun j ↦ proj (col U j)) i
  positive s _ := by
    suffices ∀ t : Finset (Fin d),
        (∑ i ∈ t, s.indicator (fun j ↦ proj (col U j)) i).PosSemidef from this _
    intro t
    induction t using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact PosSemidef.zero
    | @insert i t hi ih =>
      rw [Finset.sum_insert hi]
      refine PosSemidef.add ?_ ih
      by_cases h : i ∈ s
      · rw [Set.indicator_of_mem h]
        exact proj_psd _
      · rw [Set.indicator_of_notMem h]
        exact PosSemidef.zero
  total := by simp [sum_proj_col]
  law x := ∑ i, (quad (proj (col U i)) x).toNNReal • Measure.dirac i
  finite _ := by infer_instance
  evaluate x s hs := by
    rw [quad_sum, measureReal_def, _root_.sum_apply, ENNReal.toReal_sum
      (fun _ _ ↦ measure_ne_top _ _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← measureReal_def, measureReal_nnreal_smul_apply, Real.coe_toNNReal _
      (quad_nonneg (proj_psd _) _), measureReal_def, Measure.dirac_apply' _ hs]
    by_cases h : i ∈ s <;> simp [h]

@[simp] theorem basis_singleton (U : unitary (Mat d)) (i : Fin d) :
    (basisPOVM U).effect {i} = proj (col U i) := by
  simp [basisPOVM, Set.indicator]

theorem payoff (U : unitary (Mat d)) (i : Fin d) (η : ℝ) :
    quad (conditionalState η ((basisPOVM U).effect {i})) (star (col U i)) =
      (η + (1 - η) / d) / d := by
  rw [Borel.cond_quad, star_star, basis_singleton, noise, quad_add, quad_smul, quad_smul,
    quad_one, quad_proj, tr_proj, dot_mass, mass_col]
  simp

variable [NeZero d]

omit [NeZero d] in
theorem basis_partition (A : Mat d) (U : unitary (Mat d)) :
    ∑ i, quad A (star (col U i)) = tr A := by
  simp_rw [← tr_mul_proj, ← tr_sum, ← Finset.mul_sum, sum_proj_star_col, mul_one]

theorem le_score (A : Mat d) (U : unitary (Mat d)) (i : Fin d) :
    quad A (star (col U i)) ≤ score A U :=
  Finset.le_sup' (fun j ↦ quad A (star (col U j))) (Finset.mem_univ i)

theorem score_nonneg {A : Mat d} (ha : A.PosSemidef) (U : unitary (Mat d)) :
    0 ≤ score A U := (quad_nonneg ha _).trans (le_score _ _ 0)

theorem score_le_one {A : Mat d} (ha : A.PosSemidef) (ht : tr A = 1)
    (U : unitary (Mat d)) : score A U ≤ 1 := by
  rw [score, Finset.sup'_le_iff]
  intro i hi
  exact (Finset.single_le_sum (f := fun j ↦ quad A (star (col U j)))
    (fun _ _ ↦ quad_nonneg ha _) hi).trans_eq ((basis_partition _ _).trans ht)

variable {Ω : Type} [MeasurableSpace Ω] {ρ : Ω → Mat d}

omit [NeZero d] in
theorem measurable_entry (hρ : ∀ i j, Measurable fun ω ↦ ρ ω i j)
    {U : Ω → unitary (Mat d)} (hU : ∀ i j, Measurable fun ω ↦ (U ω : Mat d) i j)
    (i : Fin d) : Measurable (fun ω ↦ quad (ρ ω) (star (col (U ω) i))) := by
  simp only [quad, star_star, mulVec, dotProduct, col, Pi.star_apply]
  apply Complex.continuous_re.measurable.comp
  exact Finset.measurable_fun_sum _ fun j _ ↦ (hU j i).mul
    (Finset.measurable_fun_sum _ fun k _ ↦ (hρ j k).mul (continuous_star.measurable.comp (hU k i)))

theorem measurable_score (hρ : ∀ i j, Measurable fun ω ↦ ρ ω i j)
    {U : Ω → unitary (Mat d)} (hU : ∀ i j, Measurable fun ω ↦ (U ω : Mat d) i j) :
    Measurable (fun ω ↦ score (ρ ω) (U ω)) := by
  have h := Finset.measurable_sup' Finset.univ_nonempty
    (f := fun i ω ↦ quad (ρ ω) (star (col (U ω) i)))
    (fun i _ ↦ measurable_entry hρ hU i)
  convert h using 1
  funext ω
  rw [Finset.sup'_apply]
  rfl

theorem integrable_score {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hρ : ∀ i j, Measurable fun ω ↦ ρ ω i j)
    (hpos : ∀ ω, (ρ ω).PosSemidef ∧ tr (ρ ω) = 1)
    {U : Ω → unitary (Mat d)} (hU : ∀ i j, Measurable fun ω ↦ (U ω : Mat d) i j) :
    Integrable (fun ω ↦ score (ρ ω) (U ω)) μ := by
  apply Integrable.of_bound (measurable_score hρ hU).aestronglyMeasurable 1
  refine ae_of_all _ fun ω ↦ ?_
  simp only [Real.norm_eq_abs, abs_of_nonneg (score_nonneg (hpos ω).1 _)]
  exact score_le_one (hpos ω).1 (hpos ω).2 _

/-- No kernel measurability in U is required or assumed. -/
theorem fixed_basis {μ : Measure Ω} [IsProbabilityMeasure μ] {η : ℝ}
    (hρ : ∀ i j, Measurable fun ω ↦ ρ ω i j)
    (hpos : ∀ ω, (ρ ω).PosSemidef ∧ tr (ρ ω) = 1)
    (hs : Simulates μ ρ η) (U : unitary (Mat d)) :
    η + (1 - η) / d ≤ ∫ ω, score (ρ ω) U ∂μ := by
  obtain ⟨κ,hκ,hk⟩ := hs (Fin d) (basisPOVM U)
  let w (i : Fin d) (ω : Ω) := (κ ω).real {i} * quad (ρ ω) (star (col U i))
  have hwei (i) : Integrable (w i) μ := by
    refine Integrable.of_bound ?_ 1 ?_
    · exact ((κ.measurable_coe (measurableSet_singleton i)).ennreal_toReal.mul
        (measurable_entry hρ (U := fun _ ↦ U) (fun _ _ ↦ measurable_const) i)).aestronglyMeasurable
    · refine ae_of_all _ fun ω ↦ ?_
      unfold w
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg measureReal_nonneg
        (quad_nonneg (hpos ω).1 _))]
      exact (mul_le_of_le_one_left (quad_nonneg (hpos ω).1 _) measureReal_le_one).trans
        ((le_score _ _ _).trans (score_le_one (hpos ω).1 (hpos ω).2 _))
  have he (i) : (∫ ω, w i ω ∂μ) = (η + (1 - η) / d) / d :=
    (hk {i} (measurableSet_singleton _) _).trans (payoff _ _ _)
  calc
    _ = ∫ ω, ∑ i, w i ω ∂μ := by
      rw [integral_finsetSum _ (fun i _ ↦ hwei i)]
      simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne d) : (d : ℝ) ≠ 0)]
    _ ≤ _ := by
      apply integral_mono (integrable_finsetSum _ (fun i _ ↦ hwei i))
        (integrable_score hρ hpos (U := fun _ ↦ U) (fun _ _ ↦ measurable_const))
      intro ω
      calc
        _ ≤ ∑ i : Fin d, (κ ω).real {i} * score (ρ ω) U :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (le_score _ _ _) measureReal_nonneg
        _ = _ := by rw [← Finset.sum_mul]; simp

omit [NeZero d] in
lemma basis_measurable (i j : Fin d) :
    Measurable (fun U : Bases d ↦ U.val i j) :=
  (continuous_subtypeVal.matrix_elem i j).measurable

lemma integrable_score_const {A : Mat d} (ha : A.PosSemidef) (ht : tr A = 1) :
    Integrable (score A) (basisLaw d) :=
  integrable_score (ρ := fun _ ↦ A) (fun _ _ ↦ measurable_const) (fun _ ↦ ⟨ha,ht⟩)
    (U := id) basis_measurable

/-- The maximum over outcomes is convex in the hidden state. -/
theorem mixed_score_mean {A : Mat d} (ha : A.PosSemidef) (ht : tr A = 1) :
    (∫ U, score A U ∂basisLaw d) ≤ H d / d := by
  obtain ⟨v,w,hv,hw,he⟩ := psd_decomp ha
  have hsum : ∑ i, w i = 1 := by
    rw [he, tr_sum] at ht
    simpa only [tr_smul, tr_proj, hv, mul_one] using ht
  have hvi (j) : Integrable (fun U ↦ w j * score (proj (v j)) U) (basisLaw d) :=
    (integrable_score_const (proj_psd _) ((tr_proj _).trans (hv j))).const_mul _
  calc
    _ ≤ ∫ U, ∑ j, w j * score (proj (v j)) U ∂basisLaw d := by
      apply integral_mono (integrable_score_const ha ht)
        (integrable_finsetSum _ (fun i _ ↦ hvi i))
      intro U
      rw [score, Finset.sup'_le_iff]
      intro i _
      rw [he,quad_sum]
      exact Finset.sum_le_sum fun j _ ↦ by
        rw [quad_smul]
        exact mul_le_mul_of_nonneg_left (le_score _ _ _) (hw j)
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ ↦ hvi i)]
      simp_rw [integral_const_mul, pure_score_mean _ (hv _), ← Finset.sum_mul, hsum, one_mul]

/-- Average only the continuous basis score. All measurement responses have
already been eliminated by the pointwise maximum. -/
theorem model_bound {μ : Measure Ω} [IsProbabilityMeasure μ] {η : ℝ}
    (hρ : ∀ i j, Measurable fun ω ↦ ρ ω i j)
    (hpos : ∀ ω, (ρ ω).PosSemidef ∧ tr (ρ ω) = 1)
    (hs : Simulates μ ρ η) : η + (1 - η) / d ≤ H d / d := by
  have hi : Integrable (Function.uncurry (fun (U : Bases d) (ω : Ω) ↦ score (ρ ω) U))
      ((basisLaw d).prod μ) :=
    integrable_score (ρ := fun x : Bases d × Ω ↦ ρ x.2) (U := fun x ↦ x.1)
      (fun i j ↦ (hρ i j).comp measurable_snd) (fun p ↦ hpos p.2)
      (fun i j ↦ (basis_measurable i j).comp measurable_fst)
  calc
    _ = ∫ _U, η + (1 - η) / d ∂basisLaw d := by simp
    _ ≤ ∫ U, ∫ ω, score (ρ ω) U ∂μ ∂basisLaw d :=
      integral_mono (integrable_const _) hi.integral_prod_left (fixed_basis hρ hpos hs)
    _ = ∫ ω, ∫ U, score (ρ ω) U ∂basisLaw d ∂μ := integral_integral_swap hi
    _ ≤ ∫ _ω, H d / d ∂μ := integral_mono hi.integral_prod_right (integrable_const _)
      (fun ω ↦ mixed_score_mean (hpos ω).1 (hpos ω).2)
    _ = _ := by simp

omit [NeZero d] in
theorem necessary (hd : 2 ≤ d) {η : ℝ} (h : HasLHS d η) : η ≤ threshold d := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨Ω,m,μ,ρ,hμ,hρ,hpos,hs⟩ := h
  have hq := model_bound hρ hpos hs
  have hd1 : (1 : ℝ) < d := by exact_mod_cast show 1 < d by omega
  have hd0 : (0 : ℝ) < d := by linarith
  rw [threshold, le_div_iff₀ (sub_pos.mpr hd1)]
  field_simp at hq
  linarith

end C1.Necessity

