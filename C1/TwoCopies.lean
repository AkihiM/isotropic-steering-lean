import C1.TwoCopiesFinite

/-!
# Single and double copies at the threshold

The two-copy witness itself is unconditional. The additional assertion of
single-copy unsteerability uses the single-copy threshold theorem.
-/
noncomputable section
open Matrix MeasureTheory Filter
open scoped ComplexOrder Kronecker
namespace C1.TwoCopies

variable {d : ℕ}

lemma threshold_range (hd : 2 ≤ d) : 0 ≤ threshold d ∧ threshold d ≤ 1 := by
  have hd' : (1 : ℝ) < d := by exact_mod_cast show 1 < d by omega
  have hs : 1 ≤ H d := by
    have : NeZero d := ⟨by omega⟩
    unfold H
    simpa using Finset.single_le_sum (f := fun i : Fin d => ((i.val : ℝ)+1)⁻¹)
      (fun i _ => by positivity) (Finset.mem_univ 0)
  unfold threshold
  refine ⟨div_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hd'.le),?_⟩
  rw [div_le_one (sub_pos.mpr hd')]
  exact sub_le_sub (H_le d) le_rfl

lemma entangled_psd (d : ℕ) : (entangled d).PosSemidef := by
  let v (p : Pair d) : ℂ := if p.1 = p.2 then 1 else 0
  have he : entangled d = (d : ℂ)⁻¹ • vecMulVec v (star v) := by
    ext x y
    by_cases hx : x.1 = x.2 <;> by_cases hy : y.1 = y.2 <;>
      simp [entangled,vecMulVec_apply,v,hx,hy]
  rw [he]
  exact (Matrix.posSemidef_vecMulVec_self_star _).smul (by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]; exact_mod_cast
      (show (0:ℝ) ≤ (d:ℝ)⁻¹ by positivity))

def isotropic (d : ℕ) (η : ℝ) : Bipartite d :=
  (η : ℂ) • entangled d + (((1 - η) / (d : ℝ)^2 : ℝ) : ℂ) • (1 : Bipartite d)

lemma isotropic_psd (d : ℕ) (η : ℝ) (hη : 0 ≤ η) (hη' : η ≤ 1) :
    (isotropic d η).PosSemidef :=
  ((entangled_psd d).smul (show (0:ℂ) ≤ (η:ℂ) by exact_mod_cast hη)).add
    (PosSemidef.one.smul (show (0:ℂ) ≤ (((1 - η) / (d : ℝ)^2 : ℝ) : ℂ) by exact_mod_cast
      (div_nonneg (sub_nonneg.mpr hη') (sq_nonneg (d : ℝ)))))

lemma square_psd {R : Bipartite d} (hR : R.PosSemidef) : (square R).PosSemidef :=
  (hR.kronecker hR).submatrix (fun x : Pair (d^2) ↦
    (((decode d x.1).1,(decode d x.2).1), ((decode d x.1).2,(decode d x.2).2)))

/-- The unnormalized Bob state obtained by testing Alice with A. -/
def conditional (R : Bipartite d) (A : Mat d) : Mat d :=
  Matrix.of fun i j ↦ ∑ a, ∑ b, A b a * R (a,i) (b,j)

theorem conditional_isotropic [NeZero d] (η : ℝ) (A : Mat d) (hA : A.IsHermitian) :
    conditional (isotropic d η) A = conditionalState η A := by
  have hn : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have ht : (tr A : ℂ) = A.trace := by
    have ht' := congrArg Matrix.trace hA.eq
    rw [Matrix.trace_conjTranspose] at ht'
    have him := congrArg Complex.im ht'
    simp at him
    apply Complex.ext <;> simp [tr]
    linarith
  ext i j
  simp only [conditional,of_apply,isotropic,Matrix.add_apply,Matrix.smul_apply,entangled,
    smul_eq_mul,Matrix.one_apply,Prod.mk.injEq,mul_add,mul_ite,mul_zero,ite_and,
    Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    Finset.sum_ite_irrel,Finset.sum_const_zero,← Finset.sum_mul,conditionalState,transpose_apply,noise]
  push_cast
  rw [ht]
  by_cases h : i = j
  · subst j; simp [trace,diag_apply]; field_simp
  · simp [h, Ne.symm h]; field_simp

/-- The finite weighted witness dominates even a hidden ensemble that
can choose its best response separately for each state and each setting.
Here the quantum operator uses conjugated projections on Alice's side, so
transpose the hidden states in the score on Bob's side. -/
theorem finite_witness {q : ℕ} [NeZero q] {R : Bipartite q} {b : ℝ} (h : Violates R b) :
    ∃ (s : Finset (Bases q)) (p : Bases q → ℝ), (∀ U, 0 ≤ p U) ∧ (∑ U ∈ s, p U) = 1 ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (ρ : Ω → Mat q), (∀ i j, Measurable fun ω ↦ ρ ω i j) →
        (∀ ω, (ρ ω).PosSemidef ∧ tr (ρ ω) = 1) →
        b * (∫ ω, ∑ U ∈ s, p U * Finset.univ.sup' Finset.univ_nonempty
          (fun i ↦ quad (ρ ω) (Necessity.col U i)) ∂μ) < ∑ U ∈ s, p U * quantum R U := by
  obtain ⟨s,p,hp,h1,hi⟩ := h
  refine ⟨s,p,hp,h1,?_⟩
  intro Ω _ μ _ ρ hm hρ
  let g (ω : Ω) := ∑ U ∈ s, p U * Necessity.score (ρ ω)ᵀ U
  let Q := ∑ U ∈ s, p U * quantum R U
  have ht (ω) : (ρ ω)ᵀ.PosSemidef ∧ tr (ρ ω)ᵀ = 1 :=
    ⟨(hρ ω).1.transpose,by simpa [tr,trace_transpose] using (hρ ω).2⟩
  have hg : Integrable g μ := integrable_finsetSum s fun U _ ↦
    (Necessity.integrable_score (ρ := fun ω ↦ (ρ ω)ᵀ) (U := fun _ ↦ U)
      (fun i j ↦ hm j i) ht (fun _ _ ↦ measurable_const)).const_mul _
  have hg' (ω) : 0 < Q - b * g ω := sub_pos.mpr (hi _ (ht ω).1 (ht ω).2)
  have hs : Function.support (fun ω ↦ Q - b * g ω) = Set.univ :=
    Set.eq_univ_of_forall (fun ω ↦ (hg' ω).ne')
  have hv : 0 < ∫ ω, Q - b * g ω ∂μ :=
    (integral_pos_iff_support_of_nonneg (f := fun ω ↦ Q - b * g ω)
      (fun ω ↦ (hg' ω).le) ((integrable_const _).sub (hg.const_mul _))).mpr (by simp [hs])
  rw [integral_sub (integrable_const _) (hg.const_mul _),integral_const_mul] at hv
  simpa [g,Q,Necessity.score,Borel.transpose_quad] using sub_pos.mp hv

theorem activation (h : SteeringThreshold) (b : ℝ) (hb : 0 ≤ b) :
    ∀ᶠ n : ℕ in atTop, ∃ _ : NeZero n,
      HasLHS n (threshold n) ∧ (square (critical n)).PosSemidef ∧
      (square (critical n)).trace = 1 ∧ Violates (square (critical n)) b := by
  obtain ⟨d₀,h⟩ := h
  filter_upwards [eventually_ge_atTop (max d₀ 2), unbounded_finite_violation b hb] with n hn hv
  have hz : NeZero n := ⟨by omega⟩
  obtain ⟨σ,_,hη⟩ := h n (by omega)
  obtain ⟨h0,h1⟩ := threshold_range (show 2 ≤ n by omega)
  exact ⟨hz, (hη _ h0 h1).1.mpr le_rfl, square_psd (isotropic_psd _ _ h0 h1),
    by rw [square_trace,critical_trace,one_pow],hv⟩

end C1.TwoCopies
