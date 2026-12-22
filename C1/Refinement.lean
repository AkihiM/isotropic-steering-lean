import C1.Decomposition
import C1.Dual

/-! Passing from positive rank-one effects to arbitrary finite POVMs. -/
noncomputable section
open Matrix MeasureTheory
open scoped ComplexOrder
namespace C1
variable {d n : ℕ}

private theorem sum_positive {ι M : Type} [Fintype ι] [AddCommMonoid M]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (f : ι → M) (hf : ∀ i, w i = 0 → f i = 0)
    {k : ℕ} (e : Fin k ≃ {i // 0 < w i}) :
    ∑ a, f (e a).val = ∑ i, f i := by
  rw [e.sum_comp (fun a => f a.val)]
  have hz : (∑ a : {i // ¬0 < w i}, f a.val) = 0 :=
    Finset.sum_eq_zero fun i _ => hf i (le_antisymm (not_lt.mp i.property) (hw _))
  simpa only [hz, add_zero] using Fintype.sum_subtype_add_sum_subtype (fun i => 0 < w i) f

lemma tr_noise_mul (η : ℝ) (E A : Mat d) :
    tr (noise η E * A) = η * tr (A * E) + ((1 - η) * tr E / d) * tr A := by
  rw [noise, add_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul, tr, trace_add, Complex.add_re]
  change tr ((η : ℂ) • (E * A)) + tr _ = _
  rw [tr_smul, tr_smul]
  simp only [tr, trace_mul_comm E A]

lemma spectral_payoff [NeZero d] (η : ℝ) (E A : Mat d) (v : Fin d → Vec d)
    (w : Fin d → ℝ) (hv : ∀ i, mass (v i) = 1) (hE : E = ∑ i, (w i : ℂ) • proj (v i)) :
    tr (noise η E * A) =
      ∑ i, (w i / d) * ((1 - η) * tr A + d * η * quad A (v i)) := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [tr_noise_mul, hE, Finset.mul_sum, tr_sum, tr_sum]
  simp only [Matrix.mul_smul, tr_smul, tr_mul_proj, tr_proj, hv, mul_one]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  field_simp
  ring

/-- Zero eigenvalues are deleted before applying the frame inequality. -/
theorem finite_dual [NeZero d] [NeZero n] {η : ℝ} (h : RankOneDual d η)
    (E : Fin n → Mat d) (hE : ∀ i, (E i).PosSemidef) (ht : ∑ i, E i = 1)
    (A : Fin n → Mat d) (hA : ∀ i, (A i).IsHermitian) :
    ∑ i, tr (noise η (E i) * A i) ≤ support A := by
  classical
  choose v w hv hw he using fun i => psd_decomp (hE i)
  let I := Fin n × Fin d
  let wt (x : I) := w x.1 x.2
  let col (x : I) := v x.1 x.2
  have hw' (x : I) : 0 ≤ wt x := hw _ _
  let k := Fintype.card {i // 0 < wt i}
  let e : Fin k ≃ {i // 0 < wt i} := (Fintype.equivFin _).symm
  let u (a : Fin k) : I := (e a).val
  have hsum : (∑ a, (wt (u a) : ℂ) • proj (col (u a))) = (1 : Mat d) := by
    rw [sum_positive wt hw' (fun x => (wt x : ℂ) • proj (col x)) (by intro i hi; simp [hi]) e, Fintype.sum_prod_type]
    simp only [wt, col, ← he, ht]
  let F : Frame d k := ⟨col ∘ u, wt ∘ u, fun i => (e i).property, fun i => hv _ _, hsum⟩
  have hk : NeZero k := by
    refine ⟨fun hk => ?_⟩
    have hzero : IsEmpty (Fin k) := by rw [hk]; infer_instance
    have hz := F.sum_w
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hz
    exact (Nat.cast_ne_zero.mpr (NeZero.ne d) : (d : ℝ) ≠ 0) hz.symm
  let T (a : Fin k) := A (u a).1
  let payoff (x : I) := wt x / d * ((1 - η) * tr (A x.1) + d * η * quad (A x.1) (col x))
  have htotal : ∑ i, tr (noise η (E i) * A i) = ∑ a, payoff (u a) := by
    rw [sum_positive wt hw' payoff (by intro i hi; simp [payoff, hi]) e, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => spectral_payoff η (E i) (A i) (v i) (w i) (hv i) (he i)
  rw [htotal]
  refine (h k F T fun a => hA (u a).1).trans ?_
  apply integral_mono (integrable_peak T) (integrable_peak A)
  intro g
  obtain ⟨i,hi⟩ := peak_arg T g
  rw [hi]
  exact quad_le_peak A g (u i).1
end C1
