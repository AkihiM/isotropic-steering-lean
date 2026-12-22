import C1.Frame
import C1.GaussianQuadratic

/-! §2. Centering and scaling in the finite support function inequality. -/
noncomputable section
open Matrix MeasureTheory
open scoped ComplexOrder ComplexConjugate
namespace C1
variable {d n : ℕ}

def peak [NeZero n] (A : Fin n → Mat d) (g : Vec d) :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => quad (A i) g)

def support [NeZero n] (A : Fin n → Mat d) := ∫ g, peak A g ∂gaussian d

/-- The normalized Gaussian inequality at a fixed dimension. -/
def Basic (d : ℕ) := ∀ (n : ℕ) [NeZero n] (F : Frame d n) (B : Fin n → Mat d),
  F.Centered B → H d ≤ F.value B

/-- Desired support inequality for every finite frame (§2). -/
def RankOneDual (d : ℕ) (η : ℝ) := ∀ (n : ℕ) [NeZero n] (F : Frame d n)
    (A : Fin n → Mat d), (∀ i, (A i).IsHermitian) →
    (∑ i, F.p i * ((1 - η) * tr (A i) + d * η * quad (A i) (F.v i))) ≤ support A

lemma stability_basic (h : GaussianStability) : ∃ d₀, ∀ d ≥ d₀, Basic d := by
  obtain ⟨c,hc,d₀,hs⟩ := h
  refine ⟨max 2 d₀, fun d hd n hn F B hB => ?_⟩
  have : NeZero d := ⟨by omega⟩
  exact (le_add_of_nonneg_right (mul_nonneg hc.le (add_nonneg F.D_nonneg
    (F.R_nonneg B)))).trans (hs d (by omega) n F B hB).1

lemma integrable_max {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (hs : s.Nonempty) (f : ι → Ω → ℝ)
    (hf : ∀ i, Integrable (f i) μ) :
    Integrable (fun x => s.sup' hs (fun i => f i x)) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert i s _ ih =>
    by_cases h : s.Nonempty
    · simp only [Finset.sup'_insert h]
      exact (hf i).sup (ih h)
    · have he := Finset.not_nonempty_iff_eq_empty.mp h
      subst s
      simpa using hf i

lemma integrable_peak [NeZero n] (A : Fin n → Mat d) :
    Integrable (peak A) (gaussian d) :=
  integrable_max _ _ (fun i => quad (A i)) fun i => integrable_quad (A i)

lemma peak_arg [NeZero n] (A : Fin n → Mat d) (g : Vec d) :
    ∃ i, peak A g = quad (A i) g := by
  obtain ⟨i,_,h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i => quad (A i) g)
  exact ⟨i,h⟩

lemma quad_le_peak [NeZero n] (A : Fin n → Mat d) (g : Vec d) (i : Fin n) :
    quad (A i) g ≤ peak A g :=
  Finset.le_sup' (fun j => quad (A j) g) (Finset.mem_univ i)

lemma hermitian_scale {A : Mat d} (h : A.IsHermitian) (c : ℝ) :
    ((c : ℂ) • A).IsHermitian := h.smul (by simp [IsSelfAdjoint])

lemma hermitian_sum {ι : Type} [Fintype ι] {A : ι → Mat d}
    (h : ∀ i, (A i).IsHermitian) : (∑ i, A i).IsHermitian := by
  unfold IsHermitian
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ => h i

namespace Frame
variable (F : Frame d n) (A : Fin n → Mat d)
def mean : Mat d := ∑ i, (F.p i : ℂ) • A i
def advantage : ℝ := ∑ i, F.p i * quad (A i - F.mean A) (F.v i)
def normalize (k : ℝ) (i : Fin n) : Mat d :=
  (k : ℂ) • (A i - F.mean A) - proj (F.v i) + ((1 / d : ℝ) : ℂ) • 1

lemma tr_mean : tr (F.mean A) = ∑ i, F.p i * tr (A i) := by
  rw [mean, tr_sum]
  simp only [tr_smul]

lemma mean_apply (g : Vec d) : quad (F.mean A) g = ∑ i, F.p i * quad (A i) g := by
  rw [mean, quad_sum]
  simp only [quad_smul]

lemma normalized_center [NeZero d] (hA : ∀ i, (A i).IsHermitian)
    (k : ℝ) (hk : k * F.advantage A = 1 - 1 / d) : F.Centered (F.normalize A k) := by
  refine ⟨fun i => ?_, ?_, ?_⟩
  · have hmean : (F.mean A).IsHermitian :=
      hermitian_sum fun i => hermitian_scale (hA i) _
    exact ((hermitian_scale ((hA i).sub hmean) k).sub (proj_hermitian _)).add
      (hermitian_scale isHermitian_one _)
  · have hc (T : Mat d) : (∑ i, (F.p i : ℂ) • T) = T := by
      rw [← Finset.sum_smul, ← Complex.ofReal_sum, F.sum_p, Complex.ofReal_one, one_smul]
    have h0 : (∑ i, (F.p i : ℂ) • (A i - F.mean A)) = 0 := by
      simp only [smul_sub, Finset.sum_sub_distrib, hc]
      exact sub_self _
    simp only [normalize, smul_add, smul_sub (F.p _ : ℂ) (_ • _) _, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, hc, F.sum_p_proj]
    simp_rw [smul_comm (F.p _ : ℂ) (k : ℂ), ← Finset.smul_sum, h0]
    simp
  · have hself (i) : quad (proj (F.v i)) (F.v i) = 1 := by
      rw [quad_proj]; exact F.ov_diag i
    simp only [normalize, quad_add, quad_sub, quad_smul, quad_one, F.norm_one, hself, mul_one,
      mul_add, mul_sub (F.p _) (_ * _) (1 : ℝ), Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp_rw [mul_left_comm (F.p _) k, ← Finset.mul_sum, ← Finset.sum_mul, F.sum_p]
    simp_rw [← quad_sub]
    change k * F.advantage A - 1 + 1 * (1 / d) = 0
    rw [hk]; ring

lemma normalized_peak [NeZero n] {k : ℝ} (hk : 0 ≤ k) (g : Vec d) :
    F.score (F.normalize A k) g = k * (peak A g - quad (F.mean A) g) + (1 / d) * mass g := by
  have hs (i : Fin n) : F.X g i + quad (F.normalize A k i) g =
      k * (quad (A i) g - quad (F.mean A) g) + (1 / d) * mass g := by
    simp only [normalize, X, quad_add, quad_sub, quad_smul, quad_one, quad_proj]
    ring
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun i _ => by
      rw [hs]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (sub_le_sub (quad_le_peak A g i) le_rfl) hk) le_rfl
  · obtain ⟨i,hi⟩ := peak_arg A g
    rw [hi, ← hs]
    exact Finset.le_sup' (fun j => F.X g j + quad (F.normalize A k j) g) (Finset.mem_univ i)

lemma normalized_value [NeZero d] [NeZero n] {k : ℝ} (hk : 0 ≤ k) :
    F.value (F.normalize A k) = k * (support A - tr (F.mean A)) + 1 := by
  simp_rw [value, F.normalized_peak A hk]
  have h : Integrable (fun g => peak A g - quad (F.mean A) g) (gaussian d) := (integrable_peak A).sub (integrable_quad (F.mean A))
  rw [integral_add (h.const_mul k) ((integrable_mass d).const_mul _),
      integral_const_mul, integral_const_mul, integral_sub (integrable_peak A)
        (integrable_quad (F.mean A)), integral_quad, integral_mass, one_div,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne d) : (d : ℝ) ≠ 0)]
  rfl

lemma mean_bound [NeZero d] [NeZero n] : tr (F.mean A) ≤ support A := by
  rw [← integral_quad, support]
  apply integral_mono (integrable_quad _) (integrable_peak _)
  intro g
  rw [F.mean_apply]
  calc
    _ ≤ ∑ i, F.p i * peak A g :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (quad_le_peak A g i) (F.p_pos i).le
    _ = _ := by rw [← Finset.sum_mul, F.sum_p, one_mul]

lemma dual_rhs [NeZero d] (η : ℝ) :
    (∑ i, F.p i * ((1 - η) * tr (A i) + d * η * quad (A i) (F.v i))) =
      tr (F.mean A) + d * η * F.advantage A := by
  have hadv : F.advantage A = (∑ i, F.p i * quad (A i) (F.v i)) - tr (F.mean A) / d := by
    simp_rw [advantage, quad_sub, mul_sub, Finset.sum_sub_distrib, F.sum_p_quad]
  rw [hadv]
  calc
    _ = (1 - η) * (∑ i, F.p i * tr (A i)) +
        d * η * ∑ i, F.p i * quad (A i) (F.v i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by rw [← F.tr_mean]; have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d); field_simp; ring
end Frame

theorem basic_to_dual (hd : 2 ≤ d) (h : Basic d) {η : ℝ}
    (hη : 0 ≤ η) (hm : η ≤ threshold d) : RankOneDual d η := by
  have : NeZero d := ⟨by omega⟩
  have hd1 : (1 : ℝ) < d := by exact_mod_cast show 1 < d by omega
  have hd0 : (0 : ℝ) < d := by positivity
  intro n hn F A hA
  rw [F.dual_rhs]
  by_cases ha : F.advantage A ≤ 0
  · exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hd0.le hη) ha)).trans (F.mean_bound A)
  have ha' := lt_of_not_ge ha
  let k := (1 - 1 / (d : ℝ)) / F.advantage A
  have hk : 0 < k := div_pos (sub_pos.mpr ((div_lt_iff₀ hd0).mpr (by simpa using hd1))) ha'
  have he : k * F.advantage A = 1 - 1 / d := div_mul_cancel₀ _ ha'.ne'
  have hv := h n F (F.normalize A k) (F.normalized_center A hA k he)
  rw [F.normalized_value A hk.le] at hv
  have ht := (le_div_iff₀ (sub_pos.mpr hd1)).mp hm
  have hid : k * (d * η * F.advantage A) = η * (d - 1) := by
    calc
      _ = (d * η) * (k * F.advantage A) := by ring
      _ = _ := by rw [he]; field_simp
  apply (mul_le_mul_iff_right₀ hk).mp
  linarith only [ht,hid,hv]
end C1
