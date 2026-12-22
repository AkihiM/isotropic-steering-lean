import C1.ErrorIntegralEndpoint

/-!
# Projection of the ambient interpolation columns

The two normal equations identify the residual direction pointwise. Their
orthogonality lets us pin the boundary values without changing the residual.
-/
noncomputable section
open Real MeasureTheory Set Matrix Finset
namespace C1.Frame
open ErrorIntegral
variable {d n : ℕ} (F : Frame d n)

theorem regDirection_mix (i j l : Fin n) (t : ℝ) :
    F.regDirection i j t l =
      F.mix t l - (F.regA i j t l • F.mix t i + F.regA j i t l • F.mix t j) := by
  funext k
  refine Fin.addCases ?_ ?_ k
  · intro r
    simp only [regDirection, regVector, mix, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul, Fin.append_left]
    ring
  · intro r
    simp only [regDirection, mix, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul, Fin.append_right]
    unfold C1.noiseVec
    simp only [Pi.sub_apply, Pi.single_apply]
    split_ifs <;> ring

lemma regDirection_left {i j l : Fin n} (h : F.correlation i j < 1)
    (hl : l ∉ ({i,j} : Finset (Fin n))) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    star (F.mix t i) ⬝ᵥ F.regDirection i j t l = 0 := by
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
  have hi : i ≠ l := by intro he; exact hl (by simp [he])
  have hj := F.pair_distinct h
  rw [F.regDirection_mix, dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul,
    mix_inner _ ht', mix_inner _ ht', mix_inner _ ht', ite_eq_right hi, ite_eq_left rfl,
    ite_eq_right hj, dot_mass, F.norm_one, Complex.ofReal_one, smul_eq_mul, smul_eq_mul]
  have he := F.regNormal h ht l
  rw [regVector, dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul, dot_mass,
    F.norm_one, Complex.ofReal_one, smul_eq_mul, smul_eq_mul] at he
  linear_combination he

lemma regDirection_right {i j l : Fin n} (h : F.correlation i j < 1)
    (hl : l ∉ ({i,j} : Finset (Fin n))) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    star (F.mix t j) ⬝ᵥ F.regDirection i j t l = 0 := by
  have h' : F.correlation j i < 1 := by
    rw [correlation, reverse_inner, Complex.norm_conj]
    exact h
  have he := F.regDirection_left h' (show l ∉ ({j,i} : Finset (Fin n)) by
    rw [Finset.pair_comm]; exact hl) ht
  rw [regDirection_mix, add_comm (F.regA j i t l • F.mix t j)] at he
  rw [regDirection_mix]
  exact he

theorem regDirection_positive {i j : Fin n} (h : F.correlation i j < 1)
    (l : Fin n) (hl : l ∉ ({i,j} : Finset (Fin n))) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    0 < mass (F.regDirection i j t l) := by
  rw [F.regDirection_length h hl ⟨ht.1,ht.2.le⟩, regVariance]
  exact add_pos_of_nonneg_of_pos (mul_nonneg ht.1.le (mass_nonneg _))
    (mul_pos (sub_pos.mpr ht.2) (by unfold regNoise; positivity))

def mixCorr (i j : Fin n) (t : ℝ) : ℂ := star (F.mix t i) ⬝ᵥ F.mix t j

def mixGap (i j : Fin n) (t : ℝ) : ℝ := 1 - ‖F.mixCorr i j t‖^2

lemma mixCorr_eval {i j : Fin n} (h : F.correlation i j < 1) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) :
    F.mixCorr i j t = (t:ℂ) * (star (F.v i) ⬝ᵥ F.v j) := by
  rw [mixCorr, F.mix_inner ht, ite_eq_right (F.pair_distinct h), add_zero]

lemma mixCorr_norm {i j : Fin n} (h : F.correlation i j < 1) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) : ‖F.mixCorr i j t‖ = t*F.corr i j := by
  rw [F.mixCorr_eval h ht, norm_mul, F.corr_eq, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ht.1]

lemma mixGap_lower {i j : Fin n} (h : F.correlation i j < 1) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) : 1 - F.corr i j ^ 2 ≤ F.mixGap i j t := by
  rw [mixGap, F.mixCorr_norm h ht]
  have h0 : 0 ≤ F.corr i j := sqrt_nonneg _
  exact sub_le_sub_left (pow_le_pow_left₀ (mul_nonneg ht.1 h0)
    (mul_le_of_le_one_left h0 ht.2) 2) _

lemma mixGap_pos {i j : Fin n} (h : F.correlation i j < 1) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) : 0 < F.mixGap i j t := by
  refine lt_of_lt_of_le ?_ (F.mixGap_lower h ht)
  rw [F.corr_eq]
  unfold correlation at h
  nlinarith [norm_nonneg (star (F.v i) ⬝ᵥ F.v j)]

end C1.Frame
