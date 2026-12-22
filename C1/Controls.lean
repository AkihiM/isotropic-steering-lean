import C1.Split
import C1.Sample
import C1.TwoCopiesRatio

/-! Tests of the two centering equations and of the overlap defect. -/
noncomputable section
open Matrix MeasureTheory
namespace C1.Frame
variable {d n : ℕ} [NeZero n] (F : Frame d n)

/-- With only matrix centering, all scores can collapse to the same value. -/
theorem drop_scalar_center (hd : 1 < H d) [NeZero d] :
    ∃ B : Fin n → Mat d, (∀ i, (B i).IsHermitian) ∧
      (∑ i, (F.p i : ℂ) • B i) = 0 ∧ ¬ F.Centered B ∧ F.value B < H d := by
  have hd' : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  let T := ((1 / d : ℝ) : ℂ) • (1 : Mat d)
  let B (i : Fin n) := T - proj (F.v i)
  have hv : F.value B = 1 := by
    have he (g : Vec d) : F.score B g = (1 / d : ℝ) * mass g := by
      have hi (i : Fin n) : F.X g i + quad (B i) g = (1 / d : ℝ) * mass g := by
        simp only [B,T,quad_sub,quad_smul,quad_proj,quad_one,X]; ring
      exact le_antisymm (Finset.sup'_le _ _ fun i _ => (hi i).le)
        ((hi 0).symm.le.trans (Finset.le_sup' (fun i => F.X g i + quad (B i) g) (Finset.mem_univ 0)))
    unfold value
    simp_rw [he]
    rw [integral_const_mul, integral_mass, div_mul_cancel₀ _ (by positivity)]
  refine ⟨B,fun i => (hermitian_scale isHermitian_one _).sub (proj_hermitian _),?_,?_,hv.le.trans_lt hd⟩
  · simp only [B,smul_sub,Finset.sum_sub_distrib,F.sum_p_proj]
    rw [← Finset.sum_smul,← Complex.ofReal_sum,F.sum_p,Complex.ofReal_one,one_smul]
    exact sub_self _
  · intro hc
    have he := hc.2.2
    have hp (i : Fin n) : quad (B i) (F.v i) = 1 / (d : ℝ) - 1 := by
      unfold B T
      rw [quad_sub,quad_smul,quad_one,F.norm_one,mul_one,quad_proj]
      exact congrArg (fun t => 1/(d:ℝ) - t) (F.ov_diag i)
    simp_rw [hp] at he
    rw [← Finset.sum_mul,F.sum_p,one_mul] at he
    have ht := hd.trans_le (TwoCopies.H_le d)
    exact ((div_lt_one (by positivity : 0 < (d:ℝ))).mpr ht).ne (sub_eq_zero.mp he)

/-- Keeping the scalar equation alone fails even on split orthonormal bases. -/
theorem drop_matrix_center (hs : F.Split) (hd : H d < d) [NeZero d] :
    ∃ B : Fin n → Mat d, (∀ i, (B i).IsHermitian) ∧
      (∑ i, F.p i * quad (B i) (F.v i)) = 0 ∧ ¬ F.Centered B ∧ F.value B < H d := by
  let B (i : Fin n) := proj (F.v i) - 1
  have ht : (1 : ℝ) < d := by
    by_contra! h
    have he : d ≤ 1 := by exact_mod_cast h
    have : d = 1 := by have := NeZero.ne d; omega
    subst d
    norm_num [H,Fin.sum_univ_succ] at hd
  refine ⟨B,fun i => (proj_hermitian _).sub isHermitian_one,?_,?_,?_⟩
  · apply Finset.sum_eq_zero
    intro i _
    simp only [B,quad_sub,quad_proj,quad_one,F.norm_one]
    rw [show ‖star (F.v i) ⬝ᵥ F.v i‖ ^ 2 = 1 from F.ov_diag i,sub_self,mul_zero]
  · intro h
    have e := h.2.1
    simp only [B,smul_sub,Finset.sum_sub_distrib,F.sum_p_proj] at e
    rw [← Finset.sum_smul,← Complex.ofReal_sum,F.sum_p,Complex.ofReal_one,one_smul] at e
    have he := congrArg tr (sub_eq_zero.mp e)
    rw [tr_smul,tr_one,div_mul_cancel₀ _ (by positivity)] at he
    exact ht.ne he
  · let A : Fin n → Mat d := fun _ => 0
    have he (g : Vec d) : F.score B g = 2 * F.score A g - mass g := by
      have hi (i : Fin n) : F.X g i + quad (B i) g =
          2 * (F.X g i + quad (A i) g) - mass g := by
        simp only [B,A,quad_zero,quad_sub,quad_proj,quad_one,X]; ring
      apply le_antisymm
      · apply Finset.sup'_le
        intro i _
        rw [hi]
        exact sub_le_sub (mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun i => F.X g i + quad (A i) g) (Finset.mem_univ i))
          (by norm_num : (0:ℝ) ≤ 2)) le_rfl
      · obtain ⟨i,hi',h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun i => F.X g i + quad (A i) g)
        unfold score
        rw [h,← hi]
        exact Finset.le_sup' (fun i => F.X g i + quad (B i) g) hi'
    unfold value
    simp_rw [he]
    rw [integral_sub ((F.integrable_score A).const_mul _) (integrable_mass d),
      integral_const_mul, integral_mass, show (∫ g, F.score A g ∂gaussian d) = H d from
        F.split_value hs (fun _ => rfl)]
    linarith

end C1.Frame
