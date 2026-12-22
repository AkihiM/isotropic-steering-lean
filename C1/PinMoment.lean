import C1.Window
import C1.PairDecouple

/-! A first absolute moment estimate for a quadratic form given a complex
projection. Combine the trace with the diagonal before taking absolute values. -/
noncomputable section
open MeasureTheory Matrix Real
namespace C1
variable {d n : ℕ}

lemma compl_star (u : Vec d) : (1 - proj u)ᴴ = 1 - proj u := by
  rw [conjTranspose_sub, conjTranspose_one, (proj_hermitian u).eq]

lemma quad_complex_smul (A : Mat d) (u : Vec d) (z : ℂ) :
    quad A (z • u) = ‖z‖^2 * quad A u := by
  rw [quad,star_smul,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    smul_eq_mul,← mul_assoc,Complex.star_def,Complex.conj_mul',Complex.mul_re]
  rw [← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im, zero_mul,sub_zero]; rfl

lemma pin_expand (A : Mat d) (hA : A.IsHermitian) (u : Vec d) (z : ℂ) (g : Vec d) :
    quad A (pin u z g) = ‖z‖^2 * quad A u +
      quad ((1 - proj u) * A * (1 - proj u)) g +
      2 * Tie.lin (z • ((1 - proj u) *ᵥ A *ᵥ u)) g := by
  rw [pin_formula,Tie.qplus A hA,quad_complex_smul]
  congr 1
  · congr 1
    rw [quad,star_mulVec,← dotProduct_mulVec,compl_star,mulVec_mulVec,mulVec_mulVec]
    rfl
  · rw [Matrix.mulVec_smul,← Matrix.mulVec_smul (1 - proj u),Tie.lin,Tie.lin,star_mulVec (1 - proj u),
      ← dotProduct_mulVec,compl_star]

lemma pin_quad_int (A : Mat d) (hA : A.IsHermitian) (u : Vec d) (z : ℂ) :
    Integrable (fun g => quad A (pin u z g)) (gaussian d) := by
  simp_rw [pin_expand A hA]
  exact ((integrable_const _).add (integrable_quad _)).add ((Tie.lin_int _).const_mul _)

lemma pin_tr (A : Mat d) (u : Vec d) (hu : mass u = 1) :
    tr ((1 - proj u) * A * (1 - proj u)) = tr A - quad A u := by
  rw [Matrix.mul_assoc,tr_comm, Matrix.mul_assoc, comp_idem _ (proj_idem u hu),
    Matrix.mul_sub,Matrix.mul_one,tr_sub',tr_mul_proj]

lemma pin_abs [NeZero d] (A : Mat d) (hA : A.IsHermitian) (u : Vec d) (hu : mass u = 1)
    (z : ℂ) :
    (∫ g, |quad A (pin u z g)| ∂gaussian d) ≤
    |tr A + (‖z‖^2 - 1) * quad A u| + 2*hs A + 2*‖z‖*hs ((1-proj u)*A*proj u) := by
  let Q := 1 - proj u
  let M := Q * A * Q
  let v := Q *ᵥ A *ᵥ u
  let b := tr A + (‖z‖^2 - 1)*quad A u
  have ht : tr M = tr A - quad A u := pin_tr A u hu
  have hQ : Qᴴ = Q := compl_star _
  have hI : Q * Q = Q := comp_idem _ (proj_idem u hu)
  have hm : M.IsHermitian := by
    change (Q*A*Q)ᴴ = _
    rw [conjTranspose_mul,conjTranspose_mul,hQ,hA.eq,← Matrix.mul_assoc]
  have hM : hs M ≤ hs A :=
    (hs_project_right _ hQ hI _).trans (hs_project_left _ hQ hI _)
  have hc : Integrable (fun g => |quad M g - tr M|) (gaussian d) := ((integrable_quad M).sub (integrable_const (tr M))).abs
  have hl := (Tie.lin_int (z • v)).abs.const_mul (2:ℝ)
  have hlin : √(mass (z • v)) = ‖z‖ * hs (Q*A*proj u) := by
    rw [hs_mul_proj _ hu,← mulVec_mulVec]
    simp only [v,mass,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow, ← Finset.mul_sum,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  calc
    _ ≤ ∫ g, |b| + |quad M g - tr M| + 2 * |Tie.lin (z • v) g| ∂gaussian d := by
      apply integral_mono (pin_quad_int A hA u z).abs (((integrable_const _).add hc).add hl)
      intro g
      have he : quad A (pin u z g) = b + (quad M g - tr M) + 2*Tie.lin (z • v) g := by
        rw [pin_expand A hA, ht]; unfold b M v Q; ring
      change |quad A (pin u z g)| ≤ _
      rw [he]
      refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) ?_)
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    _ ≤ _ := by
      have ha : Integrable (fun g => |b| + |quad M g - tr M|) (gaussian d) := (integrable_const _).add hc
      rw [integral_add ha hl,integral_add (integrable_const |b|) hc,
        integral_const,probReal_univ,one_smul,integral_const_mul,Tie.lin_abs,hlin]
      have hh := (Tie.centered_abs_le M hm).trans (mul_le_mul_of_nonneg_left hM (by norm_num))
      have ht' := mul_le_of_le_one_right (mul_nonneg (norm_nonneg z) (hs_nn (Q*A*proj u)))
        Tie.firstMoment_le
      exact add_le_add (add_le_add le_rfl hh)
        ((mul_le_mul_of_nonneg_left ht' (by norm_num : (0:ℝ) ≤ 2)).trans_eq (mul_assoc _ _ _).symm)

end C1
