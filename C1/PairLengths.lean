import C1.PairRMS

/-! Euclidean length of ordinary coordinate functions and dimension-free
bounds for translated Gaussian quadratic scores. -/
noncomputable section
open MeasureTheory Matrix Real
namespace C1.Tie
variable {d : ℕ}

def len (v : Vec d) := Real.sqrt (mass v)
lemma len_nn (v : Vec d) : 0 ≤ len v := Real.sqrt_nonneg _
lemma len_sq (v : Vec d) : len v ^ 2 = mass v := Real.sq_sqrt (mass_nonneg _)
lemma len_unit {v : Vec d} (h : mass v = 1) : len v = 1 := by rw [len,h,Real.sqrt_one]
lemma len_norm (v : Vec d) :
    len v = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin d))‖ := by
  apply (sq_eq_sq₀ (len_nn _) (norm_nonneg _)).mp
  rw [len_sq,EuclideanSpace.norm_sq_eq]
  rfl

lemma len_add (v w : Vec d) : len (v+w) ≤ len v + len w := by
  simp only [len_norm]
  exact norm_add_le (WithLp.toLp 2 v : EuclideanSpace ℂ (Fin d)) (WithLp.toLp 2 w)

lemma len_sub (v w : Vec d) : len (v-w) ≤ len v + len w := by
  simp only [len_norm]
  exact norm_sub_le (WithLp.toLp 2 v : EuclideanSpace ℂ (Fin d)) (WithLp.toLp 2 w)

lemma len_smul (v : Vec d) (z : ℂ) : len (z • v) = ‖z‖ * len v := by
  rw [len,mass_smul,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  rfl

lemma dot_le (v w : Vec d) : ‖star v ⬝ᵥ w‖ ≤ len v * len w := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 v : EuclideanSpace ℂ (Fin d)) (WithLp.toLp 2 w)
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm] at h
  simpa only [len_norm] using h

lemma lin_le (v w : Vec d) : |lin v w| ≤ len v * len w :=
  (Complex.abs_re_le_norm _).trans (dot_le _ _)

lemma projected_le (Q : Mat d) (hq : Qᴴ = Q) (hi : Q*Q = Q) (v : Vec d) :
    len (Q *ᵥ v) ≤ len v := by
  have hh := mass_nonneg ((1-Q) *ᵥ v)
  rw [mass_mul,conjTranspose_sub,conjTranspose_one,hq,comp_idem _ hi,quad_sub,quad_one] at hh
  rw [len,len,mass_mul,hq,hi]
  exact Real.sqrt_le_sqrt (sub_nonneg.mp hh)

lemma len_apply (A : Mat d) (v : Vec d) : len (A *ᵥ v) ≤ hs A * len v := by
  have he : len (A *ᵥ v)^2 = quad (Aᴴ*A) v := by rw [len_sq,mass_mul]
  have hh : hs (proj v) = mass v := by
    have h : (∑ i, ∑ j, ‖proj v i j‖^2) = (mass v)^2 := by
      simp only [proj,vecMulVec_apply,Pi.star_apply,norm_mul,norm_star,mul_pow,
        ← Finset.mul_sum,← Finset.sum_mul,mass,sq (∑ i, ‖v i‖ ^ 2)]
    rw [hs,h,Real.sqrt_sq (mass_nonneg _)]
  apply le_of_sq_le_sq _ (mul_nonneg (hs_nn _) (len_nn _))
  rw [he, ← tr_mul_proj,mul_pow,len_sq,← hh,sq,← hs_star A]
  refine (le_abs_self _).trans ((tr_mul_hs _ _).trans (mul_le_mul_of_nonneg_right ?_ (hs_nn _)))
  simpa only [hs_star] using hs_mul Aᴴ A

lemma quad_difference (A : Mat d) (hA : A.IsHermitian) (u v : Vec d) :
    |quad A u - quad A v| ≤ hs A * (len u + len v) * len (u-v) := by
  have he : quad A u - quad A v = lin (A *ᵥ (u+v)) (u-v) := by
    have hh : star (A *ᵥ u) ⬝ᵥ v = star u ⬝ᵥ A *ᵥ v := by
      rw [star_mulVec, ← dotProduct_mulVec, hA.eq]
    have hh' : star (A *ᵥ v) ⬝ᵥ u = star v ⬝ᵥ A *ᵥ u := by
      rw [star_mulVec, ← dotProduct_mulVec, hA.eq]
    simp only [lin,mulVec_add,star_add,add_dotProduct,dotProduct_sub,hh',quad,
      reverse_inner (A *ᵥ u) u, reverse_inner (A *ᵥ v) v, reverse_inner v (A *ᵥ u),
      hh, Complex.add_re, Complex.sub_re, Complex.conj_re]
    ring
  rw [he]
  exact (lin_le _ _).trans (mul_le_mul_of_nonneg_right ((len_apply A _).trans
    (mul_le_mul_of_nonneg_left (len_add u v) (hs_nn _))) (len_nn _))

theorem shift_rms (A Q : Mat d) (hA : A.IsHermitian) (hQ : Qᴴ = Q) (u : Vec d) :
    RMS (fun g => quad A (Q *ᵥ g + u))
      (4 * (|tr (Q*A*Q) + quad A u| + 2 * hs (Q*A*Q) + len (Q *ᵥ A *ᵥ u))) := by
  have hh : (Q*A*Q).IsHermitian := by
    simp only [IsHermitian, conjTranspose_mul, hQ, hA.eq, Matrix.mul_assoc]
  have he : (fun g => quad A (Q *ᵥ g + u)) =
      fun g => (tr (Q*A*Q) + quad A u + (quad (Q*A*Q) g - tr (Q*A*Q))) +
      2 * lin (Q *ᵥ A *ᵥ u) g := by
    funext g
    rw [shift_quad A Q hA hQ]
    ring
  rw [he]
  refine (((RMS.const _).add (RMS.centered _ hh)).add (RMS.linear _)).mono ?_
  rw [len]
  exact le_of_eq (by ring)

theorem difference_rms (A Q : Mat d) (hA : A.IsHermitian) (hQ : Qᴴ = Q) (hi : Q*Q = Q)
    (u v : Vec d) :
    RMS (fun g => quad A (Q *ᵥ g + u) - quad A (Q *ᵥ g + v))
      (2 * hs A * ((len u + len v + 2) * len (u-v))) := by
  have he : (fun g => quad A (Q *ᵥ g + u) - quad A (Q *ᵥ g + v)) =
      fun g => quad A u - quad A v + 2 * lin (Q *ᵥ A *ᵥ (u-v)) g := by
    funext g
    rw [shift_quad A Q hA hQ, shift_quad A Q hA hQ,mulVec_sub,mulVec_sub]
    simp only [lin,star_sub,sub_dotProduct,Complex.sub_re]
    ring
  rw [he]
  refine ((RMS.const _).add (RMS.linear _)).mono ?_
  have h := (projected_le Q hQ hi (A *ᵥ (u-v))).trans (len_apply A _)
  change 2 * (_ + 2 * len _) ≤ _
  linarith only [h,quad_difference A hA u v]

end C1.Tie
