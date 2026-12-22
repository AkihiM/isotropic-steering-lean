import C1.WinnerPinned
import C1.PairMoment
import C1.ErrorIntegralStein

/-! Exact means and variances of Gaussian quadratic forms after pinning.
The variance follows from the rotated difference of two independent copies. -/
noncomputable section
open Matrix MeasureTheory Real
namespace C1.Tie
variable {d : ℕ}

lemma linear_square (v : Vec d) :
    Integrable (fun g => lin v g ^ 2) (gaussian d) ∧
    (∫ g, lin v g ^ 2 ∂gaussian d) = mass v / 2 := by
  have hi : Integrable (fun g => lin v g ^ 2) (gaussian d) := by
    refine (integrable_quad (proj v)).mono' ((lin_int v).aemeasurable.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun g => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact lin_sq _ _
  have hd (g) : HasLineDerivAt ℝ (lin v) (lin v v) g v := by
    have he (r : ℝ) : lin v (g+r • v) = lin v g + r * lin v v := by
      simp [lin,dotProduct_smul,Complex.real_smul]
    unfold HasLineDerivAt
    simp_rw [he]
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (lin v v)).const_add (lin v g))
  have hm : Integrable (fun g => (2 * (star v ⬝ᵥ g).re) * lin v g) (gaussian d) := by
    simpa only [lin,sq,mul_assoc] using! hi.const_mul 2
  have h := ErrorIntegral.stein v (lin_int v) (integrable_const (lin v v)) hm hd
  change (∫ g, (2 * lin v g) * lin v g ∂gaussian d) = _ at h
  simp only [mul_assoc,← sq,integral_const_mul,integral_const,probReal_univ,one_smul,
    show lin v v = mass v by rw [lin,dot_mass,Complex.ofReal_re]] at h
  exact ⟨hi,by linarith⟩

lemma difference_square (A : Mat d) (hA : A.IsHermitian) :
    (∫ p : Vec d × Vec d, (quad A p.1 - quad A p.2)^2 ∂(gaussian d).prod (gaussian d))
      = 2 * hs A ^ 2 := by
  let f := fun p : Vec d × Vec d => (quad A p.1 - quad A p.2)^2
  let μ := (gaussian d).prod (gaussian d)
  obtain ⟨T,hT,hrot⟩ := pair_rotation d
  have hm : Measurable f := by unfold f quad mulVec dotProduct; fun_prop
  have hi := hT.integrable_comp_of_integrable (show Integrable f μ from (independent_difference A hA).1)
  have h := integral_map hT.measurable.aemeasurable
    (show AEStronglyMeasurable f (μ.map T) from hm.aestronglyMeasurable)
  rw [hT.map_eq] at h
  change (∫ p, f p ∂μ) = ∫ p, (f ∘ T) p ∂μ at h
  refine h.trans ?_
  rw [integral_prod _ hi]
  simp only [f,Function.comp_apply,hrot A hA,mul_pow,integral_const_mul,
    (linear_square _).2,mass_mul,integral_div,integral_quad,hs_sq_trace]
  ring

theorem centered_variance (A : Mat d) (hA : A.IsHermitian) :
    (∫ g, (quad A g - tr A)^2 ∂gaussian d) = hs A^2 := by
  let f (g) := quad A g - tr A
  have hi : Integrable f (gaussian d) := (integrable_quad A).sub (integrable_const _)
  have h2 : Integrable (fun g => f g ^ 2) (gaussian d) := (centered_sq A hA).1
  have hm : (∫ g, f g ∂gaussian d) = 0 := by
    unfold f
    rw [integral_sub (integrable_quad A) (integrable_const _),integral_quad]
    simp
  have he (x) : (∫ y, (quad A x - quad A y)^2 ∂gaussian d) =
      f x ^ 2 + ∫ y, f y ^ 2 ∂gaussian d := by
    have h (y) : (quad A x - quad A y)^2 = f x^2 - (2*f x)*f y + f y^2 := by
      unfold f
      ring
    simp_rw [h]
    have ht : Integrable (fun y => f x^2 - (2*f x)*f y) (gaussian d) :=
      (integrable_const _).sub (hi.const_mul _)
    rw [integral_add ht h2,
      integral_sub (integrable_const _) (hi.const_mul _),integral_const_mul,hm]
    simp
  have h := difference_square A hA
  rw [integral_prod _ (independent_difference A hA).1] at h
  simp_rw [he] at h
  rw [integral_add h2 (integrable_const _),integral_const,probReal_univ,one_smul] at h
  change (∫ x, f x ^ 2 ∂gaussian d) = _
  linarith

end C1.Tie


namespace C1.Tie
variable {d : ℕ}

lemma reflect_identity {f h : Vec d → ℝ} (hf : Integrable f (gaussian d))
    (he : ∀ g, f g + f (-g) = h g) :
    (∫ g, h g ∂gaussian d) = (∫ g, f g ∂gaussian d) + ∫ g, f g ∂gaussian d := by
  let N : Vec d ≃ₗ[ℝ] Vec d := LinearEquiv.neg ℝ
  have hN : MeasurePreserving (fun g => -g) (gaussian d) (gaussian d) :=
    gaussian_linear N (fun g => by simp [N])
  have hh := integral_map hN.measurable.aemeasurable
    (show AEStronglyMeasurable f _ from hN.map_eq.symm ▸ hf.aestronglyMeasurable)
  rw [hN.map_eq] at hh
  have ha : Integrable (fun g => f (-g)) (gaussian d) := hN.integrable_comp_of_integrable hf
  have hb := integral_add hf ha
  simp_rw [he,← hh] at hb
  exact hb

lemma affine_variance (A : Mat d) (hA : A.IsHermitian) (v : Vec d) :
    let f (g) := ((quad A g - tr A) + 2*lin v g)^2
    Integrable f (gaussian d) ∧
    (∫ g, f g ∂gaussian d) = hs A^2 + 2*mass v := by
  let f (g) := ((quad A g - tr A) + 2*lin v g)^2
  let h (g) := 2*(quad A g - tr A)^2 + 8*lin v g^2
  have he (g) : f g + f (-g) = h g := by
    have hq : quad A (-g) = quad A g := by simp [quad,Matrix.mulVec_neg]
    have hl : lin v (-g) = -lin v g := by simp [lin]
    simp only [f,h,hq,hl]
    ring
  have hm : Measurable f := by unfold f lin quad mulVec dotProduct; fun_prop
  have hi : Integrable h (gaussian d) := ((centered_sq A hA).1.const_mul _).add
    ((linear_square v).1.const_mul _)
  have hf : Integrable f (gaussian d) := by
    refine hi.mono' hm.aestronglyMeasurable (ae_of_all _ fun g => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ f g from sq_nonneg _),← he]
    exact le_add_of_nonneg_right (sq_nonneg _)
  refine ⟨hf,?_⟩
  have hb := reflect_identity hf he
  unfold h at hb
  rw [integral_add ((centered_sq A hA).1.const_mul _) ((linear_square v).1.const_mul _),
      integral_const_mul,integral_const_mul,centered_variance A hA,(linear_square v).2] at hb
  change (∫ g, f g ∂gaussian d) = _
  linarith

end C1.Tie

namespace C1
variable {d : ℕ}

theorem pin_mean_variance (A : Mat d) (hA : A.IsHermitian) (u : Vec d) (hu : mass u = 1) (z : ℂ) :
    let Q := 1-proj u
    let b := tr A + (‖z‖^2-1) * quad A u
    let Y := fun g => quad A (pin u z g)
    (∫ g, Y g ∂gaussian d) = b ∧ Integrable (fun g => (Y g-b)^2) (gaussian d) ∧
    (∫ g, (Y g-b)^2 ∂gaussian d) = hs (Q*A*Q)^2 + 2*‖z‖^2*mass (Q *ᵥ A *ᵥ u) := by
  let Q := 1-proj u
  let M := Q*A*Q
  let v := z • (Q *ᵥ A *ᵥ u)
  have hM : M.IsHermitian := by
    change (Q*A*Q)ᴴ = _
    rw [conjTranspose_mul,conjTranspose_mul,show Qᴴ = Q from compl_star _,hA.eq,← Matrix.mul_assoc]
  have ht : tr M = tr A - quad A u := pin_tr A u hu
  have he (g) : quad A (pin u z g) - (tr A + (‖z‖^2-1)*quad A u) =
      (quad M g - tr M) + 2*Tie.lin v g := by
    rw [pin_expand A hA,ht]
    unfold M v Q
    ring
  constructor
  · have hi : Integrable (fun g => ‖z‖^2*quad A u + quad M g) (gaussian d) :=
      (integrable_const _).add (integrable_quad _)
    simp only [pin_expand A hA]
    rw [integral_add hi ((Tie.lin_int v).const_mul _),integral_add (integrable_const _)
      (integrable_quad M),integral_const_mul (2:ℝ),Tie.lin_mean,integral_quad,ht,
      integral_const,probReal_univ,one_smul]
    ring
  · have hv : mass v = ‖z‖^2*mass (Q *ᵥ A *ᵥ u) := by
      simp only [v,mass,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,← Finset.mul_sum]
    simp only [he]
    obtain ⟨hi,h⟩ := Tie.affine_variance M hM v
    exact ⟨hi,h.trans (by rw [hv,← mul_assoc])⟩

end C1


namespace C1.Tie
variable {d : ℕ}

/-- Dimension-free fourth-moment comparison for the affine Hermitian forms
used after conditioning. -/
theorem affine_fourth (A : Mat d) (hA : A.IsHermitian) (v : Vec d) (b : ℝ) :
    let f (g) := b + (quad A g - tr A) + 2*lin v g
    Integrable (fun g => f g^2) (gaussian d) ∧ Integrable (fun g => f g^4) (gaussian d) ∧
    (∫ g, f g^4 ∂gaussian d) ≤ Fourth.coeff * (∫ g, f g^2 ∂gaussian d)^2 := by
  let p (g) := (quad A g - tr A) + 2*lin v g
  let f (g) := b + (quad A g - tr A) + 2*lin v g
  have hp : Integrable p (gaussian d) := ((integrable_quad A).sub (integrable_const _)).add
    ((lin_int v).const_mul _)
  have hm : (∫ g, p g ∂gaussian d) = 0 := by
    have hi : Integrable (fun g => quad A g - tr A) (gaussian d) :=
      (integrable_quad A).sub (integrable_const _)
    unfold p
    rw [integral_add hi ((lin_int v).const_mul _),integral_sub (integrable_quad A)
      (integrable_const _),integral_quad,integral_const_mul,lin_mean]
    simp
  obtain ⟨hi,hv⟩ := affine_variance A hA v
  change Integrable (fun g => p g ^ 2) (gaussian d) at hi
  change (∫ g, p g^2 ∂gaussian d) = _ at hv
  have he (g) : f g^2 = b^2 + 2*b*p g + p g^2 := by unfold f p; ring
  have hu : Integrable (fun g => b^2+2*b*p g) (gaussian d) :=
    (integrable_const _).add (hp.const_mul _)
  have hq : Integrable (fun g => f g^2) (gaussian d) := by
    simp_rw [he]
    exact hu.add hi
  let s := b^2+(hs A^2+2*mass v)
  have hs' : (∫ g, f g^2 ∂gaussian d) = s := by
    simp_rw [he]
    rw [integral_add hu hi,integral_add (integrable_const _) (hp.const_mul _),
      integral_const_mul,hm,hv]
    simp [s]
  have h₀ := mass_nonneg v
  have h₁ : |b|^2 ≤ s := by rw [sq_abs]; unfold s; linarith [sq_nonneg (hs A)]
  have h₂ : hs A^2 ≤ s := by unfold s; linarith [sq_nonneg b]
  have h₃ : mass v ≤ s := by unfold s; linarith [sq_nonneg b,sq_nonneg (hs A)]
  have h₄ := Fourth.shifted A hA v b (√s) (le_sqrt_of_sq_le h₁)
    (le_sqrt_of_sq_le h₂) (sqrt_le_sqrt h₃)
  refine ⟨hq,h₄.1,h₄.2.trans_eq ?_⟩
  change Fourth.coeff * (√s)^4 = Fourth.coeff * (∫ g, f g^2 ∂gaussian d)^2
  rw [hs',show (4:ℕ) = 2*2 by decide,pow_mul,sq_sqrt (h₀.trans h₃)]

end C1.Tie

