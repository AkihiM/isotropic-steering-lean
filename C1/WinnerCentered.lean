import C1.WinnerFourth

/-! A dimension-free fourth moment of a centered Hermitian quadratic form. -/
noncomputable section
open MeasureTheory Real Matrix Finset
namespace C1.Fourth
variable {d : ℕ}

lemma jensen {f : Vec d → ℝ} (hf : Integrable f (gaussian d))
    (hf' : Integrable (fun g => f g ^ 4) (gaussian d)) :
    (∫ g, f g ∂gaussian d)^4 ≤ ∫ g, f g ^4 ∂gaussian d := by
  let a := ∫ g, f g ∂gaussian d
  have h (t : ℝ) : 4*a^3*t - 3*a^4 ≤ t^4 := by
    linarith only [mul_nonneg (sq_nonneg (t-a))
      (add_nonneg (sq_nonneg (t+a)) (show 0 ≤ 2*a^2 by positivity))]
  have ht := hf.const_mul (4*a^3)
  have hi : Integrable (fun g => 4*a^3*f g - 3*a^4) (gaussian d) :=
    ht.sub (integrable_const _)
  refine le_trans ?_ (integral_mono hi hf' fun g => h _)
  rw [integral_sub ht (integrable_const _), integral_const_mul,integral_const,probReal_univ,one_smul]
  unfold a
  exact le_of_eq (by ring)

lemma bilinear (A : Mat d) :
    let G (p : Vec d × Vec d) := Tie.lin (A *ᵥ p.1) p.2 ^ 4
    Integrable G ((gaussian d).prod (gaussian d)) ∧
    (∫ p, G p ∂(gaussian d).prod (gaussian d)) ≤ hs A^4 * line^2 := by
  let G (p : Vec d × Vec d) := Tie.lin (A *ᵥ p.1) p.2 ^ 4
  have hl : Continuous (fun p : Vec d × Vec d => A *ᵥ p.1) :=
    A.mulVecLin.continuous_of_finiteDimensional.comp continuous_fst
  have hm : Measurable G := by
    apply Continuous.measurable
    unfold G Tie.lin dotProduct
    fun_prop
  let h (x : Vec d) := ∫ y, G (x,y) ∂gaussian d
  have hn (x) : 0 ≤ h x := integral_nonneg fun y => by unfold G; positivity
  have hu (x) : h x ≤ mass (A *ᵥ x)^2 * line := (lin (A *ᵥ x)).2
  have hM := (matrix A).1.mul_const line
  have hh : Integrable h (gaussian d) := by
    refine hM.mono' (hm.stronglyMeasurable.integral_prod_right' (ν := gaussian d)).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (hn _)]
    exact hu x
  have hi : Integrable G ((gaussian d).prod (gaussian d)) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨ae_of_all _ (fun x => (lin (A *ᵥ x)).1),?_⟩
    have he (x y) : ‖G (x,y)‖ = G (x,y) := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by unfold G; positivity)]
    simp only [he]
    exact hh
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi]
  refine (integral_mono hh hM hu).trans ?_
  rw [integral_mul_const, sq line,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (matrix A).2 line_nonneg

lemma difference (A : Mat d) (hA : A.IsHermitian) :
    let F (p : Vec d × Vec d) := (quad A p.1 - quad A p.2)^4
    Integrable F ((gaussian d).prod (gaussian d)) ∧
    (∫ p, F p ∂(gaussian d).prod (gaussian d)) ≤ (16*line^2)*hs A^4 := by
  let F (p : Vec d × Vec d) := (quad A p.1 - quad A p.2)^4
  let G (p : Vec d × Vec d) := Tie.lin (A *ᵥ p.1) p.2 ^ 4
  have hm : Measurable F := by unfold F quad mulVec dotProduct; fun_prop
  obtain ⟨T,hT,he⟩ := Tie.pair_rotation d
  have hfg : F ∘ T = fun p => 16 * G p := by
    funext p
    unfold Function.comp F G
    rw [he A hA,mul_pow]
    norm_num
  have hi : Integrable F ((gaussian d).prod (gaussian d)) := by
    rw [← hT.integrable_comp hm.aestronglyMeasurable,hfg]
    exact (bilinear A).1.const_mul _
  refine ⟨hi,?_⟩
  have hr := integral_map hT.measurable.aemeasurable
    (show AEStronglyMeasurable F _ from hT.map_eq.symm ▸ hi.aestronglyMeasurable)
  rw [hT.map_eq] at hr
  change _ = ∫ p, (F ∘ T) p ∂_ at hr
  rw [hr,hfg,integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (bilinear A).2 (by norm_num : (0:ℝ) ≤ 16)).trans_eq (by ring)

theorem centered (A : Mat d) (hA : A.IsHermitian) :
    Integrable (fun g => (quad A g - tr A)^4) (gaussian d) ∧
    (∫ g, (quad A g - tr A)^4 ∂gaussian d) ≤ (16*line^2)*hs A^4 := by
  let F (p : Vec d × Vec d) := (quad A p.1 - quad A p.2)^4
  let h (x : Vec d) := ∫ y, F (x,y) ∂gaussian d
  have hi : Integrable F ((gaussian d).prod (gaussian d)) := (difference A hA).1
  have hh : Integrable h (gaussian d) := hi.integral_prod_left
  have he : ∀ᵐ x ∂gaussian d, (quad A x - tr A)^4 ≤ h x := by
    filter_upwards [hi.prod_right_ae] with x hx
    have hi' : Integrable (fun y => quad A x - quad A y) (gaussian d) :=
      (integrable_const _).sub (integrable_quad A)
    have hj := jensen hi' hx
    rw [integral_sub (integrable_const _) (integrable_quad A),integral_const,probReal_univ,
      one_smul,integral_quad] at hj
    exact hj
  have hu : Integrable (fun x => (quad A x - tr A)^4) (gaussian d) := by
    refine hh.mono' (by unfold quad mulVec dotProduct; fun_prop) ?_
    filter_upwards [he] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact hx
  refine ⟨hu,(integral_mono_ae hu hh he).trans ?_⟩
  rw [show (∫ x, h x ∂gaussian d) = ∫ p, F p ∂(gaussian d).prod (gaussian d) from
    (integral_prod _ hi).symm]
  exact (difference A hA).2

lemma sq_int {f : Vec d → ℝ} (hm : Measurable f)
    (hi : Integrable (fun g => f g ^4) (gaussian d)) :
    Integrable (fun g => f g ^2) (gaussian d) := by
  refine (hi.add (integrable_const 1)).mono' (by fun_prop) (ae_of_all _ fun g => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),Pi.add_apply]
  nlinarith only [sq_nonneg (f g ^ 2 - 1/2)]

lemma quad_sq_int (A : Mat d) (hA : A.IsHermitian) :
    Integrable (fun g => quad A g ^2) (gaussian d) := by
  have hm : Measurable (quad A) := by unfold quad mulVec dotProduct; fun_prop
  have hi := sq_int (f := fun g => quad A g - tr A) (by fun_prop) (centered A hA).1
  refine ((hi.const_mul 2).add (integrable_const (2*tr A^2))).mono' (by fun_prop)
    (ae_of_all _ fun g => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),Pi.add_apply]
  nlinarith only [sq_nonneg (quad A g - 2*tr A)]

end C1.Fourth
