import C1.PinMoment
import C1.WinnerReduction
import C1.VolumeConditioning

/-! Fourth Gaussian moments by bilinear decoupling. No dimension-dependent
constant enters in the row sum, by weighted Cauchy–Schwarz. -/
noncomputable section
open MeasureTheory Real Matrix Finset
namespace C1.Fourth
variable {d : ℕ}

def line := ∫ z : ℂ, ‖z‖^4 ∂gaussianLine

lemma line_nonneg : 0 ≤ line := integral_nonneg fun z => by positivity

lemma line_int : Integrable (fun z : ℂ => ‖z‖^4) gaussianLine := by
  have hf : Integrable (fun z : ℂ => (‖z‖^2)^2) gaussianLine := by
    rw [gaussianLine_radial_int (f := fun x => x^2) (by fun_prop)]
    let C := ErrorIntegral.cap 2 (1/2)
    refine ((integrableOn_exp_mul_Ioi (by norm_num : -(1/2:ℝ) < 0) 0).const_mul C).mono'
      (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have h0 : 0 ≤ x := le_of_lt hx
    have h := ErrorIntegral.poly_tail 2 x
    rw [ErrorIntegral.tail,abs_of_nonneg h0] at h
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0
      (le_add_of_nonneg_left zero_le_one) 2) (exp_pos _).le).trans h
  simpa only [← pow_mul] using hf

lemma projection (v : Vec d) :
    Integrable (fun g => ‖star v ⬝ᵥ g‖^4) (gaussian d) ∧
    (∫ g, ‖star v ⬝ᵥ g‖^4 ∂gaussian d) = mass v ^ 2 * line := by
  have hm : Measurable (fun g : Vec d => star v ⬝ᵥ g) := by unfold dotProduct; fun_prop
  let a := (√(mass v):ℂ)
  have he : ‖a‖^4 = mass v ^ 2 := by
    rw [show (4:ℕ) = 2*2 by decide, pow_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      sq_sqrt (mass_nonneg _)]
  have hi : Measurable (fun z : ℂ => a*z) := by fun_prop
  have hz : Measurable (fun z : ℂ => ‖z‖^4) := by fun_prop
  have hr : Measure.map (fun g => star v ⬝ᵥ g) (gaussian d) =
      Measure.map (fun z : ℂ => a*z) gaussianLine := inner_law v
  constructor
  · change Integrable ((fun z : ℂ => ‖z‖^4) ∘ (fun g => star v ⬝ᵥ g)) (gaussian d)
    rw [← integrable_map_measure hz.aestronglyMeasurable hm.aemeasurable,hr,
      integrable_map_measure hz.aestronglyMeasurable hi.aemeasurable]
    simp only [Function.comp_def,norm_mul,mul_pow]
    exact line_int.const_mul _
  · rw [← integral_map hm.aemeasurable hz.aestronglyMeasurable,hr,
      integral_map hi.aemeasurable hz.aestronglyMeasurable]
    simp only [norm_mul,mul_pow,he,integral_const_mul,line]

lemma lin (v : Vec d) :
    Integrable (fun g => Tie.lin v g ^ 4) (gaussian d) ∧
    (∫ g, Tie.lin v g ^ 4 ∂gaussian d) ≤ mass v ^ 2 * line := by
  obtain ⟨hi,he⟩ := projection v
  have hh (g) : Tie.lin v g ^ 4 ≤ ‖star v ⬝ᵥ g‖^4 := by
    rw [← Even.pow_abs (by decide : Even (4:ℕ))]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _
  have hl : Integrable (fun g => Tie.lin v g ^ 4) (gaussian d) := by
    refine hi.mono' ((Tie.lin_int v).aemeasurable.pow_const 4).aestronglyMeasurable (ae_of_all _ fun g => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact hh _
  exact ⟨hl,(integral_mono hl hi hh).trans_eq he⟩

lemma matrix (A : Mat d) :
    Integrable (fun g => mass (A *ᵥ g) ^ 2) (gaussian d) ∧
    (∫ g, mass (A *ᵥ g)^2 ∂gaussian d) ≤ hs A ^ 4 * line := by
  let a (i) := Volume.len (A i)
  let u (i) := Volume.normalized (A i)
  let f (i) (g : Vec d) := ‖u i ⬝ᵥ g‖^4
  have hm (i) : mass (star (u i)) ≤ 1 := by
    simp only [mass,Pi.star_apply,norm_star]
    by_cases h : A i = 0
    · simp [u,h,Volume.normalized]
    · exact (Volume.unit_normalized _ h).le
  have hi (i) : Integrable (f i) (gaussian d) ∧ (∫ g, f i g ∂gaussian d) ≤ line := by
    have hz := projection (star (u i))
    rw [star_star] at hz
    exact ⟨hz.1,hz.2.trans_le (mul_le_of_le_one_left line_nonneg
      (pow_le_one₀ (mass_nonneg _) (hm i)))⟩
  have ha : ∑ i, a i ^ 2 = hs A ^ 2 := by
    simp only [a,Volume.len_sq,hs,sq_sqrt (sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => sq_nonneg _)]
  let F (g : Vec d) := hs A ^ 2 * ∑ i, a i ^ 2 * f i g
  have hF : Integrable F (gaussian d) := (integrable_finsetSum _
    (fun i _ => (hi i).1.const_mul (a i^2))).const_mul _
  have hu (g) : mass (A *ᵥ g)^2 ≤ F g := by
    have he : mass (A *ᵥ g) = ∑ i, a i * (a i * ‖u i ⬝ᵥ g‖^2) := by
      refine sum_congr rfl fun i _ => ?_
      change ‖A i ⬝ᵥ g‖ ^ 2 = _
      have hv : (a i:ℂ) • u i = A i := Volume.reconstruct _
      conv_lhs => rw [← hv,smul_dotProduct,smul_eq_mul,norm_mul,Complex.norm_real,
        Real.norm_eq_abs,mul_pow,sq_abs,sq (a i),mul_assoc]
    rw [he]
    refine (sum_mul_sq_le_sq_mul_sq univ a (fun i => a i * ‖u i ⬝ᵥ g‖^2)).trans_eq ?_
    rw [ha]
    simp only [F,f,mul_pow,← pow_mul]
  have hA : Integrable (fun g => mass (A *ᵥ g) ^ 2) (gaussian d) := by
    have hma : Integrable (fun g => mass (A *ᵥ g)) (gaussian d) := by
      simp_rw [mass_mul]; exact integrable_quad _
    refine hF.mono' (hma.aemeasurable.pow_const 2).aestronglyMeasurable (ae_of_all _ fun g => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hu _
  refine ⟨hA,(integral_mono hA hF hu).trans ?_⟩
  unfold F
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => (hi i).1.const_mul _)]
  simp_rw [integral_const_mul]
  rw [show hs A^4 * line = hs A^2 * ((∑ i, a i^2)*line) by rw [ha]; ring,sum_mul]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (hi i).2 (sq_nonneg _)) (sq_nonneg _)

end C1.Fourth
