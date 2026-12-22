import C1.Conditioning
import C1.Near

/-! The noncentral complex normal law of projections after conditioning.
Parallel columns are included as degenerate distributions. -/
noncomputable section
open Matrix MeasureTheory Real
open scoped ComplexConjugate
namespace C1
variable {d n : ℕ}

lemma measure_inner {v : Vec d} (hv : mass v = 1) :
    MeasurePreserving (fun g : Vec d => star v ⬝ᵥ g) (gaussian d) gaussianLine := by
  have hm : Measurable (fun g : Vec d => star v ⬝ᵥ g) := by unfold dotProduct; fun_prop
  refine ⟨hm, ?_⟩
  have hp := gaussian_pin v hv
  rw [← hp.map_eq, Measure.map_map hm hp.measurable]
  simp only [Function.comp_def, inner_pin hv]
  exact measurePreserving_fst.map_eq

lemma inner_law (v : Vec d) :
    Measure.map (fun g : Vec d => star v ⬝ᵥ g) (gaussian d) =
      Measure.map (fun z : ℂ => (√(mass v) : ℂ) * z) gaussianLine := by
  by_cases h : mass v = 0
  · have h0 := mass_eq_zero.mp h
    rw [h,h0]
    simp
  let r := √(mass v)
  let u := ((r : ℂ)⁻¹) • v
  have hr : 0 < r := sqrt_pos.mpr (lt_of_le_of_ne (mass_nonneg _) (Ne.symm h))
  have hsq : r ^ 2 = mass v := Real.sq_sqrt (mass_nonneg v)
  have hu : mass u = 1 := by
    unfold u mass
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr, mul_pow, ← Finset.mul_sum, inv_pow, hsq]
    exact inv_mul_cancel₀ h
  have hp := measure_inner hu
  have hm : Measurable (fun z : ℂ => (√(mass v) : ℂ) * z) := by fun_prop
  rw [← hp.map_eq, Measure.map_map hm hp.measurable]
  congr 1
  funext g
  change star v ⬝ᵥ g = (r : ℂ) * (star u ⬝ᵥ g)
  unfold u
  rw [star_smul, smul_dotProduct, smul_eq_mul,
    Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_assoc,
    mul_inv_cancel₀ (by exact_mod_cast hr.ne'), one_mul]

lemma inner_pin_law (u v : Vec d) (hu : mass u = 1) (hv : mass v = 1) (z : ℂ) :
    Measure.map (fun g => star v ⬝ᵥ pin u z g) (gaussian d) =
      Measure.map (fun ζ : ℂ =>
        (star v ⬝ᵥ u) * z + (√(1 - ‖star u ⬝ᵥ v‖ ^ 2) : ℂ) * ζ) gaussianLine := by
  let r := v - (star u ⬝ᵥ v) • u
  have hr : mass r = 1 - ‖star u ⬝ᵥ v‖^2 := by unfold r; rw [mass_residual _ _ hu, hv]
  let a := (star v ⬝ᵥ u) * z
  have he : (fun g => star v ⬝ᵥ pin u z g) = (fun w => a + w) ∘ (fun g => star r ⬝ᵥ g) := by
    funext g
    simp only [Function.comp_apply, a, r, pin, star_sub, star_smul, dotProduct_add, sub_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, Complex.star_def]
    rw [← reverse_inner v u]
    ring
  have hm : Measurable (fun g : Vec d => star r ⬝ᵥ g) := by unfold dotProduct; fun_prop
  rw [he, ← Measure.map_map (by fun_prop) hm, inner_law, hr, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

lemma integral_pin {v : Vec d} (hv : mass v = 1) {f : Vec d → ℝ}
    (hf : Integrable f (gaussian d)) :
    (∫ g, f g ∂gaussian d) = ∫ z, ∫ g, f (pin v z g) ∂gaussian d ∂gaussianLine := by
  have hp := gaussian_pin v hv
  have hi := hp.integrable_comp_of_integrable hf
  have he := integral_map hp.measurable.aemeasurable
    (show AEStronglyMeasurable f _ from hp.map_eq.symm ▸ hf.aestronglyMeasurable)
  rw [hp.map_eq] at he
  exact he.trans (integral_prod _ hi)

namespace Frame
variable (F : Frame d n)

lemma pin_cont (i : Fin n) (z : ℂ) : Continuous (pin (F.v i) z) := by
  unfold pin dotProduct; fun_prop

@[simp] lemma X_pin (i : Fin n) (z : ℂ) (g : Vec d) :
    F.X (pin (F.v i) z g) i = ‖z‖ ^ 2 := by
  rw [X, inner_pin (F.norm_one i)]

lemma pin_tail (i j : Fin n) (z : ℂ) (x : ℝ) :
    (gaussian d).real {g | x < F.X (pin (F.v i) z g) j} =
      gaussianLine.real {ζ | x < ‖(star (F.v j) ⬝ᵥ F.v i) * z +
        (√(1 - F.ov i j) : ℂ) * ζ‖ ^ 2} := by
  let s := {a : ℂ | x < ‖a‖ ^ 2}
  have hs : MeasurableSet s := by unfold s; measurability
  have he := congrArg (fun μ : Measure ℂ => μ.real s)
    (inner_pin_law _ _ (F.norm_one i) (F.norm_one j) z)
  have hm : Measurable (fun g => star (F.v j) ⬝ᵥ pin (F.v i) z g) := by
    unfold pin dotProduct; fun_prop
  dsimp only [Measure.real] at he
  rw [Measure.map_apply hm hs, Measure.map_apply (by fun_prop) hs] at he
  exact he

end Frame
end C1
