import C1.GaussianRotation
import C1.Frame

/-! One-coordinate Gaussian conditioning by exchanging the prescribed
coordinate with an extra independent Gaussian. This also covers d = 1. -/
noncomputable section
open Matrix MeasureTheory
namespace C1
variable {d : ℕ}

/-- z v + (I - vv*)g, in a form useful for repeated conditioning. -/
def pin (v : Vec d) (z : ℂ) (g : Vec d) : Vec d :=
  g + (z - star v ⬝ᵥ g) • v

lemma pin_formula (v : Vec d) (z : ℂ) (g : Vec d) :
    pin v z g = z • v + (1 - proj v) *ᵥ g := by
  rw [pin, Matrix.sub_mulVec, one_mulVec, proj_mul, sub_smul]
  abel

lemma inner_pin {v : Vec d} (hv : mass v = 1) (z : ℂ) (g : Vec d) :
    star v ⬝ᵥ pin v z g = z := by
  rw [pin, dotProduct_add, dotProduct_smul, dot_mass, hv, smul_eq_mul, Complex.ofReal_one]
  ring

lemma pin_twice {v : Vec d} (hv : mass v = 1) (z z' : ℂ) (g : Vec d) :
    pin v z' (pin v z g) = pin v z' g := by
  unfold pin
  have he : star v ⬝ᵥ (g + (z - star v ⬝ᵥ g) • v) = z := inner_pin hv z g
  rw [he, add_assoc, ← add_smul]
  congr 2
  ring

lemma pin_mass {v : Vec d} (hv : mass v = 1) (z : ℂ) (g : Vec d) :
    mass (pin v z g) - ‖z‖^2 = mass g - ‖star v ⬝ᵥ g‖^2 := by
  have h := mass_residual v (pin v z g) hv
  rw [inner_pin hv, pin_formula, add_sub_cancel_left, Matrix.sub_mulVec, one_mulVec,
    proj_mul, mass_residual _ _ hv] at h
  rw [pin_formula]
  rw [Matrix.sub_mulVec, one_mulVec, proj_mul]
  exact h.symm

private def exchange (v : Vec d) (g : Vec (d+1)) : Vec (d+1) :=
  Fin.cons (star v ⬝ᵥ Fin.tail g) (pin v (g 0) (Fin.tail g))

private lemma exchange_exchange {v : Vec d} (hv : mass v = 1) (g : Vec (d+1)) :
    exchange v (exchange v g) = g := by
  unfold exchange
  simp only [Fin.tail_cons, Fin.cons_zero, inner_pin hv, pin_twice hv]
  simp [pin]

private def exchangeEquiv (v : Vec d) (hv : mass v = 1) : Vec (d+1) ≃ₗ[ℂ] Vec (d+1) where
  toFun := exchange v
  invFun := exchange v
  left_inv := exchange_exchange hv
  right_inv := exchange_exchange hv
  map_add' g h := by
    have he : Fin.tail (g + h) = Fin.tail g + Fin.tail h := rfl
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [exchange, he, dotProduct_add]
    · simp [exchange, he, pin, dotProduct_add]
      ring
  map_smul' z g := by
    have he : Fin.tail (z • g) = z • Fin.tail g := rfl
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [exchange, he, dotProduct_smul]
    · simp [exchange, he, pin, dotProduct_smul]
      ring

lemma gaussian_exchange (v : Vec d) (hv : mass v = 1) :
    MeasurePreserving (exchange v) (gaussian (d+1)) (gaussian (d+1)) := by
  apply gaussian_linear ((exchangeEquiv v hv).restrictScalars ℝ)
  intro g
  change ∑ i, ‖exchange v g i‖ ^ 2 = _
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ (fun i => ‖g i‖ ^ 2)]
  simp only [exchange, Fin.cons_zero, Fin.cons_succ]
  have he := pin_mass hv (g 0) (Fin.tail g)
  change ‖star v ⬝ᵥ Fin.tail g‖ ^ 2 + mass (pin v (g 0) (Fin.tail g)) =
    ‖g 0‖ ^ 2 + mass (Fin.tail g)
  linarith

/-- Distributional identity used for integrating all functions of one
coordinate and the full Gaussian, with no choice of a conditional version. -/
theorem gaussian_pin (v : Vec d) (hv : mass v = 1) :
    MeasurePreserving (fun p : ℂ × Vec d => pin v p.1 p.2)
      (gaussianLine.prod (gaussian d)) (gaussian d) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℂ) 0
  have he : MeasurePreserving e (gaussian (d+1)) (gaussianLine.prod (gaussian d)) :=
    measurePreserving_piFinSuccAbove (fun _ => gaussianLine) 0
  have hr := he.comp ((gaussian_exchange v hv).comp he.symm)
  have h := (measurePreserving_snd (μ := gaussianLine) (ν := gaussian d)).comp hr
  convert h using 1
  ext p i
  simp [e, Function.comp_def, exchange, MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv]

end C1
