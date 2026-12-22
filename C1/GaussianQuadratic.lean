import C1.Statements
import C1.GaussianRotation

noncomputable section
open MeasureTheory Matrix

namespace C1

variable {d : ℕ}

theorem integrable_mass (d : ℕ) : Integrable (mass (d := d)) (gaussian d) :=
  integrable_finsetSum Finset.univ (f := fun i (g : Vec d) => ‖g i‖ ^ 2)
    fun i _ => integrable_gaussian_coord i

theorem integral_mass (d : ℕ) : (∫ g, mass g ∂gaussian d) = (d : ℝ) := by
  unfold mass
  rw [integral_finsetSum _ (fun i _ => integrable_gaussian_coord i)]
  simp [integral_gaussian_coord]

private theorem gaussian_form (A : Mat d) (g : Vec d) :
    star g ⬝ᵥ A.mulVec g = ∑ i, ∑ j, A i j * (star (g i) * g j) := by
  simp only [dotProduct, Pi.star_apply, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by ring

private theorem integrable_gaussian_row (A : Mat d) (i : Fin d) :
    Integrable (fun g => ∑ j, A i j * (star (g i) * g j)) (gaussian d) :=
  integrable_finsetSum Finset.univ (fun j _ => (integrable_gaussian_cov i j).const_mul _)

theorem integrable_dot_mulVec (A : Mat d) :
    Integrable (fun g => star g ⬝ᵥ A.mulVec g) (gaussian d) := by
  simp_rw [gaussian_form]
  exact integrable_finsetSum Finset.univ fun i _ => integrable_gaussian_row A i

theorem integral_dot_mulVec (A : Mat d) :
    (∫ g, star g ⬝ᵥ A.mulVec g ∂gaussian d) = A.trace := by
  simp_rw [gaussian_form]
  rw [integral_finsetSum _ (fun i _ => integrable_gaussian_row A i)]
  unfold Matrix.trace
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => (integrable_gaussian_cov i j).const_mul (A i j))]
  simp only [integral_const_mul, integral_gaussian_cov]
  simp

theorem integrable_quad (A : Mat d) : Integrable (quad A) (gaussian d) :=
  Complex.reCLM.integrable_comp (integrable_dot_mulVec A)

theorem integral_quad (A : Mat d) : (∫ g, quad A g ∂gaussian d) = tr A := by
  change (∫ g, Complex.reCLM (star g ⬝ᵥ A.mulVec g) ∂gaussian d) = _
  rw [Complex.reCLM.integral_comp_comm (integrable_dot_mulVec A), integral_dot_mulVec]
  rfl

end C1

