import C1.ErrorIntegralRegression
import C1.ProjectionLaw

/-!
# The explicit residual Gaussian law in §6

Coordinates on ℂ^(d+n) combine the original vector g with n independent
noises. For a prescribed pair of boundary values, each residual uses the
orthogonalized direction in this enlarged space. Directions of length zero
receive an arbitrary standardized coordinate, multiplied by zero.
-/

noncomputable section
open Real MeasureTheory Set Matrix Finset
namespace C1
open ErrorIntegral
variable {d n : ℕ}

private lemma join_length (v : Vec d) (w : Vec n) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    mass (Fin.append ((√t:ℂ) • v) ((√(1-t):ℂ) • w)) =
      t * mass v + (1-t) * mass w := by
  unfold mass
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Pi.smul_apply, smul_eq_mul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt ht.1.le,
    Real.sq_sqrt (sub_nonneg.mpr ht.2), ← Finset.mul_sum]

def noiseVec (i j l : Fin n) (a b : ℂ) : Vec n :=
  Pi.single l 1 - Pi.single i a - Pi.single j b

private lemma noise_length {i j l : Fin n} (hij : i ≠ j)
    (hl : l ∉ ({i,j} : Finset (Fin n))) (a b : ℂ) :
    mass (noiseVec i j l a b) = 1 + (‖a‖^2 + ‖b‖^2) := by
  have hi : l ≠ i := by intro h; exact hl (by simp [h])
  have hj : l ≠ j := by intro h; exact hl (by simp [h])
  have he (k : Fin n) : ‖noiseVec i j l a b k‖^2 = (if k=l then 1 else 0) +
      ((if k=i then ‖a‖^2 else 0) + (if k=j then ‖b‖^2 else 0)) := by
    by_cases h₁ : k = l
    · simp [noiseVec, h₁, hi, hj]
    by_cases h₂ : k = i
    · simp [noiseVec, h₂, hi.symm, hij]
    by_cases h₃ : k = j
    · simp [noiseVec, h₃, hj.symm, hij.symm]
    simp [noiseVec, h₁, h₂, h₃]
  simp only [mass, he, sum_add_distrib]
  simp

namespace Frame
variable (F : Frame d n)

def regDirection (i j : Fin n) (t : ℝ) (l : Fin n) : Vec (d+n) :=
  Fin.append ((√t:ℂ) • (F.v l - F.regVector i j t l))
    ((√(1-t):ℂ) • noiseVec i j l (F.regA i j t l) (F.regA j i t l))

theorem regDirection_length {i j l : Fin n} (h : F.correlation i j < 1)
    (hl : l ∉ ({i,j} : Finset (Fin n))) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    mass (F.regDirection i j t l) = F.regVariance i j t l := by
  rw [regDirection, join_length _ _ ht, noise_length (F.pair_distinct h) hl]
  rfl

def stdDirection (i j : Fin n) (t : ℝ) (l : Fin n) : Vec (d+n) := by
  classical
  exact if F.regDirection i j t l = 0 then Pi.single (Fin.natAdd d l) 1
    else Volume.normalized (F.regDirection i j t l)

lemma stdDirection_unit (i j : Fin n) (t : ℝ) (l : Fin n) :
    mass (F.stdDirection i j t l) = 1 := by
  unfold stdDirection
  split
  · simp [mass, Pi.single_apply, apply_ite norm, ite_pow]
  next hv => exact Volume.unit_normalized _ hv

def regSample (i j : Fin n) (t : ℝ) (g : Vec (d+n)) : Vec n :=
  fun l => star (F.stdDirection i j t l) ⬝ᵥ g

lemma regSample_measurable (i j : Fin n) (t : ℝ) : Measurable (F.regSample i j t) := by
  unfold regSample dotProduct
  fun_prop

def regLaw (i j : Fin n) (t : ℝ) : Measure (Vec n) :=
  (gaussian (d+n)).map (F.regSample i j t)

theorem regLaw_probability (i j : Fin n) (t : ℝ) : IsProbabilityMeasure (F.regLaw i j t) :=
  ⟨by rw [regLaw, Measure.map_apply (F.regSample_measurable i j t) MeasurableSet.univ]; simp⟩

theorem regLaw_marginal (i j : Fin n) (t : ℝ) (l : Fin n) :
    MeasurePreserving (fun z : Vec n => z l) (F.regLaw i j t) gaussianLine := by
  refine ⟨by fun_prop, ?_⟩
  rw [regLaw, Measure.map_map (by fun_prop) (F.regSample_measurable _ _ _)]
  exact (measure_inner (F.stdDirection_unit i j t l)).map_eq

theorem regSample_eq {i j l : Fin n} (h : F.correlation i j < 1)
    (hl : l ∉ ({i,j} : Finset (Fin n))) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) (g : Vec (d+n)) :
    (√(F.regVariance i j t l) : ℂ) * F.regSample i j t g l =
      star (F.regDirection i j t l) ⬝ᵥ g := by
  rw [← F.regDirection_length h hl ht, regSample, stdDirection]
  split
  next hv => simp [hv, mass]
  next =>
    conv_rhs => rw [← Volume.reconstruct (F.regDirection i j t l), star_smul, smul_dotProduct,
      smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
    rfl

/-- Prescribe the first phase to be zero; the second includes the rotation
that makes the covariance real. -/
def boundaryPhase (i j : Fin n) (x θ : ℝ) : ℂ :=
  let a := star (F.v i) ⬝ᵥ F.v j
  (√x:ℂ) * Complex.exp (θ*Complex.I) * (if a = 0 then 1 else star a / (‖a‖:ℂ))

theorem boundaryPhase_norm (i j : Fin n) (x θ : ℝ) : ‖F.boundaryPhase i j x θ‖ = √x := by
  unfold boundaryPhase
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_one]
  split
  · simp
  next h =>
    rw [norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr h), mul_one]

def boundaryShift (i j : Fin n) (x t θ : ℝ) : Vec n :=
  F.regShift i j t (√x : ℂ) (F.boundaryPhase i j x θ)

def boundaryH (i j : Fin n) (x t θ : ℝ) : ℝ :=
  if F.correlation i j < 1 then
    F.passProb {i,j} (F.regLaw i j t) x (F.regVariance i j t) (F.boundaryShift i j x t θ)
  else 0

lemma passProb_nonneg (K : Finset (Fin n)) (μ : Measure (Vec n)) (x : ℝ)
    (s : Fin n → ℝ) (u : Vec n) : 0 ≤ F.passProb K μ x s u := by
  refine div_nonneg (integral_nonneg fun z => ?_) (F.basisMass_nonneg K)
  unfold diskPass passMass
  refine sum_nonneg fun S _ => ?_
  split
  · exact Volume.prob_nonneg F.v F.w F.pos S
  exact le_rfl

/-- Small maximum after conditioning on two columns, or on a third column
and its noise as well. The centered test is used only for small pairs. -/
def ResidualSmall (c C : ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → ∀ i j, F.correlation i j < 1 → ∀ t ∈ Ioc (0:ℝ) 1,
    (∀ θ ∈ Ioc (-π) π, F.boundaryH i j x t θ ≤ C * exp (-c * m d x)) ∧
    (F.corr i j ≤ rho d x →
      F.residualLow {i,j} (F.regLaw i j t) (C * exp (-c * m d x)) x (F.regVariance i j t) 0 ∧
      ∀ θ ∈ Ioc (-π) π,
        F.residualLow {i,j} (F.regLaw i j t) (C * exp (-c * m d x)) x (F.regVariance i j t)
          (F.boundaryShift i j x t θ))

variable [NeZero n]

def signedFlux (x a : ℝ) (h : ℝ → ℝ → ℝ) : ℝ :=
  (1-a^2) * (∫ t in Ioc (0:ℝ) 1, a*x * angular x (t*a) (h t))

/-- Signed integrated form of the boundary derivative formula in §6.
The sum is over ordered pairs and includes the volume-sample weights. -/
def BoundaryFormula : Prop :=
  ∀ x : ℝ, 0 < x → 1 - F.tail x - (1 - exp (-x)) ^ d =
    ∑ i, ∑ j, F.w i * F.w j * signedFlux x (F.corr i j) (F.boundaryH i j x)

theorem coupling_of_boundary (hd : 2 ≤ d) {c C : ℝ} (hC : 0 ≤ C)
    (h : F.BoundaryFormula) (hs : F.ResidualSmall c C) :
    F.CouplingEstimate c C := by
  intro x hx
  refine ⟨fun i j => F.boundaryH i j x, ?_, fun i j => ⟨?_,?_⟩⟩
  · rw [abs_sub_comm, show 1 - (1 - exp (-x)) ^ d - F.tail x =
      1 - F.tail x - (1 - exp (-x)) ^ d by ring, h x hx]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_))
    have ha : 0 ≤ 1 - F.corr i j ^ 2 := by rw [F.corr_sq]; exact sub_nonneg.mpr (F.ov_le_one _ _)
    rw [abs_mul, abs_of_pos (mul_pos (F.pos i) (F.pos j)), signedFlux, abs_mul,
      abs_of_nonneg ha]
    exact le_rfl
  · intro t ht θ hθ
    by_cases hij : F.correlation i j < 1
    · have hn : 0 ≤ F.boundaryH i j x t θ := by
        rw [boundaryH, ite_eq_left hij]
        exact F.passProb_nonneg _ _ _ _ _
      rw [abs_of_nonneg hn]
      exact (hs x hx i j hij t ht).1 θ hθ
    simp only [boundaryH, hij, ite_false, abs_zero]
    positivity
  · intro hij t ht
    have hc : F.correlation i j ≤ 1/2 := by
      rw [F.corr_eq] at hij
      unfold correlation
      nlinarith [(rho_range hd hx.le).2, (rho_range hd hx.le).1]
    have hc' : F.correlation i j < 1 := by linarith
    obtain ⟨hz,hu⟩ := (hs x hx i j hc' t ht).2 hij
    refine ⟨F.regLaw i j t, F.regVariance i j t, F.regLaw_probability i j t,
      fun l _ => F.regLaw_marginal i j t l, F.regVariance_bounds hc' ht, hz, fun θ hθ =>
      ⟨F.boundaryShift i j x t θ, ?_, by simp only [boundaryH, hc', ite_true], hu θ hθ⟩⟩
    exact F.regShift_bound hc ht (by simp [Real.norm_eq_abs]) (F.boundaryPhase_norm i j x θ)

theorem scalar_of_boundary (hd : 2 ≤ d) (hL : 2 ≤ log d) {c C : ℝ} (hC : 0 ≤ C)
    (h : F.BoundaryFormula) (hs : F.ResidualSmall c C) :
    F.ScalarEstimate c (48*C*scalarConst) :=
  F.scalar_of_interpolation hd hL (by positivity)
    (F.interpolation_of_disk hd hL hC (F.disk_of_coupling hd hC (F.coupling_of_boundary hd hC h hs)))

end Frame
end C1
