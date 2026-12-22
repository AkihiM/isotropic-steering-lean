import C1.TwoCopiesTensor
import C1.TwoCopiesRatio

/-!
The operator of the projective score in dimension q, its Haar expectation,
and the score for the tensor product of two isotropic states in dimension d.
-/
noncomputable section
open Matrix MeasureTheory
open scoped ComplexConjugate
namespace C1.TwoCopies
open Necessity
abbrev Pair (q : ℕ) := Fin q × Fin q
abbrev Bipartite (q : ℕ) := Matrix (Pair q) (Pair q) ℂ
variable {q : ℕ} [NeZero q]

/-- The maximally entangled projection. -/
def entangled (q : ℕ) : Bipartite q := Matrix.of fun x y ↦
  if x.1 = x.2 ∧ y.1 = y.2 then (q : ℂ)⁻¹ else 0

def operator (U : Bases q) : Bipartite q := Matrix.of fun x y ↦
  ∑ a, (proj (Necessity.col U a))ᵀ x.1 y.1 * proj (Necessity.col U a) x.2 y.2

omit [NeZero q] in
lemma operator_entry (U : Bases q) (x y : Pair q) :
    operator U x y = ∑ a, (Necessity.col U a y.1 * Necessity.col U a x.2) *
      conj (Necessity.col U a x.1 * Necessity.col U a y.2) := by
  unfold operator
  rw [Matrix.of_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [proj,transpose_apply,vecMulVec_apply,Pi.star_apply,Complex.star_def,map_mul]
  ring

omit [NeZero q] in
lemma continuous_operator (x y : Pair q) : Continuous (fun U ↦ operator U x y) := by
  simp_rw [operator_entry]
  apply continuous_finsetSum
  intro i _
  exact ((continuous_col _ _).mul (continuous_col _ _)).mul
    (continuous_star.comp ((continuous_col _ _).mul (continuous_col _ _)))

/-- The second moment after partial transposition, evaluated on matrix entries. -/
theorem operator_mean (x y : Pair q) :
    (∫ U, operator U x y ∂basisLaw q) =
      ((1 : Bipartite q) x y + (q : ℂ) * entangled q x y) / ((q : ℂ) + 1) := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  simp_rw [operator_entry]
  rw [integral_finsetSum]
  · change (∑ a, moment a y.1 x.2 x.1 y.2) = _
    simp only [moment_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Matrix.one_apply, entangled, Matrix.of_apply]
    simp only [show (y.1 = x.1 ∧ x.2 = y.2) ↔ (x=y) by rw [Prod.ext_iff]; grind,
       show (y.1 = y.2 ∧ x.2 = x.1) ↔ (x.1 = x.2 ∧ y.1 = y.2) by grind]
    rw [← mul_div_assoc,mul_div_mul_left _ _ hq]
    simp [mul_ite,hq]
  · intro a _
    exact (((continuous_col _ _).mul (continuous_col _ _)).mul
      (continuous_star.comp ((continuous_col _ _).mul (continuous_col _ _)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)

def quantum (R : Bipartite q) (U : Bases q) : ℝ := (R * operator U).trace.re

omit [NeZero q] in
lemma continuous_quantum (R : Bipartite q) : Continuous (quantum R) := by
  unfold quantum
  simp only [trace, diag_apply, Matrix.mul_apply]
  exact Complex.continuous_re.comp (continuous_finsetSum _ fun i _ ↦
    continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_operator _ _))

def overlapSum (R : Bipartite q) := ∑ i, ∑ j, R (i,i) (j,j)

theorem quantum_mean (R : Bipartite q) :
    (∫ U, quantum R U ∂basisLaw q) = (R.trace.re + (overlapSum R).re) / (q+1) := by
  have hd : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have he (i j : Pair q) : Integrable (fun U ↦ R i j * operator U j i) (basisLaw q) :=
    ((continuous_operator j i).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _
  have hrow (i : Pair q) : Integrable (fun U ↦ ∑ j, R i j * operator U j i) (basisLaw q) :=
    integrable_finsetSum _ fun j _ ↦ he i j
  have ht : Integrable (fun U ↦ (R * operator U).trace) (basisLaw q) :=
    integrable_finsetSum _ fun i _ ↦ hrow i
  have hh : (∫ U, (R * operator U).trace ∂basisLaw q) =
      (R.trace + overlapSum R) / ((q : ℂ) + 1) := by
    simp only [trace,diag_apply,Matrix.mul_apply]
    rw [integral_finsetSum _ (fun i _ ↦ hrow i)]
    simp_rw [integral_finsetSum _ (fun j _ ↦ he _ j), integral_const_mul, operator_mean,
      ← mul_div_assoc, ← Finset.sum_div, mul_add, Finset.sum_add_distrib]
    congr 1
    simp [Matrix.one_apply]
    simp only [entangled, Matrix.of_apply, Fintype.sum_prod_type, mul_ite, mul_zero,
        mul_inv_cancel₀ hd, mul_one, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, overlapSum]
  change (∫ U, Complex.reCLM ((R * operator U).trace) ∂basisLaw q) = _
  rw [Complex.reCLM.integral_comp_comm ht, hh]
  have hcast : ((q : ℂ) + 1) = ((q + 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast]
  rw [Complex.reCLM_apply,Complex.div_ofReal_re,Complex.add_re]

/-- Isotropic state at the projective threshold. -/
def critical (d : ℕ) : Bipartite d :=
  (threshold d : ℂ) • entangled d +
  (((1 - threshold d) / (d : ℝ)^2 : ℝ) : ℂ) • (1 : Bipartite d)

lemma entangled_trace : (entangled q).trace = 1 := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  simp [trace,entangled,Fintype.sum_prod_type,hq]

lemma entangled_sum : overlapSum (entangled q) = q := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  simp [overlapSum,entangled,hq]

lemma critical_trace : (critical q).trace = 1 := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  rw [critical,trace_add,trace_smul,trace_smul,entangled_trace,trace_one]
  simp only [Pair,Fintype.card_prod,Fintype.card_fin,smul_eq_mul]
  push_cast
  field_simp
  ring

lemma critical_sum : overlapSum (critical q) = (q : ℂ) * (fidelity q : ℂ) := by
  have hn : overlapSum (1 : Bipartite q) = q := by simp [overlapSum,Matrix.one_apply]
  simp only [overlapSum,critical,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  change _ * overlapSum (entangled q) + _ * overlapSum (1 : Bipartite q) = _
  rw [hn, entangled_sum,fidelity]
  push_cast
  ring

def decode (d : ℕ) : Fin (d^2) ≃ Pair d :=
  (finCongr (pow_two d)).trans finProdFinEquiv.symm

/-- Regroup the two copies by party. -/
def square {d : ℕ} (R : Bipartite d) : Bipartite (d^2) :=
  Matrix.of fun x y ↦
    R ((decode d x.1).1,(decode d x.2).1) ((decode d y.1).1,(decode d y.2).1) *
    R ((decode d x.1).2,(decode d x.2).2) ((decode d y.1).2,(decode d y.2).2)

omit [NeZero q] in
private lemma square_sum (f : Fin q → Fin q → ℂ) :
    (∑ i, ∑ j, f (decode q i).1 (decode q j).1 * f (decode q i).2 (decode q j).2) =
      (∑ i, ∑ j, f i j)^2 := by
  let g (x y : Pair q) := f x.1 y.1 * f x.2 y.2
  have hrow (i) : ∑ j, g (decode q i) (decode q j) = ∑ y, g (decode q i) y :=
    (decode q).sum_comp (g (decode q i))
  change (∑ i, ∑ j, g (decode q i) (decode q j)) = _
  simp_rw [hrow]
  rw [(decode q).sum_comp (fun x ↦ ∑ y, g x y)]
  simp only [Fintype.sum_prod_type, g, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [sq]

omit [NeZero q] in
lemma square_trace (R : Bipartite q) : (square R).trace = R.trace ^ 2 := by
  simp only [trace,diag_apply,Fintype.sum_prod_type,square,of_apply]
  exact square_sum (fun i j ↦ R (i,j) (i,j))

omit [NeZero q] in
lemma square_overlapSum (R : Bipartite q) : overlapSum (square R) = overlapSum R ^ 2 :=
  square_sum (fun i j ↦ R (i,i) (j,j))

theorem critical_mean :
    (∫ U, quantum (square (critical q)) U ∂basisLaw (q^2)) =
      (1 + (q : ℝ)^2 * fidelity q ^ 2) / ((q : ℝ)^2 + 1) := by
  rw [quantum_mean,square_trace,square_overlapSum,critical_trace,critical_sum]
  norm_cast
  simp [mul_pow]

theorem critical_violation :
    (∫ U, quantum (square (critical q)) U ∂basisLaw (q^2)) / (H (q^2) / (q^2 : ℕ)) =
      ratio q := by
  rw [critical_mean,ratio,Nat.cast_pow,div_div_eq_mul_div,div_mul_eq_mul_div,div_div]
  ring

end C1.TwoCopies
