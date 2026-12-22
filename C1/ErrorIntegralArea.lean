import C1.ErrorIntegralPins

/-! The two-coordinate section as an integral against ordinary planar area. -/
noncomputable section
open Real MeasureTheory Set Matrix Finset
namespace C1.ErrorIntegral

lemma line_area (f : ℂ → ℝ) :
    (∫ z, f z ∂gaussianLine) = ∫ z, exp (-‖z‖^2)/π * f z := by
  have hm : Measurable (fun z : ℂ => ENNReal.ofReal (exp (-‖z‖^2) / π)) := by fun_prop
  rw [gaussianLine, integral_withDensity_eq_integral_toReal_smul hm
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (.of_forall fun z => by
    dsimp only
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul])

lemma shifted_area (f : ℂ → ℝ) (u : ℂ) {v : ℝ} (hv : 0 < v) :
    (∫ y, f (u + (√v:ℂ)*y) ∂gaussianLine) =
      ∫ z, (exp (-(‖z-u‖^2 / v)) / π / v) * f z := by
  let A (z : ℂ) := (exp (-(‖z-u‖^2 / v)) / π) * f z
  have he : (∫ z, A (u+√v • z)) = v⁻¹ * ∫ z, A z := by
    rw [Measure.integral_comp_smul_of_nonneg volume (fun z => A (u+z)) (√v)
      (hR := sqrt_nonneg _), Complex.finrank_real_complex, Real.sq_sqrt hv.le, smul_eq_mul,
      integral_add_left_eq_self]
  rw [line_area]
  refine Eq.trans ?_ (he.trans ?_)
  · refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [A, add_sub_cancel_left, Complex.real_smul]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt hv.le,
      mul_div_cancel_left₀ _ hv.ne']
  · rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z => ?_)
    unfold A
    ring

def shellDensity (x : ℝ) (k : ℕ) (z : ℂ) : ℝ :=
  mollifier ((‖z‖^2 - x)/width k) / width k / π

def shellAverage (x : ℝ) (k : ℕ) (f : ℂ → ℝ) : ℝ :=
  ∫ z, shellDensity x k z * f z

def joint (a : ℂ) (v : ℝ) (z w : ℂ) : ℝ :=
  exp (-‖z‖^2) * exp (-(‖w - star a * z‖^2 / v)) / v

lemma joint_le (a z w : ℂ) {v : ℝ} (hv : 0 < v) :
    |joint a v z w| ≤ 1/v := by
  rw [joint, abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right ((mul_le_of_le_one_left (exp_pos _).le
    (exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))).trans
    (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))) hv.le

lemma grad_pair (T : Test) (z w r : ℂ) :
    pairing (T.grad w) (r * T.grad z) / 4 =
      T.slope (‖z‖^2) * T.slope (‖w‖^2) * pairing w (r*z) := by
  simp only [pairing_expand, Test.grad, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

end C1.ErrorIntegral

namespace C1.Frame
open ErrorIntegral
variable {d n : ℕ} (F : Frame d n)

def restMean (T : Test) (S : Finset (Fin n)) (i j : Fin n) (t : ℝ) (z w : ℂ) :=
  ∫ g, T.prodTest ((S.erase i).erase j) (F.pinPoint i j t z w g) ∂gaussian (d+n)

def pairWeight (i j : Fin n) (t : ℝ) (z w : ℂ) :=
  ErrorIntegral.joint (F.mixCorr i j t) (F.mixGap i j t) z w *
    pairing w ((star (F.v j) ⬝ᵥ F.v i) * z)

def sectionMean (T : Test) (S : Finset (Fin n)) (i j : Fin n) (t : ℝ) (z w : ℂ) :=
  F.pairWeight i j t z w * F.restMean T S i j t z w

lemma pinnedPair_eq (T : Test) (S : Finset (Fin n)) {i j : Fin n} (h : F.correlation i j < 1)
    (t : ℝ) (z w : ℂ) :
    F.pinnedPair T S i j t z w =
      T.slope (‖z‖^2) * T.slope (‖w‖^2) * pairing w ((star (F.v j) ⬝ᵥ F.v i) * z)
        * F.restMean T S i j t z w := by
  rw [pinnedPair, restMean, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun g => ?_)
  have hi : F.pinPoint i j t z w g i = z := by simp [pinPoint]
  have hj : F.pinPoint i j t z w g j = w := by simp [pinPoint, (F.pair_distinct h).symm]
  simp only [pairTest, hi, hj, mul_div_assoc, grad_pair]
  ring

theorem pair_area (x : ℝ) (k : ℕ) (S : Finset (Fin n)) {i j : Fin n}
    (h : F.correlation i j < 1) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    F.smoothPair (shell x k) S i j t = shellAverage x k fun z =>
      shellAverage x k (F.sectionMean (shell x k) S i j t z) := by
  rw [F.smoothPair_pinned _ S h ht, line_area, shellAverage]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have hv := F.mixGap_pos h (show t ∈ Icc (0:ℝ) 1 from ⟨ht.1.le, ht.2⟩)
  dsimp only
  rw [shifted_area (F.pinnedPair (shell x k) S i j t z) _ hv, shellAverage, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun w => ?_)
  simp only [F.pinnedPair_eq _ _ h, sectionMean, pairWeight, shellDensity, shell, ErrorIntegral.joint]
  ring

end C1.Frame
