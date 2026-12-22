import C1.PairDecouple

/-! Equal-radius comparison in §4. Sign-averaging replaces Fourier
extraction. Each sign is an independent phase shift by zero or π. -/
noncomputable section
open MeasureTheory Matrix
namespace C1.Tie
variable {d : ℕ}

def shifted (A Q : Mat d) (v : Vec d) :=
  ∫ g, |quad A (Q *ᵥ g + v)| ∂gaussian d

def evenMean (A Q : Mat d) (v : Vec d) :=
  (shifted A Q v + shifted A Q (-v)) / 2

def signMean (A Q : Mat d) (v w : Vec d) :=
  (evenMean A Q (v+w) + evenMean A Q (v-w)) / 2

lemma shifted_nn (A Q : Mat d) (v : Vec d) : 0 ≤ shifted A Q v :=
  integral_nonneg fun _ => abs_nonneg _

lemma evenMean_nn (A Q : Mat d) (v : Vec d) : 0 ≤ evenMean A Q v :=
  div_nonneg (add_nonneg (shifted_nn _ _ _) (shifted_nn _ _ _)) (by norm_num)

lemma signMean_nn (A Q : Mat d) (v w : Vec d) : 0 ≤ signMean A Q v w :=
  div_nonneg (add_nonneg (evenMean_nn _ _ _) (evenMean_nn _ _ _)) (by norm_num)

lemma shift_quad (A Q : Mat d) (hA : A.IsHermitian) (hQ : Qᴴ = Q) (v g : Vec d) :
    quad A (Q *ᵥ g + v) = quad (Q * A * Q) g + quad A v +
      2 * lin (Q *ᵥ (A *ᵥ v)) g := by
  rw [add_comm (Q *ᵥ g), qplus A hA, add_comm (quad A v)]
  simp only [quad, lin, Matrix.mulVec_mulVec, star_mulVec, ← dotProduct_mulVec,
    hQ, hA.eq, conjTranspose_mul, Matrix.mul_assoc]

lemma shift_int (A Q : Mat d) (hA : A.IsHermitian) (hQ : Qᴴ = Q) (v : Vec d) :
    Integrable (fun g => quad A (Q *ᵥ g + v)) (gaussian d) := by
  simp_rw [shift_quad A Q hA hQ]
  exact ((integrable_quad _).add (integrable_const _)).add ((lin_int _).const_mul 2)

private lemma scalar_sign (x y : ℝ) : 2 * |x| ≤ |x + 2*y| + |x - 2*y| ∧
    4 * |y| ≤ |x + 2*y| + |x - 2*y| := by
  constructor
  · have h := abs_add_le (x+2*y) (x-2*y)
    rw [show x + 2*y + (x - 2*y) = 2*x by ring, abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)] at h
    exact h
  · have h := abs_sub (x+2*y) (x-2*y)
    rw [show x + 2*y - (x - 2*y) = 4*y by ring, abs_mul, abs_of_pos (show (0:ℝ) < 4 by norm_num)] at h
    exact h

theorem even_bounds [NeZero d] (A Q : Mat d) (hA : A.IsHermitian) (hQ : Qᴴ = Q) (v : Vec d) :
    |tr (Q * A * Q) + quad A v| ≤ evenMean A Q v ∧
    hs (Q * A * Q) * firstMoment ^ 2 ≤ evenMean A Q v ∧
    2 * Real.sqrt (mass (Q *ᵥ (A *ᵥ v))) * firstMoment ≤ evenMean A Q v := by
  let x := fun g => quad (Q * A * Q) g + quad A v
  let y := lin (Q *ᵥ (A *ᵥ v))
  have hx : Integrable x (gaussian d) := (integrable_quad _).add (integrable_const _)
  have hy : Integrable y (gaussian d) := lin_int _
  have hp := (shift_int A Q hA hQ v).abs
  have hn := (shift_int A Q hA hQ (-v)).abs
  have hs₁ (g : Vec d) : quad A (Q *ᵥ g + v) = x g + 2*y g := shift_quad A Q hA hQ v g
  have hs₂ (g : Vec d) : quad A (Q *ᵥ g + -v) = x g - 2*y g := by
    rw [shift_quad A Q hA hQ, Matrix.mulVec_neg, Matrix.mulVec_neg]
    simp [x,y,quad,lin,sub_eq_add_neg,Matrix.mulVec_neg]
  have h₁ := integral_mono (hx.abs.const_mul 2) (hp.add hn)
    (fun g => by simp only [Pi.add_apply,hs₁,hs₂]; exact (scalar_sign (x g) (y g)).1)
  have h₂ := integral_mono (hy.abs.const_mul 4) (hp.add hn)
    (fun g => by simp only [Pi.add_apply,hs₁,hs₂]; exact (scalar_sign (x g) (y g)).2)
  simp only [Pi.add_apply, integral_const_mul, integral_add hp hn] at h₁ h₂
  have h₃ : (∫ g, |x g| ∂gaussian d) ≤ evenMean A Q v := by
    unfold evenMean shifted
    linarith only [h₁]
  refine ⟨le_trans ?_ h₃, le_trans (decoupled_hs _ ?_ _) h₃, ?_⟩
  · have he : (∫ g, x g ∂gaussian d) = tr (Q * A * Q) + quad A v := by
      unfold x
      rw [integral_add (integrable_quad _) (integrable_const _), integral_quad]
      simp
    rw [← he]
    exact abs_integral_le_integral_abs
  · simp only [IsHermitian, conjTranspose_mul, hQ, hA.eq, Matrix.mul_assoc]
  · unfold y at h₂
    rw [lin_abs] at h₂
    unfold evenMean shifted
    linarith only [h₂]

lemma length_sign (v w : Vec d) :
    Real.sqrt (mass v) + Real.sqrt (mass w) ≤
      Real.sqrt (mass (v+w)) + Real.sqrt (mass (v-w)) := by
  have he : mass (v+w) + mass (v-w) = 2*mass v + 2*mass w := by
    simp only [← quad_one, qplus _ isHermitian_one, qminus _ isHermitian_one]
    ring
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [he, Real.sq_sqrt (mass_nonneg v), Real.sq_sqrt (mass_nonneg w),
    Real.sq_sqrt (mass_nonneg (v+w)), Real.sq_sqrt (mass_nonneg (v-w)),
    sq_nonneg (Real.sqrt (mass v) - Real.sqrt (mass w)),
    mul_nonneg (Real.sqrt_nonneg (mass (v+w))) (Real.sqrt_nonneg (mass (v-w)))]

theorem sign_bounds [NeZero d] (A Q : Mat d) (hA : A.IsHermitian) (hQ : Qᴴ = Q) (v w : Vec d) :
    |tr (Q * A * Q) + (quad A v + quad A w)| ≤ signMean A Q v w ∧
    hs (Q * A * Q) * firstMoment ^ 2 ≤ signMean A Q v w ∧
    (Real.sqrt (mass (Q *ᵥ (A *ᵥ v))) + Real.sqrt (mass (Q *ᵥ (A *ᵥ w)))) *
      firstMoment ≤ signMean A Q v w := by
  obtain ⟨hx, hs₁, h₁⟩ := even_bounds A Q hA hQ (v+w)
  obtain ⟨hy, hs₂, h₂⟩ := even_bounds A Q hA hQ (v-w)
  unfold signMean
  refine ⟨?_, by linarith only [hs₁,hs₂], ?_⟩
  · rw [qplus _ hA] at hx
    rw [qminus _ hA] at hy
    rw [abs_le] at hx hy ⊢
    constructor <;> linarith only [hx,hy]
  · rw [mulVec_add, mulVec_add] at h₁
    rw [mulVec_sub, mulVec_sub] at h₂
    refine (mul_le_mul_of_nonneg_right (length_sign _ _) firstMoment_pos.le).trans ?_
    linarith only [h₁,h₂]

lemma qscale_complex (A : Mat d) (v : Vec d) (z : ℂ) :
    quad A (z • v) = ‖z‖ ^ 2 * quad A v := by
  simp only [quad, star_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    Complex.star_def, ← mul_assoc]
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

lemma mass_smul (v : Vec d) (z : ℂ) : mass (z • v) = ‖z‖ ^ 2 * mass v := by
  rw [← quad_one, qscale_complex, quad_one]

theorem radius_bounds [NeZero d] (A Q : Mat d) (hA : A.IsHermitian) (hQ : Qᴴ = Q) (v w : Vec d)
    {a b : ℂ} {r : ℝ} (ha : ‖a‖ ^ 2 = r) (hb : ‖b‖ ^ 2 = r) :
    |tr (Q * A * Q) + r * (quad A v + quad A w)| ≤ signMean A Q (a • v) (b • w) ∧
    hs (Q * A * Q) * firstMoment ^ 2 ≤ signMean A Q (a • v) (b • w) ∧
    Real.sqrt r * (Real.sqrt (mass (Q *ᵥ (A *ᵥ v))) + Real.sqrt (mass (Q *ᵥ (A *ᵥ w)))) *
      firstMoment ≤ signMean A Q (a • v) (b • w) := by
  have h := sign_bounds A Q hA hQ (a • v) (b • w)
  have hr : 0 ≤ r := ha ▸ sq_nonneg _
  simpa only [qscale_complex, Matrix.mulVec_smul, mass_smul, ha, hb, Real.sqrt_mul hr,
    mul_add] using h
end C1.Tie
