import C1.Far
import C1.Scalar

/-! Truncated moments (§3) and cancellation of the mean and trace terms
at each radius (§7). The distributional input is stated using signed
integrals over arbitrary Borel sets of squared radii. -/
noncomputable section
open Matrix MeasureTheory Real Finset Set
namespace C1.Frame
open ErrorIntegral
variable {d n : ℕ} [NeZero n] (F : Frame d n) (B : Fin n → Mat d)

def onWin (i : Fin n) (f : Vec d → ℝ) (S : Sets n) (g : Vec d) :=
  if F.winner S g = i then f g else 0

lemma onWin_integrable (i : Fin n) {f : Vec d → ℝ}
    (hf : Integrable f (gaussian d)) (S : Sets n) :
    Integrable (F.onWin i f S) (gaussian d) := by
  have hs : MeasurableSet {g | F.winner S g = i} :=
    measurableSet_eq_fun (F.winner_measurable S) measurable_const
  refine (hf.indicator hs).congr (ae_of_all _ fun g => ?_)
  by_cases h : F.winner S g = i <;> simp [onWin, h]

lemma onWin_sum (f : Fin n → Vec d → ℝ) (hf : ∀ i, Integrable (f i) (gaussian d)) :
    ∑ i, F.sampleMean (F.onWin i (f i)) =
      F.sampleMean (fun S g => f (F.winner S g) g) := by
  rw [← F.sampleMean_sum (fun i => F.onWin i (f i)) (fun i => F.onWin_integrable i (hf i))]
  simp only [onWin, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The two winner estimates following Lemma 3. -/
def WinnerEstimate (C : ℝ) : Prop :=
  ∀ i, F.sampleMean (F.onWin i (fun _ => 1)) ≤ C * F.p i ∧
    (∀ S, Integrable (F.onWin i (fun g => quad (B i) g ^ 2) S) (gaussian d)) ∧
    F.sampleMean (F.onWin i (fun g => quad (B i) g ^ 2)) ≤ C * F.p i * F.size B i ^ 2

theorem truncated_estimate {C : ℝ} (h : F.WinnerEstimate B C) :
    F.sampleMean (F.trunc B) ≤ C * F.R B := by
  let f (i : Fin n) (g : Vec d) := min 1 (quad (B i) g ^ 2)
  have hf (i) : Integrable (f i) (gaussian d) := by
    have hm : AEMeasurable (f i) (gaussian d) :=
      aemeasurable_const.min ((integrable_quad (B i)).aemeasurable.pow_const 2)
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun g => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (sq_nonneg _))]
    exact min_le_left _ _
  change F.sampleMean (fun S g => f (F.winner S g) g) ≤ _
  rw [← F.onWin_sum f hf, R, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨hp,hi,hs⟩ := h i
  rcases le_total (F.size B i) 1 with he|he
  · refine le_trans (F.sampleMean_mono (F.onWin_integrable i (hf i)) hi ?_) ?_
    · intro S g
      unfold onWin
      split
      · exact min_le_right _ _
      · exact le_rfl
    · rw [min_eq_left he]
      exact hs.trans_eq (by ring)
  · refine le_trans (F.sampleMean_mono (F.onWin_integrable i (hf i))
      (F.onWin_integrable i (integrable_const (1:ℝ))) ?_) ?_
    · intro S g
      unfold onWin
      split
      · exact min_le_left _ _
      · exact le_rfl
    · rw [min_eq_right he, mul_one, ← mul_assoc]
      have hn : 0 ≤ F.sampleMean (F.onWin i (fun _ => 1)) := by
        unfold sampleMean
        apply sum_nonneg
        intro S _
        apply mul_nonneg (Volume.prob_nonneg _ _ F.pos S)
        exact integral_nonneg fun g => by unfold onWin; split <;> simp
      exact hp.trans (le_mul_of_one_le_right (hn.trans hp) he)

def leading (i : Fin n) (x : ℝ) :=
  let b := quad (B i) (F.v i)
  let t := tr (B i)
  (t + (x - 1) * b) * (1 - exp (-x)) ^ (d-1) -
    x * exp (-x) * (1 - exp (-x)) ^ (d-2) * (t - b)

omit [NeZero n] in
/-- The sum of the radius-wise reference terms vanishes identically. -/
lemma leading_cancel (hB : F.Centered B) (x : ℝ) :
    (∑ i, F.p i * F.leading B i x) = 0 := by
  have ht := congrArg tr hB.2.1
  rw [tr_sum, tr_zero] at ht
  simp only [tr_smul] at ht
  have h := hB.2.2
  let a := (1 - exp (-x)) ^ (d-1)
  let b := x * exp (-x) * (1 - exp (-x)) ^ (d-2)
  calc
    _ = (a-b) * (∑ i, F.p i * tr (B i)) +
        ((x-1)*a+b) * ∑ i, F.p i * quad (B i) (F.v i) := by
      rw [mul_sum, mul_sum, ← Finset.sum_add_distrib]
      apply sum_congr rfl
      intro i _
      dsimp only [leading, a, b]
      ring
    _ = 0 := by rw [ht, h]; ring

/-- The signed law of the winning perturbation, disaggregated by i. -/
def signedRadius (i : Fin n) (s : Set ℝ) : ℝ :=
  F.sampleMean (F.onWin i (fun g => s.indicator (fun _ => quad (B i) g) (F.X g i)))

def cost (i : Fin n) := F.p i * (F.size B i * (√(F.defect i) + √F.D))

/-- Input corresponding to the last displayed expansion in §7, averaged
over the phase and including the radial density pᵢ m(x). -/
def RadiusEstimate (c C : ℝ) : Prop :=
  ∀ i, ∃ f : ℝ → ℝ, IntegrableOn f (Ioi 0) ∧
    (∀ s : Set ℝ, MeasurableSet s → F.signedRadius B i s = ∫ x in s ∩ Ioi 0, f x) ∧
    ∀ x : ℝ, 0 < x →
      |f x - m d x * (F.p i * F.leading B i x)| ≤
        C * F.cost B i * integrand c 4 1 d x

private lemma sqrt_cost {u s : ℝ} (hu : 0 ≤ u) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    u * √s ≤ u * min u 1 + s := by
  rcases le_total u 1 with h|h
  · rw [min_eq_left h]
    nlinarith [sq_nonneg (u - √s), Real.sq_sqrt hs]
  · rw [min_eq_right h, mul_one]
    exact (mul_le_of_le_one_right hu (Real.sqrt_le_one.mpr hs')).trans (le_add_of_nonneg_right hs)

omit [NeZero n] in
theorem total_cost [NeZero d] : ∑ i, F.cost B i ≤ 2 * (F.D + F.R B) := by
  have h (i) : F.cost B i ≤ F.p i *
      (2 * (F.size B i * min (F.size B i) 1) + F.defect i + F.D) := by
    apply mul_le_mul_of_nonneg_left _ (F.p_pos i).le
    linarith only [sqrt_cost (F.size_nonneg B i) (F.defect_nonneg i) (F.defect_le_one i),
      sqrt_cost (F.size_nonneg B i) F.D_nonneg F.D_le_one]
  refine le_trans (sum_le_sum fun i _ => h i) (le_of_eq ?_)
  simp only [mul_add, mul_left_comm (F.p _) 2, sum_add_distrib, ← mul_sum, ← sum_mul,
    F.sum_p, one_mul]
  unfold D R
  ring

theorem radius_error (hd : 2 ≤ d) (hB : F.Centered B) {c C : ℝ} (hc : 0 < c)
    (hC : 0 ≤ C) (h : F.RadiusEstimate B c C) :
    |F.sampleMean (F.selectedY B)| ≤
      C * (2 * (F.D + F.R B)) * (4 * coeff c 4 1 / log d) := by
  have : NeZero d := ⟨by omega⟩
  choose f hi he hb using h
  have hz (i) : F.sampleMean (F.onWin i (quad (B i))) = ∫ x in Ioi 0, f i x := by
    simpa [signedRadius] using he i Set.univ MeasurableSet.univ
  have hs : F.sampleMean (F.selectedY B) = ∫ x in Ioi 0, ∑ i, f i x := by
    rw [integral_finsetSum _ (fun i _ => hi i)]
    simp_rw [← hz]
    exact (F.onWin_sum (fun i => quad (B i)) fun i => integrable_quad _).symm
  have hpt (x : ℝ) (hx : 0 < x) :
      |∑ i, f i x| ≤ C * (2 * (F.D + F.R B)) * integrand c 4 1 d x := by
    have hsum : (∑ i, f i x) =
        ∑ i, (f i x - m d x * (F.p i * F.leading B i x)) := by
      rw [sum_sub_distrib, ← mul_sum, F.leading_cancel B hB, mul_zero, sub_zero]
    rw [hsum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (sum_le_sum fun i _ => hb i x hx) ?_
    rw [← sum_mul, ← mul_sum]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (F.total_cost B) hC)
      (integrand_nonneg _ _ _ hd hx.le)
  have hmain : IntegrableOn (fun x => ∑ i, f i x) (Ioi 0) :=
    integrable_finsetSum _ fun i _ => hi i
  have hint := estimate hc 4 1 hd
  have hm := integral_mono_ae hmain.abs
    (hint.1.const_mul (C * (2 * (F.D + F.R B))))
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx; exact hpt x hx)
  rw [integral_const_mul] at hm
  rw [hs]
  exact abs_integral_le_integral_abs.trans (hm.trans (mul_le_mul_of_nonneg_left hint.2
    (mul_nonneg hC (mul_nonneg (by norm_num) (add_nonneg F.D_nonneg (F.R_nonneg B))))))

end C1.Frame
