import C1.ErrorIntegralGeometry

/-!
# Single-disk changes in the residual comparison

Normalize the centered residual to variance one. A fixed complex shift moves
the disk boundary into a narrow annulus, whose probability is evaluated by
the one-dimensional complex Gaussian tail. The large projections only use
the trivial probability bound, before weighting by the inclusion factor.
-/
noncomputable section
open Real MeasureTheory Set
namespace C1.ErrorIntegral

/-- Disk membership differs with and without the shift. Here s is a variance. -/
def flip (x s : ℝ) (u : ℂ) : Set ℂ :=
  {z | ¬ (‖(√s : ℂ)*z‖^2 ≤ x ↔ ‖(√s : ℂ)*z + u‖^2 ≤ x)}

private lemma flip_annulus {x s a : ℝ} (hx : 0 < x) (ha : 0 ≤ a) (ha' : a ≤ 1/10)
    (hs : 1-a^2 ≤ s) (hs' : s ≤ 1) {u : ℂ} (hu : ‖u‖ ≤ 2*a*√x) :
    flip x s u ⊆ {z : ℂ | (1-4*a)*x < ‖z‖^2} \ {z : ℂ | (1+8*a)*x < ‖z‖^2} := by
  intro z hz
  let w := (√s : ℂ)*z
  have he : ‖w‖^2 = s*‖z‖^2 := by
    have hs0 : 0 ≤ s := by nlinarith
    rw [show w = _ from rfl, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      Real.sq_sqrt hs0]
  have hcmp : ‖w‖ ≤ √x ↔ ‖w‖^2 ≤ x := by
    rw [Real.le_sqrt (norm_nonneg _) hx.le]
  have hcmp' : ‖w + u‖ ≤ √x ↔ ‖w + u‖^2 ≤ x := by
    rw [Real.le_sqrt (norm_nonneg _) hx.le]
  change ¬ (‖w‖^2 ≤ x ↔ ‖w+u‖^2 ≤ x) at hz
  rw [← hcmp, ← hcmp'] at hz
  have hshift : |‖w‖ - ‖w+u‖| ≤ 2*a*√x := by
    have h := abs_norm_sub_norm_le w (w+u)
    rw [sub_add_cancel_left, norm_neg] at h
    exact h.trans hu
  obtain ⟨hl,hr⟩ := abs_le.mp hshift
  have hu0 : 0 ≤ 2*a*√x := by positivity
  have hb : (1-2*a)*√x < ‖w‖ ∧ ‖w‖ ≤ (1+2*a)*√x := by
    by_cases h : ‖w‖ ≤ √x
    · have hh := not_le.mp fun h' => hz (iff_of_true h h')
      constructor <;> linarith
    · have hh := of_not_not (fun h' => hz (iff_of_false h h'))
      constructor <;> linarith
  constructor
  · change (1-4*a)*x < ‖z‖^2
    have h1 : 0 ≤ (1-2*a)*√x :=
      mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    have h := pow_lt_pow_left₀ hb.1 h1 (by decide : (2:ℕ) ≠ 0)
    rw [mul_pow, Real.sq_sqrt hx.le, he] at h
    calc
      _ ≤ (1-2*a)^2*x := mul_le_mul_of_nonneg_right (by nlinarith) hx.le
      _ < s*‖z‖^2 := h
      _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _) hs'
  · change ¬ (1+8*a)*x < ‖z‖^2
    apply not_lt.mpr
    have hs0 : 0 < s := by nlinarith
    apply (mul_le_mul_iff_right₀ hs0).mp
    have h := pow_le_pow_left₀ (norm_nonneg _) hb.2 2
    rw [he, mul_pow, Real.sq_sqrt hx.le] at h
    have h1 : (1+2*a)^2 ≤ (1-a^2)*(1+8*a) := by
      nlinarith only [mul_le_mul_of_nonneg_right ha' (sq_nonneg a),
        mul_le_mul_of_nonneg_right ha' ha, ha]
    rw [← mul_assoc s (1+8*a)]
    exact h.trans (mul_le_mul_of_nonneg_right
      (h1.trans (mul_le_mul_of_nonneg_right hs (by positivity))) hx.le)

lemma annulus_probability {x a : ℝ} (hx : 0 < x) (ha : 0 ≤ a) (ha' : (1+x)*a ≤ 1/10) :
    gaussianLine.real ({z : ℂ | (1-4*a)*x < ‖z‖^2} \ {z : ℂ | (1+8*a)*x < ‖z‖^2}) ≤
      24 * (a*x * exp (-x)) := by
  have ht : a ≤ 1/10 := by nlinarith
  have hl : 0 ≤ (1-4*a)*x := mul_nonneg (by linarith) hx.le
  have hu : 0 ≤ (1+8*a)*x := by positivity
  have he : {z : ℂ | (1+8*a)*x < ‖z‖^2} ⊆ {z : ℂ | (1-4*a)*x < ‖z‖^2} :=
    fun _ h => lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith : 1-4*a ≤ 1+8*a) hx.le) h
  rw [measureReal_sdiff he (by measurability), measureReal_def, measureReal_def,
    gaussianLine_tail hl, gaussianLine_tail hu, ENNReal.toReal_ofReal (exp_pos _).le,
    ENNReal.toReal_ofReal (exp_pos _).le]
  have h1 : |4*a*x| ≤ 1 := by rw [abs_of_nonneg (by positivity : 0 ≤ 4*a*x)]; linarith
  have h2 : |-8*a*x| ≤ 1 := by
    rw [abs_of_nonpos (by nlinarith : -8*a*x ≤ 0)]; linarith
  have h3 := Real.abs_exp_sub_one_le h1
  have h4 := Real.abs_exp_sub_one_le h2
  rw [abs_of_nonneg (by positivity : 0 ≤ 4*a*x)] at h3
  rw [abs_of_nonpos (by nlinarith : -8*a*x ≤ 0)] at h4
  rw [show -((1-4*a)*x) = 4*a*x + -x by ring, show -((1+8*a)*x) = -8*a*x + -x by ring,
    exp_add, exp_add, ← sub_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp h3).2,(abs_le.mp h4).1])
    (exp_pos _).le

theorem flip_probability {x s a : ℝ} (hx : 0 < x) (ha : 0 ≤ a) (ha' : (1+x)*a ≤ 1/10)
    (hs : 1-a^2 ≤ s) (hs' : s ≤ 1) {u : ℂ} (hu : ‖u‖ ≤ 2*a*√x) :
    gaussianLine.real (flip x s u) ≤ 24 * (a*x * exp (-x)) :=
  (measureReal_mono (flip_annulus hx ha (by nlinarith) hs hs' hu)).trans
    (annulus_probability hx ha ha')
end C1.ErrorIntegral

namespace C1.Frame
open ErrorIntegral
variable {d n : ℕ} (F : Frame d n)

/-- Sum of the individual flip probabilities with the *conditional*
inclusion weights. No Gaussian independence across l is assumed. -/
def diskChanges (x : ℝ) (i j : Fin n) (s : Fin n → ℝ) (u : Fin n → ℂ) :=
  ∑ l, F.w l * ((1-(F.spanLength i j l)^2) * gaussianLine.real (flip x (s l) (u l)))

theorem disk_changes_bound (hd : 2 ≤ d) (hL : 2 ≤ log d) {x : ℝ} (hx : 0 < x)
    {i j : Fin n} (h : F.corr i j ≤ rho d x)
    {s : Fin n → ℝ} {u : Fin n → ℂ}
    (hs : ∀ l, 1-(F.spanLength i j l)^2 ≤ s l ∧ s l ≤ 1)
    (hu : ∀ l, ‖u l‖ ≤ 2*F.spanLength i j l*√x) :
    F.diskChanges x i j s u ≤ 48 * discrepancy d x (F.defect i + F.defect j) := by
  have hρ := (rho_range hd hx.le).2
  have hc : F.correlation i j ≤ 1/10 := by
    rw [F.corr_eq] at h
    exact h.trans ((le_mul_of_one_le_left (rho_range hd hx.le).1.le
      (by linarith : 1 ≤ 1+x)).trans hρ)
  refine le_trans (b := 24 * F.flipSum x i j) ?_ ?_
  · rw [diskChanges, flipSum, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [mul_left_comm (24:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (F.pos l).le
    have h1 := sub_nonneg.mpr (F.span_controls hc l).1
    split
    next ha =>
      exact (mul_le_of_le_one_left measureReal_nonneg
        (sub_le_self _ (sq_nonneg _))).trans (flip_probability hx (sqrt_nonneg _)
          ((mul_le_mul_of_nonneg_left ha (by positivity)).trans hρ) (hs l).1 (hs l).2 (hu l))
    next =>
      exact (mul_le_of_le_one_right h1 measureReal_le_one).trans
        (le_mul_of_one_le_left h1 (by norm_num))
  · refine (mul_le_mul_of_nonneg_left (F.flip_sum_bound hd hL hx h) (by norm_num :
      (0:ℝ) ≤ 24)).trans_eq ?_
    ring

variable [NeZero n]

/-- An earlier entry point for §6. Besides the interpolation identity
projected onto cos θ, only the cost of a conditional disk coupling and the
small-maximum bound are inputs. The variance and shift conditions refer to
one residual coordinate at a time. -/
def DiskInterpolationEstimate (c C : ℝ) : Prop :=
  ∀ x : ℝ, 0 < x →
    ∃ h : Fin n → Fin n → ℝ → ℝ → ℝ,
      |F.tail x - (1 - (1 - exp (-x)) ^ d)| ≤
        ∑ i, ∑ j, F.w i * F.w j * flux x (F.corr i j) (h i j) ∧
      ∀ i j,
        (∀ t ∈ Ioc (0:ℝ) 1, ∀ θ ∈ Ioc (-π) π, |h i j t θ| ≤ C * exp (-c * m d x)) ∧
        (F.corr i j ≤ rho d x → ∀ t ∈ Ioc (0:ℝ) 1, ∃ z : ℝ, ∀ θ ∈ Ioc (-π) π,
          ∃ (s : Fin n → ℝ) (u : Fin n → ℂ),
            (∀ l, 1-(F.spanLength i j l)^2 ≤ s l ∧ s l ≤ 1) ∧
            (∀ l, ‖u l‖ ≤ 2*F.spanLength i j l*√x) ∧
            |h i j t θ - z| ≤ C * exp (-c * m d x) * F.diskChanges x i j s u)

theorem interpolation_of_disk (hd : 2 ≤ d) (hL : 2 ≤ log d)
    {c C : ℝ} (hC : 0 ≤ C) (h : F.DiskInterpolationEstimate c C) :
    F.InterpolationEstimate c (48*C) := by
  intro x hx
  obtain ⟨f,he,hh⟩ := h x hx
  refine ⟨f, he, fun i j => ⟨?_,?_⟩⟩
  · intro t ht θ hθ
    exact ((hh i j).1 t ht θ hθ).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hC (by norm_num)) (exp_pos _).le)
  · intro hρ t ht
    obtain ⟨z,hz⟩ := (hh i j).2 hρ t ht
    refine ⟨z, fun θ hθ => ?_⟩
    obtain ⟨s, u, hs, hu, hu'⟩ := hz θ hθ
    refine (hu'.trans (mul_le_mul_of_nonneg_left
      (F.disk_changes_bound hd hL hx hρ hs hu) (by positivity))).trans_eq ?_
    ring

end C1.Frame
