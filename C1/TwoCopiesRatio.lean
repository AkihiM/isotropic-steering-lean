import C1.Statements
import Mathlib.NumberTheory.Harmonic.Bounds

/-! The quantitative growth of the two-copy violation ratio (§2). -/
noncomputable section
open Filter Real
namespace C1.TwoCopies

def fidelity (d : ℕ) : ℝ := threshold d + (1 - threshold d) / (d : ℝ)^2

def ratio (d : ℕ) : ℝ :=
  (d : ℝ)^2 * (1 + (d : ℝ)^2 * fidelity d ^ 2) /
    (((d : ℝ)^2 + 1) * H (d^2))

lemma H_eq_harmonic (d : ℕ) : H d = harmonic d := by
  rw [harmonic, Rat.cast_sum]
  simp only [Rat.cast_inv, Nat.cast_add, Nat.cast_one]
  exact (Finset.sum_range (fun i => ((i : ℝ) + 1)⁻¹)).symm

lemma H_pos {d : ℕ} (hd : 0 < d) : 0 < H d := by
  have : NeZero d := ⟨hd.ne'⟩
  unfold H
  exact Finset.sum_pos (fun _ _ => by positivity) Finset.univ_nonempty

lemma H_le (d : ℕ) : H d ≤ d := by
  calc
    _ ≤ ∑ _ : Fin d, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      exact inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg i.val))
    _ = _ := by simp

lemma H_bounds (d : ℕ) (hd : 0 < d) : log d ≤ H d ∧ H d ≤ 1 + log d := by
  rw [H_eq_harmonic]
  refine ⟨?_, harmonic_le_one_add_log _⟩
  exact (Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ d)).trans
    (log_add_one_le_harmonic d)

lemma scaled_fidelity (d : ℕ) (hd : 2 ≤ d) :
    d * fidelity d = H d - 1 + H d / d := by
  have h : (1 : ℝ) < d := by exact_mod_cast show 1 < d by omega
  have hz : (0 : ℝ) < d := by linarith
  have hp : 0 < (d : ℝ) - 1 := sub_pos.mpr h
  unfold fidelity threshold
  field_simp
  ring

private lemma elementary_ratio {x L q y : ℝ} (hL : 2 ≤ L) (hLq : L^2 ≤ q)
    (hx : L-1 ≤ x) (hx' : x ≤ L+1) (hy : 2*L ≤ y) (hy' : y ≤ 1+2*L) :
    |q * (1 + x^2) / ((q+1)*y) - L / 2| ≤ 3 := by
  have hq : 1 ≤ q := by nlinarith
  have hy0 : 0 < y := by linarith
  have hq0 : 0 < q := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hu : x^2 ≤ (L+1)^2 := by gcongr
  have hl : (L-1)^2 ≤ x^2 := by gcongr; linarith
  have h1 : (1+x^2) / y ≤ L / 2 + 2 := by
    rw [div_le_iff₀ hy0]
    nlinarith [mul_le_mul_of_nonneg_left hy (show 0 ≤ L / 2 + 2 by linarith)]
  have h2 : L / 2 - 2 ≤ (1+x^2) / y := by
    rw [le_div_iff₀ hy0]
    by_cases h : 0 ≤ L / 2 - 2
    · nlinarith [mul_le_mul_of_nonneg_left hy' h]
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hy0.le]
  have h3 : (1+x^2) / ((q+1)*y) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (show 4 ≤ y by linarith) hq0.le,
      sq_nonneg (L - 1)]
  have h4 : 0 ≤ (1+x^2) / ((q+1)*y) := by positivity
  have he : q * (1+x^2) / ((q+1)*y) = (1+x^2)/y - (1+x^2)/((q+1)*y) := by
    field_simp
    ring
  rw [he,abs_le]
  constructor <;> linarith

theorem ratio_error (d : ℕ) (hd : 2 ≤ d) (hL : 2 ≤ log d) :
    |ratio d - log d / 2| ≤ 3 := by
  have hd0 : 0 < d := by omega
  have hr : (0 : ℝ) < d := by positivity
  have hq := H_bounds (d^2) (by positivity)
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at hq
  obtain ⟨h,h'⟩ := H_bounds d hd0
  have hl : log d ≤ d := h.trans (H_le _)
  have hx0 := div_nonneg (H_pos hd0).le hr.le
  have hx1 := (div_le_one hr).mpr (H_le _)
  unfold ratio
  rw [← mul_pow]
  exact elementary_ratio hL (by gcongr)
    (by rw [scaled_fidelity _ hd]; linarith)
    (by rw [scaled_fidelity _ hd]; linarith) hq.1 hq.2

theorem ratio_asymptotics : ∀ᶠ d : ℕ in atTop, |ratio d - log d / 2| ≤ 3 := by
  filter_upwards [eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2)]
    with d hd hL using ratio_error d hd hL

theorem ratio_unbounded : Tendsto ratio atTop atTop := by
  rw [tendsto_atTop]
  intro b
  filter_upwards [ratio_asymptotics,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (2*(b+3)))]
    with d h hL
  change 2 * (b+3) ≤ log d at hL
  linarith [(abs_le.mp h).1]

end C1.TwoCopies
