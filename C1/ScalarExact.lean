import C1.Main

/-! Lemma 4 with the reference dimension held fixed. In particular the bound
has no extra factor growing as x tends to infinity. -/
noncomputable section
open Real Filter
namespace C1
open ErrorIntegral

lemma delta_transfer {N d : ℕ} (hN : 2 ≤ N) (hl : N ≤ d) (hu : d ≤ N+2)
    {x : ℝ} (hx : 0 ≤ x) : delta N x ≤ 4 * delta d x := by
  have hp := delta_nonneg hN hx
  rcases show d = N ∨ d = N+1 ∨ d = N+2 by omega with rfl|rfl|rfl
  · linarith
  · linarith [delta_step hN hx]
  · linarith only [delta_step hN hx,delta_step (d := N+1) (by omega) hx]

theorem Frame.scalar_exact {N d n : ℕ} [NeZero n] (F : Frame N n)
    (hN : 2 ≤ N) (hL : 2 ≤ log N) (hl : N ≤ d) (hu : d ≤ N+2)
    (x : ℝ) (hx : 0 < x) :
    |(1 - F.tail x) - (1 - exp (-x)) ^ N| ≤
      (4 * (48 * exp (3*BL.kappa) * scalarConst)) * F.meanDefectAt (log d) *
        (m d x * (1+m d x)^2 * exp (-(BL.kappa/2)*m d x) * delta d x) := by
  have : NeZero N := ⟨by omega⟩
  have hc := (exp_pos (3*BL.kappa)).le
  have h := F.coupling_of_boundary hN hc (F.boundary_formula (by omega)) F.residual_small
  have he := F.interpolation_of_disk hN hL hc (F.disk_of_coupling hN hc h)
  rw [show 1 - F.tail x - (1 - exp (-x)) ^ N =
      -(F.tail x - (1 - (1 - exp (-x)) ^ N)) by ring,abs_neg]
  refine (F.sharp_of_interpolation hN hL (by positivity) he x hx).trans ?_
  have h₁ : (N:ℝ) ≤ d := by exact_mod_cast hl
  have h₂ : (d:ℝ) ≤ 2*N := by exact_mod_cast show d ≤ 2*N by omega
  have h₃ : m N x ≤ m d x := mul_le_mul_of_nonneg_right h₁ (exp_pos _).le
  have h₄ : m d x ≤ 2*m N x := by
    unfold m; rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h₂ (exp_pos _).le
  have h₅ : exp (-BL.kappa*m N x) ≤ exp (-(BL.kappa/2)*m d x) :=
    exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left h₄ BL.kappa_pos.le])
  have h₆ : F.D ≤ F.meanDefectAt (log d) :=
    F.defect_mono (log_le_log (by positivity) h₁)
  have hp : 0 ≤ m N x := by unfold m; positivity
  have hq := hp.trans h₃
  have ht := F.D_nonneg.trans h₆
  have hk := scalarConst_pos
  have hb := mul_le_mul h₃ (pow_le_pow_left₀ (by positivity : 0 ≤ 1 + m N x)
    (add_le_add le_rfl h₃) 2) (sq_nonneg _) hq
  exact (mul_le_mul (mul_le_mul_of_nonneg_left h₆ (by positivity))
    (mul_le_mul (mul_le_mul hb h₅ (exp_pos _).le (by positivity))
      (delta_transfer hN hl hu hx.le) (delta_nonneg hN hx.le) (by positivity))
    (by have := delta_nonneg hN hx.le; positivity) (by positivity)).trans_eq (by ring)

theorem scalar_lemma :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ d : ℕ in atTop,
      ∀ N, d-2 ≤ N → N ≤ d → ∀ (n : ℕ) [NeZero n] (F : Frame N n) (x : ℝ), 0 < x →
        |(1 - F.tail x) - (1 - exp (-x))^N| ≤ C * F.meanDefectAt (log d) *
          (m d x * (1+m d x)^2 * exp (-c*m d x) * delta d x) := by
  have := scalarConst_pos
  refine ⟨BL.kappa/2,4 * (48 * exp (3*BL.kappa) * scalarConst),half_pos BL.kappa_pos,
    by positivity,?_⟩
  obtain ⟨K,hK⟩ := eventually_atTop.mp log_large
  filter_upwards [eventually_ge_atTop (K+4)] with d hd N hl hu n hn F x hx
  exact F.scalar_exact (by omega) (hK _ (by omega)) hu (by omega) x hx

end C1
