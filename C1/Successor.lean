import C1.RadiusTerms

/-! Changing the ambient dimension by one while keeping the reference
dimension in the error terms. -/
noncomputable section
open Real
namespace C1
open ErrorIntegral
variable {d n : ℕ}

lemma Frame.defect_mono [NeZero d] (F : Frame d n) {L R : ℝ} (hl : L ≤ R) :
    F.meanDefectAt L ≤ F.meanDefectAt R := by
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j _ => ?_) (F.p_pos i).le
  exact mul_le_mul_of_nonneg_left (min_le_min le_rfl
    (mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr (F.ov_le_one i j))))
    (mul_nonneg (F.pos j).le (F.ov_nonneg i j))

namespace ErrorIntegral

lemma m_step [NeZero d] (x : ℝ) :
    m d x ≤ m (d+1) x ∧ m (d+1) x ≤ 2*m d x := by
  have h : (1:ℝ) ≤ d := by exact_mod_cast NeZero.pos d
  unfold m; push_cast
  constructor <;> nlinarith [exp_pos (-x)]

lemma log_step (hd : 2 ≤ d) :
    log d ≤ log (d+1:ℕ) ∧ log (d+1:ℕ) ≤ 2*log d := by
  have h : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hp : (0:ℝ) < d := by linarith
  constructor
  · exact Real.log_le_log hp (by push_cast; linarith)
  · have he := Real.log_le_log (by positivity : (0:ℝ) < (↑(d+1:ℕ) : ℝ))
      (by push_cast; nlinarith : (↑(d+1:ℕ) : ℝ) ≤ (d:ℝ)^2)
    rwa [log_pow, Nat.cast_ofNat] at he

lemma root_step (hd : 2 ≤ d) : (√(d:ℝ))⁻¹ ≤ 2*(√(↑(d+1:ℕ) : ℝ))⁻¹ := by
  have h : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hp : (0:ℝ) < d := by linarith
  field_simp
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt hp.le]
  push_cast; linarith

lemma delta_step (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    delta d x ≤ 2 * delta (d+1) x := by
  have hl := Real.log_pos (by exact_mod_cast show 1 < d by omega : (1:ℝ) < d)
  obtain ⟨h1,h2⟩ := log_step hd
  have hs : (log d)⁻¹ ≤ 2*(log (d+1:ℕ))⁻¹ := by
    have hp := hl.trans_le h1
    field_simp
    linarith
  have hh := mul_le_mul (pow_le_pow_left₀ (by positivity : 0 ≤ 1+log d+x)
      (by linarith : 1+log d+x ≤ 1+log (d+1:ℕ)+x) 20)
    (by linarith [root_step hd,exp_pos (-x/100)] :
      (√(d:ℝ))⁻¹ + exp (-x/100) ≤ 2*((√(↑(d+1:ℕ) : ℝ))⁻¹ + exp (-x/100)))
    (by positivity) (by positivity)
  unfold delta
  linarith only [hs,hh,show 0 ≤ (1+x)⁻¹ by positivity]

lemma scale_step (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    1+(1+x)/√(d:ℝ) ≤ 2*(1+(1+x)/√(↑(d+1:ℕ) : ℝ)) := by
  simp only [div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_left (root_step hd) (show 0 ≤ 1+x by positivity)]

lemma core_step (hd : 2 ≤ d) {x c b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) (hh : 2*b ≤ c) :
    core c d x ≤ 4 * core b (d+1) x := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨hm,hm'⟩ := m_step (d := d) x
  have h0 : 0 ≤ m d x := by unfold m; positivity
  have h1 := h0.trans hm
  have he : exp (-c*m d x) ≤ exp (-b*m (d+1) x) := by
    apply exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right hh h0,mul_le_mul_of_nonneg_left hm' hb]
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + m d x)
    (add_le_add (le_refl 1) hm) 4
  refine (mul_le_mul (mul_le_mul (mul_le_mul h he (exp_pos _).le (by positivity))
    (scale_step hd hx) (by positivity) (by positivity)) (delta_step hd hx)
    (delta_nonneg hd hx) (by positivity)).trans_eq ?_
  unfold core; ring

lemma to_core (hd : 2 ≤ d) (c : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    integrand c 2 0 d x ≤ core c d x := by
  have hm : 0 ≤ m d x := by unfold m; positivity
  simp only [core,integrand,pow_zero,mul_one]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le) (by positivity)) (delta_nonneg hd hx)
  nlinarith only [hm,sq_nonneg (m d x),pow_nonneg hm 3,pow_nonneg hm 4]

end ErrorIntegral
end C1
