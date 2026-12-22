import C1.PairTail

/-! Uniform summation over the possible third index using tightness
and the common-neighbour cutoff in the definition of allowed pairs. -/
noncomputable section
open Matrix Real MeasureTheory Finset Filter
open scoped Topology
namespace C1.Frame
open Tie WindowTail
variable {d n : ℕ} (F : Frame d n)

def tailError (L : ℝ) := L^8 * exp (1-L/32) + 32 * exp 1 / L

def exclusionBound (d : ℕ) (W : ℝ) := exp (1-W) + 2 * tailError (log d) + commonCutoff d

lemma exclusion_limit (W : ℝ) :
    Tendsto (fun d : ℕ => exclusionBound d W) atTop (𝓝 (exp (1-W))) := by
  have h₀ : Tendsto (fun d : ℕ => exp (8/(log d)^3 - 0)) atTop (𝓝 (exp (-0))) := by
    have hl := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have h : Tendsto (fun d : ℕ => 8/(log d)^3) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp hl)
    simpa only [sub_zero,neg_zero] using h.rexp
  have ht : Tendsto (fun d : ℕ => tailError (log d)) atTop (𝓝 0) := by
    have hh := (included_limit 0).sub h₀
    simp only [included,base,add_assoc,add_sub_cancel_left,sub_self] at hh
    exact hh
  have hc : Tendsto commonCutoff atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (show (0:ℝ) < 1/4 by norm_num)).comp tendsto_natCast_atTop_atTop
  simpa only [mul_zero,add_zero,exclusionBound] using
    (((ht.const_mul 2).const_add (exp (1-W))).add hc)

lemma tau_small (hL : 8 ≤ log d) :
    0 ≤ tau d ∧ tau d ≤ 1/4 ∧ 256 * tau d * log d ≤ 1 := by
  have hp : 0 < log d := by linarith
  unfold tau
  refine ⟨by positivity, ?_, ?_⟩
  · field_simp
    linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8) hL 4]
  · field_simp
    linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8) hL 3]

lemma strip_coord_le {L W : ℝ} (hL : 0 ≤ L) (hW : W+2 ≤ L)
    {a : ℂ} (ha : ‖a‖^2 ≤ L+W+2) : ‖a‖ ≤ 2 * √L := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hL]
  linarith

variable {i j k : Fin n} {W : ℝ} {a b : ℂ}

lemma pair_tiny (hL : 8 ≤ log d) (hW : 0 ≤ W) (hWL : W+2 ≤ log d)
    (h : F.correlation i j ≤ tau d) (hi : F.correlation i k ≤ tau d)
    (hj : F.correlation j k ≤ tau d)
    (ha : ‖a‖^2 ≤ log d+W+2) (hb : ‖b‖^2 ≤ log d+W+2) :
    F.pairVariance i j k * F.pairTail i j k a b W ≤ exp (1-(log d+W)) := by
  obtain ⟨ht,h₁,h₂⟩ := tau_small hL
  have hp : 0 ≤ log d := by linarith
  have he := F.pairMean_error ht h h₁ hj (strip_coord_le hp hWL ha) (strip_coord_le hp hWL hb)
  have hc : ‖star (F.v k) ⬝ᵥ F.v i‖ ≤ tau d := (F.correlation_symm k i).trans_le hi
  have hA : ‖F.pairMean i j k a b‖ ≤ 20 * tau d * √(log d) := by
    have hx := (norm_sub_norm_le _ _).trans he
    rw [norm_mul] at hx
    linarith only [hx,mul_le_mul (strip_coord_le hp hWL ha) hc (norm_nonneg _) (by positivity)]
  have hw : F.pairVariance i j k ≤ 1 :=
    (F.pairVariance_le (show F.correlation i j < 1 by linarith) k i (by simp)).trans
      (sub_le_self _ (F.ov_nonneg _ _))
  refine (mul_le_of_le_one_left (show 0 ≤ F.pairTail i j k a b W from measureReal_nonneg) hw).trans ?_
  rw [pairTail_eq]
  exact tail_tiny (by linarith) (by linarith) (by linarith) (mass_nonneg _) hw ht h₂ hA

lemma pair_single_large (hL : 8 ≤ log d) (hW : 0 ≤ W) (hWL : W+2 ≤ log d)
    (h : F.correlation i j ≤ tau d) (hi : tau d < F.correlation i k)
    (hj : F.correlation j k ≤ tau d)
    (ha : ‖a‖^2 ≤ log d+W+2) (hb : ‖b‖^2 ≤ log d+W+2) :
    F.pairVariance i j k * F.pairTail i j k a b W ≤ F.ov i k * tailError (log d) := by
  obtain ⟨ht,h₁,h₂⟩ := tau_small hL
  have hp : 0 < log d := by linarith
  have hc : ‖star (F.v k) ⬝ᵥ F.v i‖^2 = F.ov i k := F.ov_symm k i
  have hm : ‖a * (star (F.v k) ⬝ᵥ F.v i)‖^2 ≤ F.ov i k * (log d+W+2) := by
    rw [norm_mul,mul_pow,hc,mul_comm]
    exact mul_le_mul_of_nonneg_left ha (F.ov_nonneg _ _)
  have he := F.pairMean_error ht h h₁ hj (strip_coord_le hp.le hWL ha) (strip_coord_le hp.le hWL hb)
  have ht₀ : ‖a * (star (F.v k) ⬝ᵥ F.v i)‖ ≤ 2 * √(log d) :=
    strip_coord_le hp.le hWL (hm.trans (mul_le_of_le_one_left (by linarith) (F.ov_le_one _ _)))
  have ht₁ := perturbed_mean (by linarith : 1 ≤ log d) ht h₂ ht₀ hm he
  have hv := F.pairVariance_le (show F.correlation i j < 1 by linarith) k i (by simp)
  have hu : F.pairTail i j k a b W ≤ exp (1-log d*(1-F.ov i k)/16) := by
    rw [pairTail_eq]
    refine tail_offset hp.le (by linarith) (mass_nonneg _) hv (sub_le_self _ (F.ov_nonneg _ _)) ?_
    rwa [sub_sub_cancel]
  have ho := F.ov_nonneg i k
  have hq := F.ov_le_one i k
  unfold tailError
  by_cases hz : 1/2 ≤ F.ov i k
  · refine (mul_le_mul hv hu measureReal_nonneg (sub_nonneg.mpr hq)).trans ((weight_exp hp).trans ?_)
    have hh := mul_le_mul_of_nonneg_right hz (show 0 ≤ 32 * exp 1 / log d by positivity)
    rw [mul_add]
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    refine le_trans ?_ hh
    exact le_of_eq (by ring)
  have hl : 1 ≤ F.ov i k * log d ^ 8 := by
    have hh := pow_le_pow_left₀ ht hi.le 2
    rw [tau,inv_pow,← pow_mul,show 4*2 = 8 by rfl] at hh
    rw [mul_comm]
    exact (inv_le_iff_one_le_mul₀' (by positivity : 0 < log d ^ 8)).mp hh
  have ht₂ : exp (1-log d*(1-F.ov i k)/16) ≤ exp (1-log d/32) :=
    exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left (not_le.mp hz).le hp.le])
  refine (mul_le_of_le_one_left measureReal_nonneg (hv.trans (sub_le_self _ ho))).trans
    ((hu.trans ht₂).trans ?_)
  rw [mul_add,← mul_assoc]
  exact (le_mul_of_one_le_left (exp_pos _).le hl).trans (le_add_of_nonneg_right (by positivity))



lemma pair_tail_split (hL : 8 ≤ log d) (hW : 0 ≤ W) (hWL : W+2 ≤ log d)
    (h : F.correlation i j ≤ tau d)
    (ha : ‖a‖^2 ≤ log d+W+2) (hb : ‖b‖^2 ≤ log d+W+2) (k : Fin n) :
    F.pairVariance i j k * F.pairTail i j k a b W ≤ exp (1-(log d+W)) +
      (F.ov i k + F.ov j k) * tailError (log d) +
      F.largeFlag (tau d) i k * F.largeFlag (tau d) j k := by
  have ht := (tau_small hL).2.1
  have h' : F.correlation i j < 1 := by linarith
  have hL' : 0 < log d := by linarith
  have hp : 0 ≤ tailError (log d) := by unfold tailError; positivity
  have hp₁ := mul_nonneg (F.ov_nonneg i k) hp
  have hp₂ := mul_nonneg (F.ov_nonneg j k) hp
  have hp₃ := mul_nonneg (F.largeFlag_nn (tau d) i k) (F.largeFlag_nn (tau d) j k)
  have hp₄ := (exp_pos (1-(log d+W))).le
  rw [add_mul]
  rcases le_or_gt (F.correlation i k) (tau d) with hi|hi <;>
    rcases le_or_gt (F.correlation j k) (tau d) with hj|hj
  · refine (F.pair_tiny hL hW hWL h hi hj ha hb).trans ?_
    linarith only [hp₁,hp₂,hp₃]
  · have hx := F.pair_single_large hL hW hWL ((F.correlation_symm j i).trans_le h) hj hi hb ha
    have he : F.pairTail j i k b a W = F.pairTail i j k a b W := by
      simp only [pairTail,pairPinned,F.pairQ_symm j i,← F.pairShift_symm h' a b]
    rw [he,pairVariance,F.pairQ_symm j i] at hx
    unfold pairVariance
    linarith only [hx,hp₁,hp₃,hp₄]
  · refine (F.pair_single_large hL hW hWL h hi hj ha hb).trans ?_
    linarith only [hp₂,hp₃,hp₄]
  · have hv := (F.pairVariance_le h' k i (by simp)).trans (sub_le_self _ (F.ov_nonneg _ _))
    refine (mul_le_of_le_one_left measureReal_nonneg hv).trans
      ((measureReal_le_one).trans ?_)
    simp only [largeFlag,hi,hj,↓reduceIte,one_mul]
    linarith only [hp₁,hp₂,hp₄]

theorem pair_tail_sum [NeZero d] (hL : 8 ≤ log d) (hW : 0 ≤ W) (hWL : W+2 ≤ log d)
    (h : F.Allowed (tau d) (commonCutoff d) i j)
    (ha : ‖a‖^2 ≤ log d+W+2) (hb : ‖b‖^2 ≤ log d+W+2) :
    (∑ k, F.w k * (F.pairVariance i j k * F.pairTail i j k a b W)) ≤
      exclusionBound d W := by
  have he : (d:ℝ) * exp (1-(log d+W)) = exp (1-W) := by
    conv_lhs => lhs; rw [← exp_log (by exact_mod_cast NeZero.pos d : 0 < (d:ℝ))]
    rw [← exp_add]
    congr 1; ring
  refine (sum_le_sum (s := univ) fun k _ => mul_le_mul_of_nonneg_left
    (F.pair_tail_split hL hW hWL h.1 ha hb k) (F.pos k).le).trans ?_
  have hm (k : Fin n) : F.w k * ((F.ov i k + F.ov j k) * tailError (log d)) =
      (F.w k * F.ov i k + F.w k * F.ov j k) * tailError (log d) := by ring
  simp only [mul_add,hm,sum_add_distrib,← sum_mul, F.sum_w, F.ov_total,he]
  unfold exclusionBound
  have ht := h.2
  unfold commonWeight at ht
  linarith only [ht]
end C1.Frame
