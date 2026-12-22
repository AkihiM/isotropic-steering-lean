import C1.BLDisks
import C1.VolumeConditioning

/-! Projected disk tests. At radius x retain columns of squared length
at least x/(x+1). By tightness this loses at most (x+1) times the rank
of the removed subspace, which is harmless after multiplication by exp(-x). -/
noncomputable section
open Matrix MeasureTheory Real Finset
namespace C1.BL
open Volume
variable {d n : ℕ}

def keep (x : ℝ) (v : Fin n → Vec d) (w : Fin n → ℝ) (j : Fin n) :=
  if x ≤ (x+1)*mass (v j) then w j * mass (v j) else 0

lemma keep_nonneg (x : ℝ) (v : Fin n → Vec d) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (j) :
    0 ≤ keep x v w j := by
  unfold keep
  split
  · exact mul_nonneg (hw j) (mass_nonneg _)
  · exact le_rfl

lemma keep_upper (x : ℝ) (v : Fin n → Vec d) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (j) :
    keep x v w j ≤ w j * mass (v j) := by
  unfold keep
  split
  · exact le_rfl
  · exact mul_nonneg (hw j) (mass_nonneg _)

lemma keep_lower {x : ℝ} (hx : 0 ≤ x) (v : Fin n → Vec d) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, mass (v i) ≤ 1) :
    (∑ j, w j)*exp (-x) - (∑ j, w j * (1-mass (v j))) ≤ (∑ j, keep x v w j)*exp (-x) := by
  have he : (x+1)*exp (-x) ≤ 1 := by
    rw [exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)]
    exact add_one_le_exp x
  rw [sum_mul,sum_mul,← sum_sub_distrib]
  refine sum_le_sum fun j _ => ?_
  have h : w j - keep x v w j ≤ w j * (1-mass (v j)) * (x+1) := by
    unfold keep
    split
    · rw [← mul_one_sub]
      exact le_mul_of_one_le_right (mul_nonneg (hw j) (sub_nonneg.mpr (hu j))) (by linarith)
    · next hh =>
      rw [sub_zero,mul_assoc]
      exact le_mul_of_one_le_right (hw j) (by nlinarith)
  have ht := mul_le_mul_of_nonneg_right h (exp_pos (-x)).le
  rw [sub_mul,mul_assoc (w j * (1-mass (v j)))] at ht
  linarith only [ht,mul_le_of_le_one_right (mul_nonneg (hw j) (sub_nonneg.mpr (hu j))) he]

lemma scale_score (u : Vec d) (g : Vec d) :
    score u g = (len u : ℂ) * score (normalized u) g := by
  conv_lhs => rw [← reconstruct u]
  rw [score,star_smul,smul_dotProduct,smul_eq_mul,Complex.star_def,Complex.conj_ofReal]
  rfl

lemma scale_norm (u : Vec d) (z : ℂ) :
    ‖(len u : ℂ) * z‖^2 = mass u * ‖z‖^2 := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,len_sq]; rfl

lemma scale_shift (u : Vec d) (a : ℂ) (g : Vec d) {x : ℝ}
    (hx : x ≤ (x+1)*mass u) (hu : u ≠ 0)
    (hs : x+1 < ‖score (normalized u) g - (-(a/(len u : ℂ)))‖^2) :
    x < ‖score u g + a‖^2 := by
  have hm : 0 < mass u := lt_of_le_of_ne (mass_nonneg _) (Ne.symm (mt mass_eq_zero.mp hu))
  have hl : (len u : ℂ) ≠ 0 := by exact_mod_cast (sqrt_pos.mpr hm).ne'
  rw [scale_score,show (len u:ℂ) * score (normalized u) g + a =
    (len u:ℂ) * (score (normalized u) g - (-(a/(len u:ℂ)))) by
      rw [sub_neg_eq_add,mul_add,mul_div_cancel₀ _ hl],scale_norm]
  rw [mul_comm] at hx
  exact hx.trans_lt (mul_lt_mul_of_pos_left hs hm)

def kappa := exp (-3) / 4
lemma kappa_pos : 0 < kappa := by unfold kappa; positivity

theorem projected_disks (v : Fin n → Vec d) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hu : ∀ i, mass (v i) ≤ 1)
    (hb : ∀ g : Vec d, ∑ i, w i * ‖score (v i) g‖^2 ≤ mass g)
    (a : Fin n → ℂ) {x : ℝ} (hx : 0 ≤ x)
    {A : ℝ} (hA : 0 ≤ A) {f : Vec d → ℝ}
    (hf : ∀ g, f g ≤ A * exp (-(∑ i, if x < ‖score (v i) g + a i‖^2 then
      w i * mass (v i) else 0))) :
    (∫ g, f g ∂gaussian d) ≤ A * exp (kappa *
      ((∑ j, w j * (1-mass (v j))) - (∑ j, w j)*exp (-x))) := by
  let u (i) := normalized (v i)
  let w' := keep x v w
  let c (i) := -(a i / (len (v i):ℂ))
  have hv (i) (hi : w' i ≠ 0) : v i ≠ 0 := by
    intro h
    simp [w',keep,h,mass] at hi
  have hu' (i) (hi : w' i ≠ 0) : mass (u i) = 1 := unit_normalized _ (hv i hi)
  have hb' (g) : ∑ i, w' i * ‖score (u i) g‖^2 ≤ mass g := by
    refine le_trans (sum_le_sum fun i _ => ?_) (hb g)
    rw [scale_score (v i),scale_norm,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (keep_upper x v w hw i) (sq_nonneg _)
  have hf' (g) : f g ≤ A * exp (-(∑ i, if x+1 < ‖score (u i) g - c i‖^2 then w' i else 0)) := by
    refine (hf g).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (neg_le_neg (sum_le_sum fun i _ => ?_))) hA)
    have hn : 0 ≤ (if x < ‖score (v i) g + a i‖^2 then w i * mass (v i) else 0) := by
      split
      · exact mul_nonneg (hw i) (mass_nonneg _)
      · exact le_rfl
    split
    next hs =>
      by_cases hi : w' i = 0
      · exact hi.le.trans hn
      have hh : x ≤ (x+1)*mass (v i) := by
        by_contra he
        exact hi (ite_eq_right he)
      rw [ite_eq_left (scale_shift _ _ _ hh (hv i hi) hs)]
      exact keep_upper x v w hw i
    · exact hn
  refine (disks u w' (keep_nonneg x v w hw) hu' hb' c (fun _ ↦ x+1)
    (fun _ => by positivity) hA hf').trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hA)
  rw [← sum_mul,show -(x+1+2) = -x + -3 by ring,exp_add]
  have h := mul_le_mul_of_nonneg_right (keep_lower hx v w hw hu) kappa_pos.le
  unfold kappa at *
  unfold w'
  linarith only [h]

end C1.BL
