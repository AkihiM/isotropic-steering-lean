import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The scalar integration estimate in §6

The proof is quantitative for d ≥ 2. We compare the whole integrand with
a translated two-sided exponential. All powers of the distance from log d
are absorbed into an explicit constant. This avoids splitting at (log d)/2.
-/

noncomputable section
open Real MeasureTheory Set Filter
namespace C1.ErrorIntegral

def m (d : ℕ) (x : ℝ) : ℝ := d * exp (-x)
def delta (d : ℕ) (x : ℝ) : ℝ :=
  (log d)⁻¹ + (1 + x)⁻¹ + (1 + log d + x) ^ 20 * ((√(d : ℝ))⁻¹ + exp (-x / 100))

def integrand (c : ℝ) (k j d : ℕ) (x : ℝ) : ℝ :=
  m d x * (1 + m d x)^k * exp (-c * m d x) * (1 + |x - log d|)^j *
    (1 + (1 + x) / √(d : ℝ)) * delta d x

/-- An explicit bound on (1+t)^n exp(-a t) for t ≥ 0. -/
def cap (n : ℕ) (a : ℝ) : ℝ := (1 + ((n : ℝ) + 1) / a)^n

theorem cap_pos (n : ℕ) {a : ℝ} (ha : 0 < a) : 0 < cap n a := by
  unfold cap
  positivity

theorem poly_exp (n : ℕ) {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    (1 + t)^n * exp (-a*t) ≤ cap n a := by
  let b : ℝ := (n : ℝ) + 1
  have hb : 0 < b := by unfold b; positivity
  have h1 : 1 + t ≤ (1 + b / a) * exp (a * t / b) := by
    calc
      _ ≤ (1 + b / a) * (a * t / b + 1) := by
        have h : (b / a) * (a * t / b) = t := by field_simp
        linarith only [h, (div_nonneg (mul_nonneg ha.le ht) hb.le), div_nonneg hb.le ha.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity)
  calc
    _ ≤ ((1 + b / a) * exp (a * t / b))^n * exp (-a*t) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h1 n) (exp_pos _).le
    _ = cap n a * exp ((n : ℝ) * (a*t/b) + -a*t) := by
      rw [mul_pow, ← Real.exp_natCast_mul, mul_assoc, Real.exp_add]
      rfl
    _ ≤ cap n a := by
      apply mul_le_of_le_one_right (cap_pos n ha).le
      rw [Real.exp_le_one_iff]
      have he : (n : ℝ) * (a*t/b) ≤ b * (a*t/b) :=
        mul_le_mul_of_nonneg_right (by unfold b; linarith) (by positivity)
      rw [mul_div_cancel₀ _ hb.ne'] at he
      linarith

theorem kernel (k : ℕ) {c : ℝ} (hc : 0 < c) (t : ℝ) :
    exp (-t) * (1 + exp (-t))^k * exp (-c * exp (-t)) ≤
      cap (k+2) c * exp (-|t|) := by
  have ep := exp_pos (-t)
  have h := poly_exp (k+2) hc ep.le
  rw [pow_add] at h
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht, mul_comm (cap _ _), mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ h) ep.le
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
  · rw [abs_of_nonpos ht, exp_neg (-t)]
    apply (le_mul_inv_iff₀ ep).mpr
    refine le_trans ?_ h
    calc
      _ = (1 + exp (-t))^k * exp (-t)^2 * exp (-c * exp (-t)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ ep.le (by linarith) 2) (by positivity)) (exp_pos _).le



/-- Transfer any polynomial power with its exponential damping to the shifted variable. -/
theorem transfer (n : ℕ) {a z y s : ℝ}
    (ha : 0 < a) (hz : 0 ≤ z) (hs : 0 ≤ s) (hle : s ≤ 2 * (1 + z) * (1 + |y|)) :
    s ^ n * exp (-a * z) ≤ 2^n * cap n a * (1 + |y|)^n := by
  calc
    _ ≤ (2 * (1 + z) * (1 + |y|))^n * exp (-a * z) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hle n) (exp_pos _).le
    _ = 2^n * ((1 + z)^n * exp (-a*z)) * (1 + |y|)^n := by
      rw [mul_pow, mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (poly_exp n ha hz) (by positivity)) (by positivity)

lemma shift_left {x L : ℝ} (hx : 0 ≤ x) :
    1 + L + x ≤ 2 * (1 + x) * (1 + |x-L|) := by
  linarith only [neg_le_abs (x-L), abs_nonneg (x-L), mul_nonneg hx (abs_nonneg (x-L))]

lemma shift_right {x L : ℝ} (hL : 0 ≤ L) :
    1 + L + x ≤ 2 * (1 + L) * (1 + |x-L|) := by
  linarith only [le_abs_self (x-L), abs_nonneg (x-L), mul_nonneg hL (abs_nonneg (x-L))]

def deltaConst : ℝ := 3 + 2^21 * cap 21 (1/2) + 2^21 * cap 21 (1/100)

theorem deltaConst_pos : 0 < deltaConst := by
  unfold deltaConst
  have h2 := cap_pos 21 (show (0 : ℝ) < 1/2 by norm_num)
  have h100 := cap_pos 21 (show (0 : ℝ) < 1/100 by norm_num)
  positivity

lemma sqrt_decay {d : ℕ} (hd : 0 < d) :
    (√(d : ℝ))⁻¹ = exp (-(1/2 : ℝ) * log d) := by
  rw [neg_mul, exp_neg, show (1/2:ℝ) * log d = log d / 2 by ring, Real.exp_half,
    exp_log (Nat.cast_pos.mpr hd)]

theorem delta_bound {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    log d * delta d x ≤ deltaConst * (1 + |x - log d|)^21 := by
  have hL : 0 < log d := Real.log_pos (by exact_mod_cast show 1 < d by omega)
  have hs : 0 ≤ 1 + log d + x := by positivity
  have hlt : log d ≤ 1 + log d + x := by linarith
  have h1 : (1:ℝ) ≤ 1 + |x - log d| := by simp
  have h2 : 1 + |x - log d| ≤ (1 + |x - log d|)^21 := by
    simpa only [pow_one] using pow_le_pow_right₀ h1 (show (1:ℕ) ≤ 21 by decide)
  have h3 : log d * (1 + x)⁻¹ ≤ 2 * (1 + |x - log d|) := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity : 0 < 1 + x)]
    linarith only [hlt, shift_left (L := log d) hx]
  have h4 : log d * (1 + log d + x)^20 ≤ (1 + log d + x)^21 := by
    rw [pow_succ _ 20, mul_comm]
    exact mul_le_mul_of_nonneg_left hlt (pow_nonneg hs _)
  have a := transfer 21 (by norm_num : (0 : ℝ) < 1/2) hL.le hs (shift_right hL.le)
  have b := transfer 21 (by norm_num : (0 : ℝ) < 1/100) hx hs (shift_left hx)
  have a' := (mul_le_mul_of_nonneg_right h4 (exp_pos _).le).trans a
  have b' := (mul_le_mul_of_nonneg_right h4 (exp_pos _).le).trans b
  rw [delta, deltaConst, sqrt_decay (by omega : 0 < d), show -x/100 = -(1/100 : ℝ)*x by ring,
    mul_add, mul_add, mul_inv_cancel₀ hL.ne']
  have hsmall {u v w : ℝ} (h1 : 1 ≤ u) (h2 : u ≤ v) (h3 : w ≤ 2 * u) :
      1 + w ≤ 3 * v := by linarith
  rw [← mul_assoc (log d) ((1 + log d + x) ^ 20), mul_add _ (exp _) (exp _),
    add_mul (3 + _), add_mul 3, ← add_assoc (1 + log d * (1 + x)⁻¹)]
  exact add_le_add (add_le_add (hsmall h1 h2 h3) a') b'

theorem scale_bound {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    1 + (1 + x) / √(d : ℝ) ≤ (1 + 2 * cap 1 (1/2)) * (1 + |x - log d|) := by
  have hL : 0 < log d := Real.log_pos (by exact_mod_cast show 1 < d by omega)
  have hs : 0 ≤ 1 + log d + x := by positivity
  have a := transfer 1 (by norm_num : (0 : ℝ) < 1/2) hL.le hs (shift_right hL.le)
  simp only [pow_one] at a
  rw [div_eq_mul_inv (1 + x), sqrt_decay (by omega : 0 < d)]
  have ha := (mul_le_mul_of_nonneg_right (show 1+x ≤ 1 + log d + x by linarith)
    (exp_pos _).le).trans a
  linarith only [ha, abs_nonneg (x - log d)]

def tail (t : ℝ) := exp (-(1/2 : ℝ) * |t|)

theorem tail_int : Integrable tail ∧ (∫ t, tail t) = 4 := by
  have h1 : EqOn (fun t => exp ((1/2 : ℝ) * t)) tail (Iic 0) := by
    intro t ht
    simp only [tail, abs_of_nonpos (mem_Iic.mp ht), neg_mul_neg]
  have h2 : EqOn (fun t => exp (-(1/2 : ℝ) * t)) tail (Ioi 0) := by
    intro t ht
    simp only [tail, abs_of_pos (mem_Ioi.mp ht)]
  have hl := (integrableOn_exp_mul_Iic (by norm_num : 0 < (1/2:ℝ)) 0).congr_fun h1 measurableSet_Iic
  have hr := (integrableOn_exp_mul_Ioi (by norm_num : -(1/2:ℝ) < 0) 0).congr_fun h2 measurableSet_Ioi
  constructor
  · simpa only [Iic_union_Ioi, integrableOn_univ] using integrableOn_union.mpr ⟨hl, hr⟩
  · rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0:ℝ)),
      setIntegral_union (Set.disjoint_left.mpr (fun _ h1 h2 => (not_lt.mpr (mem_Iic.mp h1)) (mem_Ioi.mp h2))) measurableSet_Ioi hl hr,
      ← setIntegral_congr_fun measurableSet_Iic h1, ← setIntegral_congr_fun measurableSet_Ioi h2,
      integral_exp_mul_Iic (by norm_num : 0 < (1/2:ℝ)),
      integral_exp_mul_Ioi (by norm_num : -(1/2:ℝ) < 0)]
    norm_num

/-- The coefficient in the pointwise bound, hence a quarter of our final constant. -/
def coeff (c : ℝ) (k j : ℕ) : ℝ :=
  cap (k+2) c * (1 + 2 * cap 1 (1/2)) * deltaConst * cap (j+22) (1/2)

theorem coeff_pos {c : ℝ} (hc : 0 < c) (k j : ℕ) : 0 < coeff c k j := by
  unfold coeff
  have h1 := cap_pos (k+2) hc
  have h2 := cap_pos 1 (by norm_num : 0 < (1/2 : ℝ))
  have h3 := cap_pos (j+22) (by norm_num : 0 < (1/2 : ℝ))
  have h4 := deltaConst_pos
  positivity

lemma delta_nonneg {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ delta d x := by
  have hL : 0 < log d := Real.log_pos (by exact_mod_cast show 1 < d by omega)
  unfold delta
  positivity

theorem integrand_nonneg (c : ℝ) (k j : ℕ) {d : ℕ} (hd : 2 ≤ d)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ integrand c k j d x := by
  have hδ := delta_nonneg hd hx
  unfold integrand m
  positivity

lemma poly_tail (n : ℕ) (t : ℝ) :
    exp (-|t|) * (1 + |t|)^n ≤ cap n (1/2) * tail t := by
  have h := poly_exp n (by norm_num : 0 < (1/2 : ℝ)) (abs_nonneg t)
  calc
    _ = (1 + |t|)^n * exp (-(1/2 : ℝ)*|t|) * tail t := by
      rw [tail, mul_assoc, ← exp_add, show -(1/2 : ℝ)*|t| + -(1/2 : ℝ)*|t| = -|t| by ring, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right h (exp_pos _).le

theorem majorant {c : ℝ} (hc : 0 < c) (k j : ℕ) {d : ℕ} (hd : 2 ≤ d)
    {x : ℝ} (hx : 0 ≤ x) :
    integrand c k j d x ≤ coeff c k j / log d * tail (x - log d) := by
  have hL : 0 < log d := Real.log_pos (by exact_mod_cast show 1 < d by omega)
  have hδ := delta_nonneg hd hx
  have hm : exp (-(x - log d)) = m d x := by
    rw [neg_sub, sub_eq_add_neg, exp_add, exp_log (by exact_mod_cast show 0 < d by omega)]
    rfl
  have h := kernel k hc (x - log d)
  rw [hm] at h
  have hscale := scale_bound hd hx
  have hδ' := delta_bound hd hx
  have a := cap_pos (k+2) hc
  have b := cap_pos 1 (by norm_num : 0 < (1/2 : ℝ))
  have hc' := deltaConst_pos
  let K := cap (k+2) c * (1 + 2 * cap 1 (1/2)) * deltaConst
  let z := x - log d
  have hK : 0 ≤ K := by unfold K; positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hL]
  calc
    _ = (m d x * (1 + m d x)^k * exp (-c * m d x)) * (1 + |x - log d|)^j *
         (1 + (1 + x) / √(d : ℝ)) * (log d * delta d x) := by unfold integrand; ring
    _ ≤ (cap (k+2) c * exp (-|z|)) * (1 + |z|)^j *
         ((1 + 2 * cap 1 (1/2)) * (1 + |z|)) * (deltaConst * (1 + |z|)^21) := by
      apply mul_le_mul _ hδ' (by positivity) (by positivity)
      apply mul_le_mul _ hscale (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right h (by positivity)
    _ = K * (exp (-|z|) * (1 + |z|)^(j+22)) := by
      unfold K
      rw [pow_add, pow_succ _ 21]
      ac_rfl
    _ ≤ K * (cap (j+22) (1/2) * tail z) :=
      mul_le_mul_of_nonneg_left (poly_tail _ _) hK
    _ = _ := (mul_assoc _ _ _).symm

lemma integrand_measurable (c : ℝ) (k j d : ℕ) : Measurable (integrand c k j d) := by
  unfold integrand m delta
  fun_prop

/-- Equation (int) of §6. The proof gives a single constant and the threshold d ≥ 2. -/
theorem estimate {c : ℝ} (hc : 0 < c) (k j : ℕ) {d : ℕ} (hd : 2 ≤ d) :
    IntegrableOn (integrand c k j d) (Ioi 0) ∧
     (∫ x in Ioi 0, integrand c k j d x) ≤ (4 * coeff c k j) / log d := by
  have hL : 0 < log d := Real.log_pos (by exact_mod_cast show 1 < d by omega)
  have hp := coeff_pos hc k j
  let g := fun x : ℝ => coeff c k j / log d * tail (x - log d)
  have hg : Integrable g := (tail_int.1.comp_sub_right (log d)).const_mul _
  have hg' : IntegrableOn g (Ioi 0) := hg.integrableOn
  have hb : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), integrand c k j d x ≤ g x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact majorant hc k j hd (mem_Ioi.mp hx).le
  have hi : IntegrableOn (integrand c k j d) (Ioi 0) := by
    apply Integrable.mono' hg' (integrand_measurable c k j d).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hb] with x hx hh
    rw [Real.norm_eq_abs, abs_of_nonneg (integrand_nonneg _ _ _ hd (mem_Ioi.mp hx).le)]
    exact hh
  refine ⟨hi, (integral_mono_ae hi hg' hb).trans ?_⟩
  calc
    _ ≤ ∫ x, g x := setIntegral_le_integral hg (ae_of_all _ fun x =>
      mul_nonneg (div_nonneg hp.le hL.le) (exp_pos _).le)
    _ = _ := by
      unfold g
      rw [integral_const_mul, integral_sub_right_eq_self tail, tail_int.2]
      ring

theorem eventually_estimate {c : ℝ} (hc : 0 < c) (k j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop, IntegrableOn (integrand c k j d) (Ioi 0) ∧
      (∫ x in Ioi 0, integrand c k j d x) ≤ C / log d :=
  ⟨4 * coeff c k j, mul_pos (by norm_num) (coeff_pos hc k j),
    (eventually_ge_atTop 2).mono fun _ hd => estimate hc k j hd⟩
end C1.ErrorIntegral
