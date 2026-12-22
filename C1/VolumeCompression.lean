import C1.VolumeConditioning
import Mathlib.Tactic.Linarith

/-!
# Compression of the frame defect (§6)

Retain unnormalised overlaps in the double sum. The product of the two
new weights cancels both denominators in the squared overlap. Thus the
formula is total even at zero projected columns.
-/
noncomputable section
open Finset Matrix
open scoped ComplexConjugate ComplexOrder
namespace C1.Volume

variable {d n : ℕ}
variable (v : Fin n → Fin d → ℂ) (w : Fin n → ℝ)

def overlap (j k : Fin n) := ‖star (v j) ⬝ᵥ v k‖ ^ 2
def cut (L x : ℝ) := x * min 1 (L * (1 - x))
def rowDefect (L : ℝ) (j : Fin n) := ∑ k, w k * cut L (overlap v j k)
def totalDefect (L : ℝ) := ∑ j, w j * rowDefect v w L j
def residual (i j : Fin n) := v j - (star (v i) ⬝ᵥ v j) • v i
def square (i j k : Fin n) := ‖star (residual v i j) ⬝ᵥ v k‖ ^ 2
def compressed (L : ℝ) (i j k : Fin n) : ℝ :=
  square v i j k * min 1 (L * (1 - square v i j k / ((1 - overlap v i j) * (1 - overlap v i k))))

variable (hw : ∀ i, 0 < w i)
variable (hu : ∀ i, ∑ a, ‖v i a‖ ^ 2 = 1)
variable (ht : ∑ i, (w i : ℂ) • Matrix.vecMulVec (v i) (star (v i)) =
  (1 : Matrix (Fin d) (Fin d) ℂ))

theorem overlap_symm (j k : Fin n) : overlap v j k = overlap v k j := by
  rw [overlap, overlap, star_dotProduct (v j), Complex.star_def, Complex.norm_conj]

theorem residual_dot (i j k : Fin n) :
    star (residual v i j) ⬝ᵥ v k =
      star (v j) ⬝ᵥ v k - (star (v j) ⬝ᵥ v i) * (star (v i) ⬝ᵥ v k) := by
  rw [residual, star_sub, sub_dotProduct, star_smul, smul_dotProduct, smul_eq_mul,
    ← star_dotProduct]

theorem square_symm (i j k : Fin n) : square v i j k = square v i k j := by
  have e : star (residual v i j) ⬝ᵥ v k = conj (star (residual v i k) ⬝ᵥ v j) := by
    rw [residual_dot, residual_dot, map_sub, map_mul, ← Complex.star_def, ← star_dotProduct,
      ← star_dotProduct, ← star_dotProduct, mul_comm]
  rw [square, square, e, Complex.norm_conj]

include hu in
theorem residual_len (i j : Fin n) : len (residual v i j) ^ 2 = 1 - overlap v i j := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, ← dot_len, residual, star_sub, star_smul, dotProduct_sub,
    sub_dotProduct, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_dotProduct,
    dotProduct_smul, unit_dot v hu i, unit_dot v hu j, star_dotProduct (v j) (v i),
    overlap, Complex.ofReal_sub, Complex.ofReal_one, ← Complex.normSq_eq_norm_sq,
    ← Complex.mul_conj]
  simp only [Complex.star_def, smul_eq_mul]
  ring

include hu in
theorem overlap_le (i j : Fin n) : overlap v i j ≤ 1 :=
  sub_nonneg.mp ((residual_len v hu i j) ▸ sq_nonneg (len (residual v i j)))

include ht in
theorem tight_sum (x : Fin d → ℂ) :
    (∑ k, w k * ‖star x ⬝ᵥ v k‖ ^ 2) = len x ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, ← dot_len, Complex.ofReal_sum]
  have h : star x ⬝ᵥ x = star x ⬝ᵥ
      ((∑ i, (w i : ℂ) • vecMulVec (v i) (star (v i))) *ᵥ x) := by rw [ht, one_mulVec]
  rw [h, sum_mulVec, dotProduct_sum]
  refine sum_congr rfl fun i _ => ?_
  have hv : vecMulVec (v i) (star (v i)) *ᵥ x = (star (v i) ⬝ᵥ x) • v i := by
    rw [vecMulVec_mulVec]
    funext a
    exact mul_comm _ _
  rw [Matrix.smul_mulVec, hv, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
    star_dotProduct (v i) x, Complex.star_def, mul_comm (conj _)]

include hu ht in
theorem square_row (i j : Fin n) :
    (∑ k, w k * square v i j k) = 1 - overlap v i j :=
  (tight_sum v w ht _).trans (residual_len v hu i j)

include hu ht in
theorem overlap_row (i : Fin n) :
    (∑ j, w j * overlap v i j) = 1 :=
  (tight_sum v w ht _).trans ((len_sq _).trans (hu i))

include hu in
theorem square_bounds (i j k : Fin n) :
    square v i j k ≤ 2 * (overlap v j k + overlap v i j * overlap v i k) ∧
    (1 - overlap v i j) * (1 - overlap v i k) - square v i j k ≤ 1 - overlap v j k := by
  rw [overlap_symm v i j]
  simp only [square, residual_dot, overlap]
  let a := star (v j) ⬝ᵥ v k
  let b := star (v j) ⬝ᵥ v i
  let c := star (v i) ⬝ᵥ v k
  have hp : ‖a‖ ≤ 1 := by
    have h : ‖a‖ ^ 2 ≤ 1 := overlap_le v hu j k
    nlinarith
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a (b * c)) 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le a (b * c)) 2
  rw [sq_abs] at h2
  rw [norm_mul] at h1 h2
  constructor
  · nlinarith only [h1, sq_nonneg (‖a‖ - ‖b‖ * ‖c‖)]
  · have h3 := mul_le_mul_of_nonneg_right hp (mul_nonneg (norm_nonneg b) (norm_nonneg c))
    nlinarith only [h2, h3, sq_nonneg (‖b‖ - ‖c‖)]

private theorem cut_ge {L x : ℝ} (hL : 1 ≤ L) (hx : 0 ≤ x) (hu : x ≤ 1) :
    x * (1 - x) ≤ cut L x :=
  mul_le_mul_of_nonneg_left
    (le_min (sub_le_self _ hx) (le_mul_of_one_le_left (sub_nonneg.mpr hu) hL)) hx

private theorem small_bound {x y z b L : ℝ} (hL : 1 ≤ L)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hb : 0 ≤ b)
    (hix : x ≤ 1/4) (hiy : y ≤ 1/4) (hiz : z ≤ 1)
    (h1 : b ≤ 2 * (z + x * y)) (h2 : (1 - x) * (1 - y) - b ≤ 1 - z) :
    b * min 1 (L * (1 - b / ((1-x)*(1-y)))) ≤ 4 * cut L z + 4 * cut L x * y := by
  have ha : 1/2 ≤ (1-x) * (1-y) := by nlinarith [mul_nonneg hx hy]
  have hpos : 0 < (1-x) * (1-y) := by linarith
  have h3 : 1 - b / ((1-x) * (1-y)) ≤ 2 * (1-z) := by
    rw [one_sub_div hpos.ne', div_le_iff₀ hpos]
    nlinarith only [h2, mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hiz)]
  let f := min 1 (L * (1 - b / ((1-x) * (1-y))))
  let g := min 1 (L * (1-z))
  have hf : f ≤ 1 := min_le_left _ _
  have hg : f ≤ 2 * g := by
    rcases le_total 1 (L * (1-z)) with h | h
    · rw [show g = 1 from min_eq_left h]
      linarith
    · rw [show g = _ from min_eq_right h]
      exact (min_le_right _ _).trans (by nlinarith [mul_le_mul_of_nonneg_left h3 (show 0 ≤ L by linarith)])
  have h4 : x ≤ 2 * cut L x := by
    nlinarith only [cut_ge hL hx (by linarith), mul_le_mul_of_nonneg_left hix hx, hx]
  by_cases h : 0 ≤ f
  · calc
      b * f ≤ 2 * (z + x*y) * f := mul_le_mul_of_nonneg_right h1 h
      _ ≤ 4 * cut L z + 4 * cut L x * y := by
        change _ ≤ 4 * (z * g) + _
        nlinarith only [mul_le_mul_of_nonneg_left hg hz, mul_le_mul_of_nonneg_left hf (mul_nonneg hx hy), mul_le_mul_of_nonneg_right h4 hy]
  · refine (mul_nonpos_of_nonneg_of_nonpos hb (le_of_not_ge h)).trans ?_
    exact add_nonneg
      (mul_nonneg (by norm_num) ((mul_nonneg hz (sub_nonneg.mpr hiz)).trans (cut_ge hL hz hiz)))
      (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hy)

include hu in
theorem singleton_projected (i j : Fin n) : projected v {i} j = residual v i j := by
  have h : gram v {i} = 1 := by
    ext a b
    have hab := Subsingleton.elim a b
    subst b
    rw [Matrix.one_apply_eq]
    exact unit_dot v hu _
  have e : columns v {i} * (columns v {i})ᴴ = vecMulVec (v i) (star (v i)) := by
    ext a b
    simp [Matrix.mul_apply, columns, Matrix.vecMulVec_apply]
  rw [projected, Q, h, inv_one, Matrix.mul_one, e, Matrix.sub_mulVec,
    Matrix.one_mulVec, vecMulVec_mulVec, residual]
  congr 1
  funext a
  exact mul_comm _ _

include hu in
private theorem residual_orthogonal (i j : Fin n) :
    star (residual v i j) ⬝ᵥ v i = 0 := by
  rw [residual_dot, unit_dot v hu, mul_one, sub_self]

include hu in
private theorem normalized_overlap (i j k : Fin n) :
    overlap (fun l => normalized (residual v i l)) j k =
    square v i j k / ((1 - overlap v i j) * (1 - overlap v i k)) := by
  have hd : star (residual v i j) ⬝ᵥ residual v i k = star (residual v i j) ⬝ᵥ v k := by
    conv_lhs => rhs; unfold residual
    rw [dotProduct_sub, dotProduct_smul, residual_orthogonal v hu,
      smul_zero, sub_zero]
  rw [overlap, normalized, normalized, star_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, hd, norm_mul, norm_mul, norm_star, norm_inv, norm_inv,
    Complex.norm_real, Complex.norm_real, mul_pow, mul_pow, inv_pow, inv_pow,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, residual_len v hu,
    residual_len v hu, square, div_eq_mul_inv, mul_inv]
  ring

include hu in
theorem weighted_square (i j k : Fin n) :
    square v i j k = (1 - overlap v i j) * (1 - overlap v i k) *
      overlap (fun l => normalized (residual v i l)) j k := by
  have hd : star (residual v i j) ⬝ᵥ residual v i k = star (residual v i j) ⬝ᵥ v k := by
    conv_lhs => rhs; unfold residual
    rw [dotProduct_sub, dotProduct_smul, residual_orthogonal v hu,
      smul_zero, sub_zero]
  rw [square, ← hd]
  conv_lhs => arg 1; arg 1; lhs; arg 1; rw [← reconstruct (residual v i j)]
  conv_lhs => arg 1; arg 1; rhs; rw [← reconstruct (residual v i k)]
  rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, norm_mul,
    norm_mul, norm_star, Complex.norm_real, Complex.norm_real, mul_pow, mul_pow,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, residual_len v hu,
    residual_len v hu, mul_assoc]
  rfl

include hu in
theorem compressed_eq (L : ℝ) (i j k : Fin n) :
    compressed v L i j k =
      (1 - overlap v i j) * (1 - overlap v i k) *
      cut L (overlap (fun l => normalized (residual v i l)) j k) := by
  rw [compressed, ← normalized_overlap v hu, weighted_square v hu, cut, mul_assoc]

include hu in
theorem cut_nonneg {L : ℝ} (hL : 1 ≤ L) (j k : Fin n) :
    0 ≤ cut L (overlap v j k) :=
  (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (overlap_le v hu j k))).trans
    (cut_ge hL (sq_nonneg _) (overlap_le v hu j k))

include hu in
theorem pointwise {L : ℝ} (hL : 1 ≤ L) (i j k : Fin n) :
    compressed v L i j k ≤
      4 * cut L (overlap v j k) + 4 * cut L (overlap v i j) * overlap v i k +
      4 * overlap v i j * square v i j k + 4 * overlap v i k * square v i k j := by
  rw [square_symm v i k j]
  have sx : 0 ≤ overlap v i j := sq_nonneg _
  have sy : 0 ≤ overlap v i k := sq_nonneg _
  have sb : 0 ≤ square v i j k := sq_nonneg _
  have hz := cut_nonneg v hu hL j k
  have hx := cut_nonneg v hu hL i j
  have hs := mul_nonneg hx sy
  have sxb := mul_nonneg sx sb
  have syb := mul_nonneg sy sb
  have hc : compressed v L i j k ≤ square v i j k :=
    mul_le_of_le_one_right sb (min_le_left _ _)
  rcases le_total (1/4) (overlap v i j) with h | h
  · linarith only [hc, hz, hs, syb, mul_le_mul_of_nonneg_right h sb]
  rcases le_total (1/4) (overlap v i k) with g | g
  · linarith only [hc, hz, hs, sxb, mul_le_mul_of_nonneg_right g sb]
  obtain ⟨h₁,h₂⟩ := square_bounds v hu i j k
  have hp : compressed v L i j k ≤
      4 * cut L (overlap v j k) + 4 * cut L (overlap v i j) * overlap v i k :=
    small_bound hL sx sy (sq_nonneg _) sb h g (overlap_le v hu j k) h₁ h₂
  linarith only [hp, sxb, syb]

private def avg₂ (f : Fin n → Fin n → ℝ) : ℝ :=
  ∑ j, w j * ∑ k, w k * f j k

private theorem avg₂_add (f g : Fin n → Fin n → ℝ) :
    avg₂ w (fun j k => f j k + g j k) = avg₂ w f + avg₂ w g := by
  simp only [avg₂, mul_add, sum_add_distrib]

private theorem avg₂_mul (c : ℝ) (f : Fin n → Fin n → ℝ) :
    avg₂ w (fun j k => c * f j k) = c * avg₂ w f := by
  simp only [avg₂, Finset.mul_sum]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

private theorem avg₂_swap (f : Fin n → Fin n → ℝ) :
    avg₂ w (fun j k => f k j) = avg₂ w f := by
  simp only [avg₂, Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

include hu ht in
private theorem avg₂_row (i : Fin n) (L : ℝ) :
    avg₂ w (fun j k => cut L (overlap v i j) * overlap v i k) =
    rowDefect v w L i := by
  refine sum_congr rfl fun j _ => ?_
  simp_rw [mul_left_comm (w _) (cut L _) (overlap v _ _)]
  rw [← Finset.mul_sum, overlap_row v w hu ht, mul_one]

include hw hu ht in
private theorem avg₂_square (i : Fin n) {L : ℝ} (hL : 1 ≤ L) :
    avg₂ w (fun j k => overlap v i j * square v i j k) ≤ rowDefect v w L i := by
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hw j).le
  simp_rw [mul_left_comm (w _) (overlap v _ _) (square v _ _ _)]
  rw [← Finset.mul_sum, square_row v w hu ht]
  exact cut_ge hL (sq_nonneg _) (overlap_le v hu _ _)

include hw hu ht in
/-- Unnormalised defect bound with fixed L. -/
theorem compress_raw {L : ℝ} (hL : 1 ≤ L) (i : Fin n) :
    (∑ j, w j * ∑ k, w k * compressed v L i j k) ≤
      4 * totalDefect v w L + 12 * rowDefect v w L i := by
  let a := fun j k => cut L (overlap v j k)
  let b := fun j k => cut L (overlap v i j) * overlap v i k
  let c := fun j k => overlap v i j * square v i j k
  have ha : avg₂ w a = totalDefect v w L := rfl
  have hb : avg₂ w b = rowDefect v w L i := avg₂_row v w hu ht i L
  have hc : avg₂ w c ≤ rowDefect v w L i := avg₂_square v w hw hu ht i hL
  calc
    _ ≤ avg₂ w (fun j k => 4 * a j k + 4 * b j k + 4 * c j k + 4 * c k j) := by
      refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left ?_ (hw k).le) (hw j).le
      simpa only [a, b, c, mul_assoc] using pointwise v hu hL i j k
    _ ≤ _ := by
      rw [avg₂_add w (fun j k => 4 * a j k + 4 * b j k + 4 * c j k) (fun j k => 4 * c k j),
        avg₂_add w (fun j k => 4 * a j k + 4 * b j k) (fun j k => 4 * c j k),
        avg₂_add w (fun j k => 4 * a j k) (fun j k => 4 * b j k),
        avg₂_mul w 4 a, avg₂_mul w 4 b, avg₂_mul w 4 c,
        avg₂_mul w 4 (fun j k => c k j), avg₂_swap w c, ha, hb]
      linarith

include hw hu ht in
theorem compress {L : ℝ} (hL : 1 ≤ L) (i : Fin n) :
    totalDefect (fun j => normalized (projected v {i} j))
        (fun j => w j * (1 - overlap v i j)) L ≤
      4 * totalDefect v w L + 12 * rowDefect v w L i := by
  refine le_trans (le_of_eq ?_) (compress_raw v w hw hu ht hL i)
  unfold totalDefect rowDefect
  simp only [Finset.mul_sum, compressed_eq v hu, singleton_projected v hu]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

end C1.Volume

