import C1.ErrorIntegralScalar
import C1.PairProjection

/-!
# Summation of single-disk errors in the small correlation regime

The length used here is the actual orthogonal projection onto span(vᵢ,vⱼ).
No separate hypothesis about its size is imposed.
-/
noncomputable section
open Real MeasureTheory Set Matrix Finset
namespace C1
open ErrorIntegral
variable {d n : ℕ}

private lemma quad_transfer (P A : Mat d) (v : Vec d) :
    quad A (P *ᵥ v) = quad (Pᴴ * A * P) v := by
  rw [quad, quad, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

private lemma hs_outer_general (v : Vec d) : hs (proj v) = mass v := by
  have h : (∑ i, ∑ j, ‖proj v i j‖^2) = (mass v)^2 := by
    simp only [proj, vecMulVec_apply, Pi.star_apply, norm_mul, norm_star, mul_pow,
      ← Finset.mul_sum, ← Finset.sum_mul, mass, sq (∑ i, ‖v i‖ ^ 2)]
  rw [hs, h, Real.sqrt_sq (mass_nonneg _)]

namespace Frame
variable (F : Frame d n)

def spanLength (i j l : Fin n) : ℝ :=
  √(mass ((1 - F.pairQ i j) *ᵥ F.v l))

theorem span_controls {i j : Fin n} (h : F.correlation i j ≤ 1/10) (l : Fin n) :
    (F.spanLength i j l)^2 ≤ 1 ∧ F.ov i l ≤ (F.spanLength i j l)^2 ∧
    F.ov j l ≤ (F.spanLength i j l)^2 ∧
    (F.spanLength i j l)^2 ≤ 2 * (F.ov i l + F.ov j l) := by
  have hc : F.correlation i j < 1 := by linarith
  let P := 1 - F.pairQ i j
  let u := P *ᵥ F.v l
  have hP : Pᴴ = P := by rw [conjTranspose_sub, conjTranspose_one, F.pairQ_star]
  have hPP : P * P = P := comp_idem _ (F.pairQ_idem hc)
  have hm : F.spanLength i j l ^ 2 = mass u := Real.sq_sqrt (mass_nonneg _)
  have h1 : mass u ≤ 1 := by
    have hb := mass_nonneg (F.pairQ i j *ᵥ F.v l)
    rw [mass_mul, F.pairQ_star, F.pairQ_idem hc] at hb
    change mass (P *ᵥ F.v l) ≤ 1
    rw [mass_mul, hP, hPP, show P = _ from rfl, quad_sub, quad_one, F.norm_one]
    linarith
  have h2 (k) (hk : k ∈ ({i,j} : Finset (Fin n))) : quad (proj (F.v k)) u = F.ov k l := by
    have e : P * proj (F.v k) = proj (F.v k) := by
      rw [show P = _ from rfl, Matrix.sub_mul, Matrix.one_mul, F.pairQ_kills hc k hk, sub_zero]
    have e' := congrArg Matrix.conjTranspose e
    rw [conjTranspose_mul, hP, (proj_hermitian _).eq] at e'
    rw [show u = _ from rfl, quad_transfer, hP, e, e', quad_proj]
    rfl
  have h3 (k) (hk : k ∈ ({i,j} : Finset (Fin n))) : F.ov k l ≤ mass u := by
    have hv := mass_nonneg (u - (star (F.v k) ⬝ᵥ u) • F.v k)
    rw [mass_residual _ _ (F.norm_one k), ← quad_proj, h2 k hk] at hv
    exact sub_nonneg.mp hv
  rw [hm]
  refine ⟨h1, h3 i (by simp), h3 j (by simp), ?_⟩
  have h4 : quad P u = mass u := by
    rw [show u = _ from rfl, quad_transfer, hP, hPP, hPP, mass_mul, hP, hPP]
  let T := P - proj (F.v i) - proj (F.v j)
  have htt : hs T ≤ 1/2 := (F.pairQ_error hc).trans (by linarith)
  have h5 := (tr_mul_hs T (proj u)).trans
    (mul_le_mul_of_nonneg_right htt (hs_nn _))
  rw [tr_mul_proj, hs_outer_general, show T = _ from rfl, quad_sub, quad_sub, h4,
    h2 i (by simp), h2 j (by simp)] at h5
  linarith only [(le_abs_self _).trans h5]

private lemma weighted_cs (u : Fin n → ℝ) :
    (∑ l, F.w l * u l)^2 ≤ d * (∑ l, F.w l * (u l)^2) := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun l => √(F.w l)) (fun l => √(F.w l) * u l)
  simp only [← mul_assoc, ← sq, mul_pow, Real.sq_sqrt (F.pos _).le, F.sum_w] at h
  exact h

def pairEntry (d : ℕ) (q : ℝ) : ℝ := q * min 1 (log d * (1-q))

private lemma entry_sum (i : Fin n) :
    (∑ l, F.w l * pairEntry d (F.ov i l)) = F.defect i := by
  simp only [pairEntry, defect, mul_assoc]

private lemma entry_nn (i l : Fin n) : 0 ≤ pairEntry d (F.ov i l) := by
  apply nonneg_of_mul_nonneg_right _ (F.pos l)
  rw [pairEntry, ← mul_assoc]
  exact F.term_nonneg i l

private lemma entry_small {q : ℝ} (hL : 2 ≤ log d) (hq : q ≤ 1/4) :
    pairEntry d q = q := by
  have ht : 1 ≤ log d * (1-q) :=
    le_trans (by norm_num : (1:ℝ) ≤ 2*(3/4))
      (mul_le_mul hL (by linarith) (by norm_num) (by linarith))
  rw [pairEntry, min_eq_left ht, mul_one]

private lemma entry_large {q b : ℝ} (hL : 2 ≤ log d) (hq : 0 ≤ q) (hb : q ≤ b) (h1 : b ≤ 1) :
    q * (1-b) ≤ pairEntry d q := by
  apply mul_le_mul_of_nonneg_left _ hq
  exact le_min (by linarith) ((by linarith : 1-b ≤ 1-q).trans
    (le_mul_of_one_le_left (by linarith) (by linarith)))

def thin (ρ : ℝ) (a : ℝ) := if a ≤ ρ then a else 0
def thick (ρ : ℝ) (a : ℝ) := if a ≤ ρ then 0 else 1-a^2

def flipSum (x : ℝ) (i j : Fin n) :=
  ∑ l, F.w l * (if F.spanLength i j l ≤ rho d x then F.spanLength i j l * x * exp (-x)
    else 1 - (F.spanLength i j l)^2)

private lemma row_sum_bound {i j : Fin n} {f : Fin n → ℝ}
    (h : ∀ l, f l ≤ 2 * (pairEntry d (F.ov i l) + pairEntry d (F.ov j l))) :
    (∑ l, F.w l * f l) ≤ 2 * (F.defect i + F.defect j) := by
  rw [← F.entry_sum i, ← F.entry_sum j, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [← mul_add, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h l) (F.pos l).le

theorem small_span_sum {i j : Fin n} (hL : 2 ≤ log d) {ρ : ℝ}
    (hρ : ρ ≤ 1/10) (h : F.correlation i j ≤ ρ) :
    (∑ l, F.w l * thin ρ (F.spanLength i j l)) ≤
      2 * √(d * (F.defect i + F.defect j)) := by
  have hu : (∑ l, F.w l * (thin ρ (F.spanLength i j l))^2) ≤
      2 * (F.defect i + F.defect j) := by
    apply F.row_sum_bound
    intro l
    have hb : 0 ≤ F.spanLength i j l := Real.sqrt_nonneg _
    obtain ⟨_, hi, hj, he⟩ := F.span_controls (h.trans hρ) l
    unfold thin
    split
    next ht =>
      have hs : F.spanLength i j l ^ 2 ≤ 1/4 := by nlinarith
      rw [entry_small hL (hi.trans hs), entry_small hL (hj.trans hs)]
      exact he
    next =>
      rw [zero_pow (by decide : (2 : ℕ) ≠ 0)]
      exact mul_nonneg zero_le_two (add_nonneg (F.entry_nn i l) (F.entry_nn j l))
  have hm := (F.weighted_cs (fun l => thin ρ (F.spanLength i j l))).trans
    (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _))
  have h0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) d)
    (add_nonneg (F.defect_nonneg i) (F.defect_nonneg j))
  have hs := Real.sq_sqrt h0
  have hs' := Real.sqrt_nonneg (d * (F.defect i + F.defect j))
  nlinarith only [hm, hs, hs', h0]

theorem large_span_sum {i j : Fin n} (hL : 2 ≤ log d) {ρ : ℝ} (h0 : 0 < ρ)
    (hρ : ρ ≤ 1/10) (h : F.correlation i j ≤ ρ) :
    (∑ l, F.w l * thick ρ (F.spanLength i j l)) ≤
      2 * (ρ⁻¹)^2 * (F.defect i + F.defect j) := by
  rw [inv_pow, mul_right_comm, le_mul_inv_iff₀ (sq_pos_of_pos h0), Finset.sum_mul]
  simp_rw [mul_assoc (F.w _) (thick _ _) (ρ^2)]
  apply F.row_sum_bound
  intro l
  have hb : 0 ≤ F.spanLength i j l := Real.sqrt_nonneg _
  obtain ⟨h1, hi, hj, he⟩ := F.span_controls (h.trans hρ) l
  unfold thick
  split
  next =>
    rw [zero_mul]
    exact mul_nonneg zero_le_two (add_nonneg (F.entry_nn i l) (F.entry_nn j l))
  next ht =>
    have hp := sub_nonneg.mpr h1
    have hi' := entry_large hL (F.ov_nonneg i l) hi h1
    have hj' := entry_large hL (F.ov_nonneg j l) hj h1
    calc
      _ ≤ (1 - F.spanLength i j l ^ 2) * F.spanLength i j l ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0.le (not_le.mp ht).le 2) hp
      _ ≤ (1 - F.spanLength i j l ^ 2) * (2 * (F.ov i l + F.ov j l)) :=
        mul_le_mul_of_nonneg_left he hp
      _ ≤ _ := by linarith only [hi', hj']

theorem flip_sum_bound (hd : 2 ≤ d) (hL : 2 ≤ log d) {x : ℝ} (hx : 0 < x)
    {i j : Fin n} (h : F.corr i j ≤ rho d x) :
    F.flipSum x i j ≤ 2 * discrepancy d x (F.defect i + F.defect j) := by
  obtain ⟨h0,hx'⟩ := rho_range hd hx.le
  have hρ : rho d x ≤ 1/10 := (le_mul_of_one_le_left h0.le
    (by linarith : 1 ≤ 1+x)).trans hx'
  have hc : F.correlation i j ≤ rho d x := by rw [F.corr_eq] at h; exact h
  have hthin := F.small_span_sum hL hρ hc
  have hthick := F.large_span_sum hL h0 hρ hc
  have he : F.flipSum x i j = x * exp (-x) *
      (∑ l, F.w l * thin (rho d x) (F.spanLength i j l)) +
      (∑ l, F.w l * thick (rho d x) (F.spanLength i j l)) := by
    rw [flipSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold thin thick
    split <;> ring
  rw [he]
  refine (add_le_add (mul_le_mul_of_nonneg_left hthin (by positivity :
    0 ≤ x * exp (-x))) hthick).trans_eq ?_
  unfold discrepancy
  ring

end Frame
end C1
