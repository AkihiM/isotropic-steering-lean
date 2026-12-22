import C1.PairSeparation

/-! Upper estimates and mixed-column errors in §4. The proof uses the
second moment of one row and Young's inequality, avoiding fourth moments. -/
noncomputable section
open Matrix Finset
namespace C1.Frame
variable {d n : ℕ} (F : Frame d n) (B : Fin n → Mat d)

private theorem phi_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    min 1 (x + y) * (x + y) ≤ 2 * (x * min x 1 + y * min y 1) := by
  have ht := mul_le_of_le_one_left (add_nonneg hx hy) (min_le_left 1 (x + y))
  rcases le_total x 1 with ax | ax <;> rcases le_total y 1 with ay | ay
  · rw [min_eq_left ax, min_eq_left ay]
    linarith only [mul_le_mul_of_nonneg_right (min_le_right 1 (x + y)) (add_nonneg hx hy),
      sq_nonneg (x - y)]
  · rw [min_eq_left ax, min_eq_right ay]
    nlinarith only [ht, ax, ay, sq_nonneg x]
  · rw [min_eq_right ax, min_eq_left ay]
    nlinarith only [ht, ax, ay, sq_nonneg y]
  · rw [min_eq_right ax, min_eq_right ay]
    linarith only [ht,hx,hy]

theorem strip_pairU (i j : Fin n) :
    F.stripWidth B i j * F.pairU B i j ≤ 2 * (F.penalty B i + F.penalty B j) :=
  phi_add (F.size_nonneg B _) (F.size_nonneg B _)

theorem strip_pairM (hB : F.Centered B) (hL : 1 ≤ Real.log d) (i j : Fin n) :
    F.stripWidth B i j * F.pairM B i j ≤ 6 * (F.penalty B i + F.penalty B j) := by
  linarith only [mul_le_mul_of_nonneg_left (F.pairM_upper B hB hL i j)
    (F.stripWidth_nn B i j), F.strip_pairU B i j]

variable [NeZero d]

theorem row_strip_pairU (i : Fin n) :
    ∑ j, F.p j * (F.stripWidth B i j * F.pairU B i j) ≤
      2 * (F.penalty B i + F.R B) := by
  refine (sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left
    (F.strip_pairU B i j) (F.p_pos j).le).trans ?_
  simp only [mul_left_comm (F.p _) 2, ← Finset.mul_sum, mul_add, sum_add_distrib,
    ← Finset.sum_mul, F.sum_p, one_mul]
  exact le_rfl

theorem pair_upper :
    F.pairAvg (fun i j => F.stripWidth B i j * F.pairU B i j) ≤ 4 * F.R B := by
  refine (sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (F.row_strip_pairU B i) (F.p_pos i).le).trans ?_
  have hh : ∑ i, F.p i * F.penalty B i = F.R B := rfl
  simp only [mul_left_comm (F.p _) 2, ← Finset.mul_sum, mul_add, sum_add_distrib,
    ← Finset.sum_mul, F.sum_p, one_mul, hh]
  exact le_of_eq (by ring)

def scaledError (i j : Fin n) : ℝ := Real.sqrt d * Real.sqrt (mass (B i *ᵥ F.v j))

theorem scaledError_sq (i : Fin n) :
    ∑ j, F.p j * F.scaledError B i j ^ 2 ≤ F.size B i ^ 2 := by
  simp_rw [scaledError, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d),
    Real.sq_sqrt (mass_nonneg _), mul_left_comm (F.p _) (d : ℝ),
    ← Finset.mul_sum, F.weighted_mass]
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne d))]
  exact pow_le_pow_left₀ (hs_nn _) ((le_add_of_nonneg_left (abs_nonneg _)).trans
    (le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))) _

theorem row_strip_error (i : Fin n) :
    2 * (∑ j, F.p j * (F.stripWidth B i j * F.scaledError B i j)) ≤
      3 * F.penalty B i + 2 * F.R B := by
  have hb := F.scaledError_sq B i
  rcases le_total (F.size B i) 1 with hi | hi
  · have ha (j : Fin n) :
        2 * (F.stripWidth B i j * F.scaledError B i j) ≤
        F.stripWidth B i j * F.pairU B i j + F.scaledError B i j ^ 2 := by
      have hh : F.stripWidth B i j ≤ F.pairU B i j := min_le_right _ _
      nlinarith only [sq_nonneg (F.stripWidth B i j - F.scaledError B i j),
        mul_le_mul_of_nonneg_left hh (F.stripWidth_nn B i j)]
    have hc := sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left (ha j) (F.p_pos j).le
    simp only [mul_left_comm (F.p _) 2, ← Finset.mul_sum, mul_add, sum_add_distrib] at hc
    have hf : F.penalty B i = F.size B i ^ 2 := by rw [penalty, min_eq_left hi, sq]
    linarith only [hc, hb, hf, F.row_strip_pairU B i]
  · have ha (j : Fin n) :
        F.size B i * (2 * (F.stripWidth B i j * F.scaledError B i j)) ≤
        F.size B i ^ 2 + F.scaledError B i j ^ 2 := by
      have hh : F.stripWidth B i j ≤ 1 := min_le_left _ _
      have hq : 0 ≤ F.scaledError B i j := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      nlinarith only [sq_nonneg (F.size B i - F.scaledError B i j),
        mul_le_mul_of_nonneg_right hh (mul_nonneg (F.size_nonneg B i) hq)]
    have hc := sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left (ha j) (F.p_pos j).le
    simp only [mul_left_comm (F.p _) (F.size B i), mul_left_comm (F.p _) 2,
      ← Finset.mul_sum, mul_add, sum_add_distrib, ← Finset.sum_mul, F.sum_p, one_mul] at hc
    rw [penalty, min_eq_right hi, mul_one]
    apply (mul_le_mul_iff_right₀ (zero_lt_one.trans_le hi)).mp
    nlinarith only [hb, hc, sq_nonneg (F.size B i), mul_nonneg (F.size_nonneg B i) (F.R_nonneg B)]

omit [NeZero d] in
theorem swap_pairAvg (f : Fin n → Fin n → ℝ) :
    F.pairAvg (fun i j => f j i) = F.pairAvg f := by
  simp only [pairAvg, Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

omit [NeZero d] in
theorem strip_symm (i j : Fin n) : F.stripWidth B i j = F.stripWidth B j i := by
  rw [stripWidth, stripWidth, pairU, pairU, add_comm]

theorem pair_error :
    F.pairAvg (fun i j => F.stripWidth B i j * F.pairE B i j) ≤ 5 * F.R B / Real.sqrt d := by
  let f := fun i j => F.stripWidth B i j * F.scaledError B i j
  have he : ∑ i, F.p i * F.penalty B i = F.R B := rfl
  have h := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left
    (F.row_strip_error B i) (F.p_pos i).le
  simp only [mul_add, mul_left_comm (F.p _) 2, mul_left_comm (F.p _) 3, sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, F.sum_p, one_mul, he] at h
  have h' : 2 * F.pairAvg f ≤ 3 * F.R B + 2 * F.R B := h
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hd)]
  calc
    _ = F.pairAvg f + F.pairAvg (fun i j => f j i) := by
      simp only [pairAvg, Finset.sum_mul, ← sum_add_distrib, ← mul_add, mul_assoc,
        f, scaledError, pairE]
      refine sum_congr rfl fun i _ => ?_
      congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [F.strip_symm B j i]
      ring
    _ ≤ _ := by rw [F.swap_pairAvg f]; linarith only [h']

/-- All three inequalities of (pair), with universal constants. -/
theorem pair_bounds (hB : F.Centered B) (hL : 1 ≤ Real.log d) :
    F.R B ≤ 3 * F.pairAvg (fun i j => F.stripWidth B i j * F.pairM B i j) ∧
    F.pairAvg (fun i j => F.stripWidth B i j * F.pairU B i j) ≤ 4 * F.R B ∧
    F.pairAvg (fun i j => F.stripWidth B i j * F.pairE B i j) ≤ 5 * F.R B / Real.sqrt d :=
  ⟨F.pair_lower B hB hL, F.pair_upper B, F.pair_error B⟩
end C1.Frame
