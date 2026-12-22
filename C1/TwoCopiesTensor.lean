import C1.TwoCopiesMoments

/-! The Haar score operator as an identity of matrices, and the tensor-square overlap. -/
noncomputable section
open Matrix MeasureTheory
open scoped ComplexConjugate
namespace C1.TwoCopies
open Necessity
variable {q : ℕ} [NeZero q]

private def phase (r i : Fin q) : ℂ := if i = r then Complex.I else 1

omit [NeZero q] in
private lemma phase_mul (r i : Fin q) : phase r i * conj (phase r i) = 1 := by
  by_cases h : i = r <;> simp [phase, h]

omit [NeZero q] in
private lemma phase_ne (r i : Fin q) : phase r i ≠ 0 :=
  left_ne_zero_of_mul_eq_one (phase_mul r i)

private def rotate (r : Fin q) : Bases q :=
  ⟨diagonal (phase r), by
    apply Matrix.mem_unitaryGroup_iff.mpr
    ext i j
    rw [diagonal_mul,star_eq_conjTranspose,conjTranspose_apply,diagonal_apply,Matrix.one_apply]
    by_cases h : i = j
    · subst j
      exact by simpa using phase_mul r i
    · simp [h,Ne.symm h]⟩

omit [NeZero q] in
private lemma rotate_apply (r a i : Fin q) (U : Bases q) :
    Necessity.col (rotate r * U) a i = phase r i * Necessity.col U a i := by
  change (diagonal (phase r) * U.val) i a = _
  rw [Matrix.diagonal_mul]
  rfl

def moment (a i j k l : Fin q) : ℂ :=
  ∫ U : Bases q, (Necessity.col U a i * Necessity.col U a j) *
    conj (Necessity.col U a k * Necessity.col U a l) ∂basisLaw q

omit [NeZero q] in
private lemma phase_invariant (a i j k l r : Fin q) (h : moment a i j k l ≠ 0) :
    phase r i * phase r j = phase r k * phase r l := by
  let f (U : Bases q) := (Necessity.col U a i * Necessity.col U a j) *
    conj (Necessity.col U a k * Necessity.col U a l)
  have e : phase r k * phase r l * moment a i j k l = phase r i * phase r j * moment a i j k l := by
    change _ * (∫ U, f U ∂basisLaw q) = _ * (∫ U, f U ∂basisLaw q)
    conv_lhs => rw [← integral_mul_left_eq_self (μ := basisLaw q) f (rotate r)]
    rw [← integral_const_mul, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with U
    simp only [f, rotate_apply, map_mul]
    calc
      _ = phase r i * phase r j * (Necessity.col U a i * Necessity.col U a j *
          (conj (Necessity.col U a k) * conj (Necessity.col U a l))) *
          (phase r k * conj (phase r k)) * (phase r l * conj (phase r l)) := by ring
      _ = _ := by rw [phase_mul, phase_mul, mul_one, mul_one]
  exact (mul_right_cancel₀ h e).symm

omit [NeZero q] in
private lemma match_moment (a i j k l : Fin q) (h : moment a i j k l ≠ 0) :
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  have hp := phase_invariant a i j k l
  have hI : Complex.I ≠ 1 := by intro hi; simpa using congrArg Complex.re hi
  have hII : Complex.I * Complex.I ≠ 1 := by rw [Complex.I_mul_I]; norm_num
  by_cases hk : i = k
  · left
    refine ⟨hk,?_⟩
    have e := hp j h
    rw [← hk] at e
    have he := mul_left_cancel₀ (phase_ne j i) e
    by_contra hj
    exact hI (by simpa [phase, Ne.symm hj] using he)
  by_cases hl : i = l
  · right
    refine ⟨hl,?_⟩
    have e := hp j h
    rw [← hl,mul_comm (phase j k)] at e
    have he := mul_left_cancel₀ (phase_ne j i) e
    by_contra hj
    exact hI (by simpa [phase, Ne.symm hj] using he)
  have e := hp i h
  by_cases hj : j = i
  · exact False.elim (hII (by simpa [phase,hj,Ne.symm hk,Ne.symm hl] using e))
  · exact False.elim (hI (by simpa [phase,hj,Ne.symm hk,Ne.symm hl] using e))

omit [NeZero q] in
private lemma moment_paired (a i j : Fin q) :
    moment a i j i j = (paired a i j : ℂ) := by
  unfold paired moment
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with U
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mul, mul_pow]

/-- Fourth moments, all index collisions included. -/
theorem moment_eq (a i j k l : Fin q) :
    moment a i j k l =
      ((if i = k ∧ j = l then 1 else 0) + (if i = l ∧ j = k then 1 else 0)) /
        ((q : ℂ) * (q + 1)) := by
  have hp (u v : Fin q) :
      moment a u v u v = (1 + if u = v then 1 else 0) / ((q : ℂ) * (q + 1)) := by
    rw [moment_paired,paired_eq,fourth_eq]
    by_cases h : u = v
    · rw [ite_eq_left h,ite_eq_left h]
      push_cast
      ring
    · rw [ite_eq_right h,ite_eq_right h]
      push_cast
      ring
  by_cases h1 : i = k ∧ j = l
  · obtain ⟨rfl,rfl⟩ := h1
    by_cases h : i = j
    · subst j; simp [hp]
    · simp [hp,h,Ne.symm h]
  by_cases h2 : i = l ∧ j = k
  · obtain ⟨rfl,rfl⟩ := h2
    have hn : i ≠ j := by intro he; exact h1 ⟨he,he.symm⟩
    have hm : moment a i j j i = moment a i j i j := by
      unfold moment
      apply integral_congr_ae
      filter_upwards with U
      rw [mul_comm (Necessity.col U a j)]
    simp [hm,hp,hn,Ne.symm hn]
  have hz : moment a i j k l = 0 := by
    by_contra h
    exact (match_moment a i j k l h).elim h1 h2
  simp only [hz,ite_eq_right h1,ite_eq_right h2,add_zero,zero_div]

end C1.TwoCopies
