import C1.Frame
import C1.GaussianRotation

/-! Characterization of the zero-defect frames without assuming that directions
are distinct, and the reverse implication of the equality statement in Thm 2. -/
noncomputable section
open Matrix MeasureTheory
open scoped ComplexConjugate
namespace C1.Frame
variable {d n : ℕ} (F : Frame d n)

theorem parallel_iff (i j : Fin n) : F.ov i j = 1 ↔ proj (F.v i) = proj (F.v j) := by
  constructor
  · intro h
    let a := star (F.v i) ⬝ᵥ F.v j
    have hv : F.v j = a • F.v i := by
      apply sub_eq_zero.mp
      apply mass_eq_zero.mp
      rw [mass_residual _ _ (F.norm_one i), F.norm_one]
      exact sub_eq_zero.mpr h.symm
    have ha : a * conj a = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      exact (congrArg (fun x : ℝ => (x : ℂ)) h).trans Complex.ofReal_one
    rw [hv]
    ext k l
    simp only [proj, vecMulVec_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
      Complex.star_def, map_mul]
    linear_combination -(F.v i k * conj (F.v i l)) * ha
  · intro h
    have e := congrArg (fun A => quad A (F.v j)) h
    simp only [quad_proj] at e
    exact e.trans (F.ov_diag j)

/-- Explicit indexing of the orthonormal basis. The class sums include all
pieces even when the unit vectors have different phases. -/
theorem split_basis (h : F.Split) :
    ∃ r : Fin d → Fin n, (∀ i, ∃ a, proj (F.v i) = proj (F.v (r a))) ∧
      (∀ a b, star (F.v (r a)) ⬝ᵥ F.v (r b) = if a = b then 1 else 0) ∧
      ∀ a, (∑ i, if F.ov (r a) i = 1 then F.w i else 0) = 1 := by
  classical
  let s := Finset.univ.image (fun i => proj (F.v i))
  have hex (u : s) : ∃ i, proj (F.v i) = u.val := by
    simpa only [s, Finset.mem_image, Finset.mem_univ, true_and] using u.property
  choose rep hr using hex
  have hone (i) : (∑ j, if F.ov i j = 1 then F.w j else 0) = 1 := by
    refine Eq.trans ?_ (F.ov_total i)
    apply Finset.sum_congr rfl
    intro j _
    rcases h i j with he|he <;> simp [he]
  have hex' (i : Fin n) : ∃ u : s, proj (F.v i) = proj (F.v (rep u)) := by
    let a : s := ⟨_, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
    exact ⟨a, (hr a).symm⟩
  have hinj : Function.Injective (fun u => proj (F.v (rep u))) := by
    intro a b hab
    simp only [hr] at hab
    exact Subtype.ext hab
  have hcount (i) : (∑ u : s, if F.ov (rep u) i = 1 then F.w i else 0) = F.w i := by
    obtain ⟨a,ha⟩ := hex' i
    rw [Finset.sum_eq_single a]
    · rw [ite_eq_left ((F.parallel_iff _ _).mpr ha.symm)]
    · intro b _ hn
      exact ite_eq_right fun he => hn (hinj (((F.parallel_iff _ _).mp he).trans ha))
    · simp
  have hcard : Fintype.card s = d := by
    have hc : (Fintype.card s : ℝ) = d := calc
      _ = ∑ _u : s, (1 : ℝ) := by simp
      _ = ∑ u : s, ∑ i, if F.ov (rep u) i = 1 then F.w i else 0 :=
        Finset.sum_congr rfl fun u _ => (hone _).symm
      _ = _ := by rw [Finset.sum_comm]; simp_rw [hcount, F.sum_w]
    exact_mod_cast hc
  let e := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun a => rep (e a), ?_, ?_, fun _ => hone _⟩
  · intro i
    obtain ⟨a,ha⟩ := hex' i
    exact ⟨e.symm a, by simpa using ha⟩
  · intro a b
    by_cases he : a = b
    · subst b; simp [dot_mass]
    rw [ite_eq_right he]
    rcases h (rep (e a)) (rep (e b)) with hz | hz
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
    · exact False.elim (he (e.injective (hinj ((F.parallel_iff _ _).mp hz))))

theorem split_value [NeZero d] [NeZero n] (h : F.Split) {B : Fin n → Mat d}
    (hB : ∀ i, B i = 0) : F.value B = H d := by
  obtain ⟨r,hr,ho,_⟩ := F.split_basis h
  let U : Mat d := Matrix.of fun i j => star (F.v (r i) j)
  have hu : U * Uᴴ = 1 := by
    ext i j
    simpa only [U, Matrix.mul_apply, Matrix.of_apply, conjTranspose_apply, star_star,
      Matrix.one_apply, dotProduct, Pi.star_apply] using ho i j
  have hv : Uᴴ * U = 1 := mul_eq_one_comm.mp hu
  have hx (i : Fin d) (g : Vec d) : ‖(U *ᵥ g) i‖ ^ 2 = F.X g (r i) := rfl
  rw [value, ← gaussian_unitary_max U hv]
  apply integral_congr_ae
  filter_upwards with g
  simp only [score, hB, quad_zero, add_zero, hx]
  apply le_antisymm
  · apply Finset.sup'_le
    intro i _
    obtain ⟨a,ha⟩ := hr i
    have e : F.X g i = F.X g (r a) := by
      simp only [X, ← quad_proj, ha]
    rw [e]
    exact Finset.le_sup' (fun j => F.X g (r j)) (Finset.mem_univ a)
  · exact Finset.sup'_le _ _ fun i _ => Finset.le_sup' (F.X g) (Finset.mem_univ (r i))

theorem equality_iff [NeZero n] (hd : 2 ≤ d) (B : Fin n → Mat d) {c : ℝ}
    (hc : 0 < c) (h : H d + c * (F.D + F.R B) ≤ F.value B) :
    F.value B = H d ↔ F.Split ∧ ∀ i, B i = 0 := by
  have : NeZero d := ⟨by omega⟩
  constructor
  · intro he
    have hx : F.D + F.R B ≤ 0 := by
      by_contra! hn
      linarith [mul_pos hc hn]
    exact ⟨(F.D_zero hd).mp (by linarith [F.D_nonneg, F.R_nonneg B]),
      (F.R_zero B).mp (by linarith [F.D_nonneg, F.R_nonneg B])⟩
  · rintro ⟨hs,hB⟩
    exact F.split_value hs hB

end C1.Frame
