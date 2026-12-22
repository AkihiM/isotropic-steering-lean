import C1.RadiusTerms

/-! Restoring scale, the mean term, and the centered moment at each pinned
coordinate. All three input estimates remain explicit. -/
noncomputable section
open MeasureTheory Real Matrix
namespace C1.Frame
variable {d n : ℕ} (F : Frame d n) (A : Fin n → Mat d)

lemma trans_hermitian (hA : F.Centered A) (i : Fin n) :
    (F.transverse A i).IsHermitian := by
  show (F.transverse A i)ᴴ = _
  rw [transverse,conjTranspose_mul,conjTranspose_mul,compl_star,(hA.1 i).eq,Matrix.mul_assoc]

lemma trans_compressed (i : Fin n) :
    (1-proj (F.v i))*F.transverse A i*(1-proj (F.v i)) = F.transverse A i := by
  let Q := 1-proj (F.v i)
  have hh : Q*Q = Q := comp_idem _ (proj_idem _ (F.norm_one i))
  change Q*(Q*A i*Q)*Q = Q*A i*Q
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hh, Matrix.mul_assoc,hh]

lemma clean_scalar_error (hd : 2 ≤ d) (hL : 1 ≤ log d) {c C : ℝ} (hC : 0 ≤ C)
    (hs : F.RestoredScalar c C) (i : Fin n) {x : ℝ} (hx : 0 < x) :
    |F.meanAt A i x * (F.cleanProb i x - (1 - exp (-x))^(d-1))| ≤
      24*C*F.radCost A i*envelope c d x := by
  rw [abs_mul]
  refine (mul_le_mul (F.meanAt_le A i x) (hs i x hx) (abs_nonneg _)
    (mul_nonneg (by positivity) (F.size_nonneg _ _))).trans ?_
  have ho := (F.compressed_control hd hL i).1
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ho hC)
    (core_nonneg hd c hx.le)
  refine (mul_le_mul_of_nonneg_left h (mul_nonneg (by positivity) (F.size_nonneg A i))).trans_eq ?_
  rw [radCost,envelope_factor]; ring

lemma clean_moment_error (hd : 2 ≤ d) (hL : 1 ≤ log d) (hA : F.Centered A) {c C : ℝ}
    (hC : 0 ≤ C) (hs : F.RestoredMoment c C) (i : Fin n) {x : ℝ} (hx : 0 < x) :
    |F.cleanMoment i x (F.transverse A i) + x*exp (-x)*(1-exp (-x))^(d-2)*
        (tr (A i) - quad (A i) (F.v i))| ≤ 5*C*F.radCost A i*envelope c d x := by
  have he : tr (F.transverse A i) = tr (A i) - quad (A i) (F.v i) := pin_tr _ _ (F.norm_one i)
  rw [← he]
  have ho := (F.compressed_control hd hL i).2
  have h := mul_le_mul (mul_le_mul_of_nonneg_left (F.transverse_le' A i) hC) ho
    (sqrt_nonneg _) (mul_nonneg hC (F.size_nonneg _ _))
  have hk : core c d x ≤ envelope c d x :=
    (le_mul_of_one_le_left (core_nonneg hd c hx.le) (le_add_of_nonneg_right (abs_nonneg _))).trans_eq
      (envelope_factor _ _ _).symm
  refine (hs i x hx _ (F.trans_hermitian A hA i) (F.trans_compressed A i)).trans
    ((mul_le_mul h hk (core_nonneg hd c hx.le) (mul_nonneg
      (mul_nonneg hC (F.size_nonneg _ _)) (by positivity))).trans_eq ?_)
  unfold radCost; ring

variable [NeZero n]

theorem pinned_of_tests (hd : 2 ≤ d) (hL : 1 ≤ log d) (hA : F.Centered A) {c C : ℝ}
    (hC : 0 ≤ C) (hf : F.FlipEstimate A c C) (hs : F.RestoredScalar c C)
    (ht : F.RestoredMoment c C) : F.PinnedEstimate A c (30*C) := by
  intro i z hz
  let x := ‖z‖^2
  let M := F.radCost A i
  let E := envelope c d x
  have he : 0 ≤ E := envelope_nonneg hd c hz.le
  have hc : F.size A i * √(F.defect i) ≤ M :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sqrt_nonneg _)) (F.size_nonneg _ _)
  have h := (hf i z hz).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hC) he)
  rw [F.clean_expand A hA i z x rfl] at h
  have h0 := F.clean_scalar_error A hd hL hC hs i hz
  have h1 := F.clean_moment_error A hd hL hA hC ht i hz
  have hb : |F.pinnedY A i z / F.w i - F.leading A i x| ≤ 30*C*M*E := by
    obtain ⟨ha,hb⟩ := abs_le.mp h
    obtain ⟨hc',hd'⟩ := abs_le.mp h0
    obtain ⟨he',hf'⟩ := abs_le.mp h1
    unfold leading
    dsimp only [meanAt,x,E,M] at *
    exact abs_le.mpr (by constructor <;> linarith only [ha,hb,hc',hd',he',hf'])
  have hi := F.pos i
  have heq : F.w i * (F.pinnedY A i z / F.w i - F.leading A i x) =
      F.pinnedY A i z - F.w i * F.leading A i x := by field_simp
  rw [← heq,abs_mul,abs_of_pos hi]
  refine (mul_le_mul_of_nonneg_left hb hi.le).trans_eq ?_
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  unfold M E x radCost cost p; field_simp

end C1.Frame
