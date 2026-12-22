import C1.Slice
import C1.Compression

/-! Realization of a compressed frame as a frame in dimension d−1.
Drop exactly the zero columns. -/
noncomputable section
open Matrix Finset Real
namespace C1.Frame
variable {d n : ℕ} (F : Frame (d+1) n) (i : Fin n)

lemma Q_one : Volume.Q F.v {i} = 1 - proj (F.v i) := by
  have h : Volume.gram F.v {i} = 1 := by
    ext a b
    have hab := Subsingleton.elim a b
    subst b
    rw [Matrix.one_apply_eq]
    exact Volume.unit_dot F.v F.unit _
  rw [Volume.Q,h,inv_one, Matrix.mul_one]
  congr 1
  ext a b
  simp [Matrix.mul_apply,Volume.columns,proj,vecMulVec_apply]

lemma residual_orth (j : Fin n) :
    star (F.v i) ⬝ᵥ F.compressedDirection i j = 0 := by
  rw [compressedDirection,Volume.normalized,Volume.singleton_projected F.v F.unit,
    Volume.residual,dotProduct_smul,dotProduct_sub,dotProduct_smul,dot_mass,F.norm_one]
  simp

lemma cw_nn (j : Fin n) : 0 ≤ F.compressedWeight i j :=
  mul_nonneg (F.pos j).le (sub_nonneg.mpr (F.ov_le_one _ _))

abbrev Active := {j : Fin n // 0 < F.compressedWeight i j}
def remaining := Fintype.card (F.Active i)
def indices : Fin (F.remaining i) ≃ F.Active i := (Fintype.equivFin _).symm

def keep : Fin (F.remaining i) ↪ Fin n :=
  ⟨fun a => (F.indices i a).val,fun _ _ h => (F.indices i).injective (Subtype.ext h)⟩

lemma kept (a : Fin (F.remaining i)) : 0 < F.compressedWeight i (F.keep i a) :=
  (F.indices i a).property

lemma keep_ne (a : Fin (F.remaining i)) : F.keep i a ≠ i := by
  intro h
  have ht := F.kept i a
  simp [h,compressedWeight] at ht

lemma keep_onto (j : Fin n) (h : 0 < F.compressedWeight i j) :
    ∃ a, F.keep i a = j := by
  refine ⟨(F.indices i).symm ⟨j,h⟩,?_⟩
  exact congrArg Subtype.val ((F.indices i).apply_symm_apply ⟨j,h⟩)

lemma keep_sum {M : Type} [AddCommMonoid M] (f : Fin n → M)
    (hf : ∀ j, F.compressedWeight i j = 0 → f j = 0) :
    ∑ a, f (F.keep i a) = ∑ j, f j := by
  rw [show (∑ a, f (F.keep i a)) = ∑ a : F.Active i, f a.val from
    (F.indices i).sum_comp (fun a => f a.val)]
  have hz : (∑ a : {j // ¬0 < F.compressedWeight i j}, f a.val) = 0 :=
    sum_eq_zero fun j _ => hf j (le_antisymm (not_lt.mp j.property) (F.cw_nn _ _))
  simpa only [hz,add_zero] using
    Fintype.sum_subtype_add_sum_subtype (fun j => 0 < F.compressedWeight i j) f

variable (V : Slice (F.v i))

def lower : Frame d (F.remaining i) where
  v a := V.Uᴴ *ᵥ F.compressedDirection i (F.keep i a)
  w a := F.compressedWeight i (F.keep i a)
  pos := F.kept i
  unit a := (V.unit (F.residual_orth _ _)).trans (F.compressed_unit i _ (F.kept _ _).ne')
  tight := by
    apply V.tight
    rw [F.keep_sum i (fun j => (F.compressedWeight i j : ℂ) • proj (F.compressedDirection i j))
      (by intro j h; simp [h]), F.compressed_tight, F.Q_one]

lemma remaining_ne [NeZero d] : NeZero (F.remaining i) := by
  refine ⟨fun h => ?_⟩
  have hz : IsEmpty (Fin (F.remaining i)) := by rw [h]; infer_instance
  have hh := F.keep_sum i (F.compressedWeight i) (by simp)
  rw [F.compressed_weight_sum, univ_eq_empty, sum_empty] at hh
  simp at hh
  exact Nat.cast_ne_zero.mpr (NeZero.ne d) hh.symm

lemma lower_ov (a b : Fin (F.remaining i)) :
    (F.lower i V).ov a b =
      ‖star (F.compressedDirection i (F.keep i a)) ⬝ᵥ F.compressedDirection i (F.keep i b)‖^2 := by
  simp only [ov,lower,V.inner (F.residual_orth i _)]

lemma lower_defect (L : ℝ) :
    (F.lower i V).meanDefectAt L = F.compressedD L i := by
  let e j k := ‖star (F.compressedDirection i j) ⬝ᵥ F.compressedDirection i k‖^2
  let r j := ∑ k, F.compressedWeight i k * e j k * min 1 (L*(1-e j k))
  have he (a) : (F.lower i V).defectAt L a = r (F.keep i a) := by
    simp only [defectAt,F.lower_ov]
    exact F.keep_sum i (fun k => F.compressedWeight i k * e (F.keep i a) k *
      min 1 (L*(1-e (F.keep i a) k))) (by intro j h; simp [h])
  simp only [meanDefectAt,he,p,div_mul_eq_mul_div,← sum_div]
  change (∑ a, F.compressedWeight i (F.keep i a) * r (F.keep i a)) / (d:ℝ) =
    (∑ j, F.compressedWeight i j * r j) / ((↑(d+1 : ℕ) : ℝ)-1)
  rw [F.keep_sum i (fun j => F.compressedWeight i j * r j) (by intro j h; simp [h])]
  simp

end C1.Frame
