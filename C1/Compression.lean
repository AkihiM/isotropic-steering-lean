import C1.Frame
import C1.VolumeCompression

/-!
# Compression estimate for a tight frame

The ambient dimension N may be smaller than the reference dimension d
used in L = log d. Projection is in coordinates of the original space.
-/
noncomputable section
open Finset Matrix
namespace C1.Frame

variable {N n : ℕ} (F : Frame N n)

/-- Defect of a column with reference logarithm L held fixed. -/
def defectAt (L : ℝ) (i : Fin n) : ℝ :=
  ∑ j, F.w j * F.ov i j * min 1 (L * (1 - F.ov i j))

def meanDefectAt (L : ℝ) : ℝ := ∑ i, F.p i * F.defectAt L i

/-- Normalized directions of the compressed frame. Zero projected columns
have zero weight and contribute nothing. -/
def compressedDirection (i j : Fin n) : Vec N :=
  Volume.normalized (Volume.projected F.v {i} j)

def compressedWeight (i j : Fin n) : ℝ := F.w j * (1 - F.ov i j)

def compressedD (L : ℝ) (i : Fin n) : ℝ :=
  (∑ j, F.compressedWeight i j *
    ∑ k, F.compressedWeight i k *
      ‖star (F.compressedDirection i j) ⬝ᵥ F.compressedDirection i k‖ ^ 2 *
      min 1 (L * (1 - ‖star (F.compressedDirection i j) ⬝ᵥ F.compressedDirection i k‖ ^ 2))) /
      ((N : ℝ) - 1)

theorem compressed_weight_eq (i j : Fin n) :
    F.compressedWeight i j = F.w j * mass (Volume.projected F.v {i} j) := by
  rw [Volume.singleton_projected F.v F.unit, mass, ← Volume.len_sq, Volume.residual_len F.v F.unit]
  rfl

theorem compressed_unit (i j : Fin n) (h : F.compressedWeight i j ≠ 0) :
    mass (F.compressedDirection i j) = 1 := by
  apply Volume.unit_normalized
  intro h0
  apply h
  rw [F.compressed_weight_eq, h0, mass_eq_zero.mpr rfl, mul_zero]

theorem compressed_weight_sum (i : Fin n) :
    (∑ j, F.compressedWeight i j) = (N : ℝ) - 1 := by
  simp only [compressedWeight, mul_sub, mul_one, sum_sub_distrib, F.sum_w, F.ov_total]

theorem compressed_tight (i : Fin n) :
    (∑ j, (F.compressedWeight i j : ℂ) • proj (F.compressedDirection i j)) =
      Volume.Q F.v {i} := by
  have hK : (Volume.gram F.v {i}).det ≠ 0 := by
    rw [Matrix.det_unique]
    simp [Volume.gram, Volume.unit_dot F.v F.unit]
  simp_rw [F.compressed_weight_eq]
  exact Volume.normalized_tight F.v F.w {i} hK F.tight

theorem defectAt_eq (L : ℝ) (i : Fin n) :
    F.defectAt L i = Volume.rowDefect F.v F.w L i := by
  simp only [defectAt, ov, Volume.rowDefect, Volume.cut, Volume.overlap, mul_assoc]

theorem meanDefectAt_eq (L : ℝ) :
    F.meanDefectAt L = Volume.totalDefect F.v F.w L / (N : ℝ) := by
  simp only [meanDefectAt, p, defectAt_eq, Volume.totalDefect, div_mul_eq_mul_div,
    ← Finset.sum_div]

theorem compressedD_eq (L : ℝ) (i : Fin n) :
    F.compressedD L i =
      Volume.totalDefect (fun j => Volume.normalized (Volume.projected F.v {i} j))
        (fun j => F.w j * (1 - Volume.overlap F.v i j)) L / ((N : ℝ) - 1) := by
  simp only [compressedD, compressedWeight, ov, compressedDirection, Volume.totalDefect,
    Volume.rowDefect, Volume.cut, Volume.overlap, mul_assoc]

private theorem defectAt_nonneg {L : ℝ} (hL : 1 ≤ L) (i : Fin n) :
    0 ≤ F.defectAt L i := by
  rw [F.defectAt_eq]
  exact sum_nonneg fun j _ => mul_nonneg (F.pos j).le (Volume.cut_nonneg F.v F.unit hL i j)

/-- The compression inequality of §6, with explicit coefficients. -/
theorem compression_bound (hN : 2 ≤ N) {L : ℝ} (hL : 1 ≤ L) (i : Fin n) :
    F.compressedD L i ≤ 8 * F.meanDefectAt L + 24 * F.defectAt L i / (N : ℝ) := by
  have h : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hp : 0 < (N : ℝ) := by linarith
  have hp' : 0 < (N : ℝ) - 1 := by linarith
  have hr := F.defectAt_nonneg hL i
  have ht : 0 ≤ Volume.totalDefect F.v F.w L :=
    sum_nonneg fun j _ => mul_nonneg (F.pos j).le (by
      rw [← F.defectAt_eq]
      exact F.defectAt_nonneg hL j)
  rw [F.compressedD_eq, F.meanDefectAt_eq]
  have hb := Volume.compress F.v F.w F.pos F.unit F.tight hL i
  rw [← F.defectAt_eq] at hb
  refine (div_le_div_of_nonneg_right hb hp'.le).trans ?_
  rw [← mul_div_assoc, ← add_div, div_le_div_iff₀ hp' hp]
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) ht, mul_nonneg (sub_nonneg.mpr h) hr]

/-- Specialization to the defect of §3 when N = d. -/
theorem compression (hN : 2 ≤ N) (hL : 1 ≤ Real.log N) (i : Fin n) :
    F.compressedD (Real.log N) i ≤ 8 * F.D + 24 * F.defect i / (N : ℝ) :=
  F.compression_bound hN hL i

end C1.Frame

