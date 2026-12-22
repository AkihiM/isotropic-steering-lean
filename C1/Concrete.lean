import C1.Controls
import Mathlib.Tactic.FinCases

/-! Concrete witnesses, including a nonzero geometric defect. -/
noncomputable section
open Matrix
namespace C1.Control

def basis : Frame 2 2 where
  v := ![![1,0],![0,1]]
  w := fun _ => 1
  pos _ := by norm_num
  unit i := by fin_cases i <;> norm_num [Fin.sum_univ_two]
  tight := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Fin.sum_univ_two, proj, Matrix.one_apply]

theorem basis_split : basis.Split := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Frame.ov, basis, dotProduct, Fin.sum_univ_two]

theorem both_conditions_needed :
    (∃ B : Fin 2 → Mat 2, (∀ i, (B i).IsHermitian) ∧
      (∑ i, (basis.p i : ℂ) • B i) = 0 ∧ ¬ basis.Centered B ∧ basis.value B < H 2) ∧
    (∃ B : Fin 2 → Mat 2, (∀ i, (B i).IsHermitian) ∧
      (∑ i, basis.p i * quad (B i) (basis.v i)) = 0 ∧ ¬ basis.Centered B ∧ basis.value B < H 2) :=
  ⟨basis.drop_scalar_center (by norm_num [H, Fin.sum_univ_two]),
    basis.drop_matrix_center basis_split (by norm_num [H, Fin.sum_univ_two])⟩

def mixed : Frame 2 4 where
  v := ![![1,0],![0,1],![3/5,4/5],![4/5,-3/5]]
  w := fun _ => 1/2
  pos _ := by norm_num
  unit i := by
    apply Complex.ofReal_injective
    change (mass ((![![1,0],![0,1],![3/5,4/5],![4/5,-3/5]] : Fin 4 → Vec 2) i) : ℂ) = _
    rw [← dot_mass]
    fin_cases i <;> norm_num [dotProduct, Fin.sum_univ_two, Complex.star_def,map_ofNat]
  tight := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Fin.sum_univ_succ, proj, Matrix.one_apply, Complex.star_def,map_ofNat]

theorem mixed_defect : 0 < mixed.D := by
  have he : mixed.ov 0 2 = (3/5:ℝ)^2 := by
    norm_num [Frame.ov, mixed, dotProduct, Fin.sum_univ_two, norm_div]
  refine lt_of_le_of_ne mixed.D_nonneg fun hz => ?_
  have h := (mixed.D_zero (by decide)).mp hz.symm 0 2
  norm_num [he] at h

end C1.Control
