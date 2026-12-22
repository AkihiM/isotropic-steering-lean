import C1.HaarScore

/-!
Independent control cases. Duplicating one coordinate destroys the harmonic
maximum in dimension two. The normalized Haar average for a pure qubit
is exactly three quarters, while the unnormalized Gaussian average is 3/2.
-/
noncomputable section
open MeasureTheory
namespace C1

theorem gaussian_qubit_control :
    (∫ g, Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 2 => ‖g i‖ ^ 2) ∂gaussian 2) =
      3 / 2 := by
  rw [gaussian_max_mean]
  norm_num [H, Fin.sum_univ_two]

theorem gaussian_duplicate_control :
    (∫ g, Finset.univ.sup' Finset.univ_nonempty (fun _ : Fin 2 => ‖g 0‖ ^ 2) ∂gaussian 2) <
      H 2 := by
  have h (g : Vec 2) : Finset.univ.sup' Finset.univ_nonempty
      (fun _ : Fin 2 => ‖g 0‖ ^ 2) = ‖g 0‖ ^ 2 := by
    exact le_antisymm (Finset.sup'_le _ _ fun _ _ => le_rfl)
      (Finset.le_sup' (fun _ : Fin 2 => ‖g 0‖ ^ 2) (Finset.mem_univ 0))
  simp_rw [h, integral_gaussian_coord]
  norm_num [H, Fin.sum_univ_two]

theorem basis_qubit_control :
    (∫ U, Necessity.score (proj (Pi.single 0 1 : Vec 2)) U ∂basisLaw 2) = 3 / 4 := by
  rw [Necessity.pure_score_mean _ (by norm_num [mass, Fin.sum_univ_two, Pi.single_apply])]
  norm_num [H, Fin.sum_univ_two]

end C1

