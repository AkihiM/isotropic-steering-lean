import C1.ErrorIntegralRotation

/-! The exact distributional interpolation identity for each sampled
basis, obtained by taking the two limits of the smooth identity. -/

noncomputable section
open Real MeasureTheory Set Filter Finset
open scoped Topology
namespace C1.Frame
open ErrorIntegral
variable {d n : ℕ} (F : Frame d n) (S : Finset (Fin n))

theorem boundaryPair_int {x : ℝ} (hx : 0 < x) {i j : Fin n}
    (h : F.correlation i j < 1) : IntegrableOn (F.boundaryPair S i j x) (Ioc (0:ℝ) 1) := by
  unfold IntegrableOn
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have hl : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1),
      Tendsto (fun k => F.smoothPair (shell x k) S i j t) atTop
        (𝓝 (F.boundaryPair S i j x t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact F.smoothPair_limit S hx h ht
  have hm := aestronglyMeasurable_of_tendsto_ae atTop (f := fun k =>
    F.smoothPair (shell x k) S i j)
    (fun k => (F.smoothPair_cont _ _ _ _).aestronglyMeasurable) hl
  refine (integrableOn_const (μ := volume) (s := Ioo (0:ℝ) 1) (C := F.capPair x i j)
    (by simp)).mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hl] with t ht ht'
  rw [Real.norm_eq_abs]
  exact le_of_tendsto ht'.abs (.of_forall fun k => F.smoothPair_bound S hx k h ⟨ht.1,ht.2.le⟩)

theorem pair_mass {i j : Fin n} (h : i ≠ j) :
    F.basisMass {i,j} = F.w i * F.w j * (1-F.corr i j ^ 2) := by
  rw [F.corr_eq, basisMass]
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
  exact Volume.pair F.v F.w F.unit F.tight i j h

theorem pair_on_basis (hs : 0 < Volume.prob F.v F.w S) {i j : Fin n}
    (hi : i ∈ S) (hj : j ∈ S.erase i) : F.correlation i j < 1 := by
  obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
  have hm : 0 < F.basisMass {i,j} := by
    apply lt_of_lt_of_le hs
    rw [basisMass]
    refine le_trans ?_ (single_le_sum
      (fun U _ => ite_nonneg (Volume.prob_nonneg F.v F.w F.pos U) le_rfl)
      (Finset.mem_univ S))
    rw [ite_eq_left (show ({i,j} : Finset (Fin n)) ⊆ S by simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, hi,hj])]
  rw [F.pair_mass hne.symm] at hm
  have hz := pos_of_mul_pos_right hm (mul_nonneg (F.pos i).le (F.pos j).le)
  rw [F.corr_eq] at hz
  unfold correlation
  nlinarith

variable [NeZero n]

theorem boundary_on_basis (hd : 0 < d) (hs : 0 < Volume.prob F.v F.w S)
    {x : ℝ} (hx : 0 < x) :
    1-rightTail d (F.selectedX S) x - (1-exp (-x))^d =
      ∑ i ∈ S, ∑ j ∈ S.erase i, ∫ t in Ioc (0:ℝ) 1, F.boundaryPair S i j x t := by
  have he : S.card = d := by
    by_contra h
    simp [Volume.prob, h] at hs
  have hu : S.Nonempty := card_pos.mp (he.symm ▸ hd)
  have h0 := F.smooth_zero S hx
  rw [he] at h0
  have hl := (F.smooth_one S hu x).sub h0
  simp_rw [F.smooth_ftc] at hl
  exact tendsto_nhds_unique hl (tendsto_finsetSum _ fun i hi =>
    tendsto_finsetSum _ fun j hj => F.boundaryPair_limit S hx (F.pair_on_basis S hs hi hj))

end C1.Frame
