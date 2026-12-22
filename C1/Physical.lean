import C1.Necessity
import C1.Sufficiency

/-! §2. The dependence of sufficiency on Gaussian stability is isolated in Basic. -/
noncomputable section
namespace C1

theorem fixedDimension {d : ℕ} (hd : 2 ≤ d) (h : Basic d)
    {η : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1) :
    HasLHS d η ↔ η ≤ threshold d :=
  ⟨Necessity.necessary hd, sufficiency hd h hη hη'⟩

theorem threshold_of_basic (h : ∃ d₀, ∀ d ≥ d₀, Basic d) : SteeringThreshold := by
  obtain ⟨d₀, hb⟩ := h
  refine ⟨max 2 d₀, fun d hd => ?_⟩
  have : NeZero d := ⟨by omega⟩
  have hd2 : 2 ≤ d := by omega
  have hB := hb d (by omega)
  exact ⟨gaussianSphere d, gaussianSphere_uniform d, fun η hη hη' =>
    ⟨fixedDimension hd2 hB hη hη', fun ht =>
      gaussian_parent (basic_to_dual hd2 hB hη ht) hη hη'⟩⟩

theorem threshold_of_stability (h : GaussianStability) : SteeringThreshold :=
  threshold_of_basic (stability_basic h)

theorem qubit_threshold : threshold 2 = 1 / 2 := by norm_num [threshold, H, Fin.sum_univ_two]
theorem qutrit_threshold : threshold 3 = 5 / 12 := by norm_num [threshold, H, Fin.sum_univ_succ]

theorem qubit_obstruction : ¬ HasLHS 2 (3 / 5) := by
  intro h
  have hh := Necessity.necessary (by decide : 2 ≤ 2) h
  rw [qubit_threshold] at hh
  norm_num at hh

end C1
