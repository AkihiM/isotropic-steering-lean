import C1.ErrorIntegralShell

/-! Evaluation of the two endpoints of the smooth interpolation. -/

noncomputable section
open MeasureTheory Set Real Filter Finset
open scoped Topology
namespace C1
open ErrorIntegral
variable {d n : ℕ}

theorem block_preserves (d n : ℕ) :
    MeasurePreserving (headBlock (d := d) (n := n)) (gaussian (d+n)) (gaussian d) ∧
    MeasurePreserving (tailBlock (d := d) (n := n)) (gaussian (d+n)) (gaussian n) := by
  have hpi (A : Fin d → Set ℂ) (B : Fin n → Set ℂ) :
      (gaussian (d+n)) (Set.univ.pi (Fin.append A B)) =
        (∏ i, gaussianLine (A i)) * (∏ j, gaussianLine (B j)) := by
    rw [gaussian, Measure.pi_pi, Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]
  have hh : Measurable (headBlock (d := d) (n := n)) := by unfold headBlock; fun_prop
  have ht : Measurable (tailBlock (d := d) (n := n)) := by unfold tailBlock; fun_prop
  refine ⟨⟨hh, Eq.symm (Measure.pi_eq fun A hA => ?_)⟩, ⟨ht, Eq.symm (Measure.pi_eq fun B hB => ?_)⟩⟩
  · have he : headBlock (n := n) ⁻¹' (Set.univ.pi A) =
        Set.univ.pi (Fin.append A (fun _ : Fin n => Set.univ)) := by
      ext g
      simp only [Set.mem_preimage, Set.mem_univ_pi, headBlock]
      constructor
      · intro h k
        refine Fin.addCases ?_ ?_ k
        · intro i; simpa only [Fin.append_left] using h i
        · intro j; simp
      · intro h i; simpa only [Fin.append_left] using h (Fin.castAdd n i)
    rw [Measure.map_apply hh (MeasurableSet.univ_pi hA), he, hpi]
    simp
  · have he : tailBlock (d := d) ⁻¹' (Set.univ.pi B) =
        Set.univ.pi (Fin.append (fun _ : Fin d => Set.univ) B) := by
      ext g
      simp only [Set.mem_preimage, Set.mem_univ_pi, tailBlock]
      constructor
      · intro h k
        refine Fin.addCases ?_ ?_ k
        · intro i; simp
        · intro j; simpa only [Fin.append_right] using h j
      · intro h j; simpa only [Fin.append_right] using h (Fin.natAdd d j)
    rw [Measure.map_apply ht (MeasurableSet.univ_pi hB), he, hpi]
    simp

namespace ErrorIntegral

lemma prod_accept (x : ℝ) (p : Fin n → ℂ) (S : Finset (Fin n)) :
    (∏ l ∈ S, if ‖p l‖^2 ≤ x then (1:ℝ) else 0) =
      if ∀ l ∈ S, ‖p l‖^2 ≤ x then 1 else 0 := by
  classical
  split
  next h => exact prod_eq_one fun l hl => ite_eq_left (h l hl)
  next h =>
    push Not at h
    obtain ⟨l,hl,hh⟩ := h
    exact prod_eq_zero hl (ite_eq_right (not_le.mpr hh))

lemma shell_prod_limit (x : ℝ) (p : Fin n → ℂ) (S : Finset (Fin n)) :
    Tendsto (fun k => (shell x k).prodTest S p) atTop
      (𝓝 (if ∀ l ∈ S, ‖p l‖^2 ≤ x then 1 else 0)) := by
  rw [← prod_accept]
  exact tendsto_finsetProd _ fun l _ => shell_limit x (p l)

theorem independent_disks {x : ℝ} (hx : 0 ≤ x) (S : Finset (Fin n)) :
    (gaussian n).real {g | ∀ i ∈ S, ‖g i‖^2 ≤ x} = (1-exp (-x))^S.card := by
  let s (i : Fin n) : Set ℂ := if i ∈ S then {z | ‖z‖^2 ≤ x} else Set.univ
  have he : {g : Vec n | ∀ i ∈ S, ‖g i‖^2 ≤ x} = Set.univ.pi s := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, s]
    constructor
    · intro h i
      split
      next hi => exact h i hi
      exact Set.mem_univ _
    intro h i hi
    simpa [hi] using h i
  rw [he, measureReal_def, gaussian, Measure.pi_pi]
  have hv (i : Fin n) : gaussianLine (s i) =
      if i ∈ S then ENNReal.ofReal (1-exp (-x)) else 1 := by
    by_cases h : i ∈ S <;> simp [s, h, gaussianLine_cdf hx]
  simp_rw [hv]
  rw [Finset.prod_ite_mem_eq, prod_const, ENNReal.toReal_pow, ENNReal.toReal_ofReal
    (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hx)))]

end ErrorIntegral

namespace Frame
variable (F : Frame d n) (S : Finset (Fin n))

theorem smooth_limit (t x : ℝ) :
    Tendsto (fun k => F.smoothValue (shell x k) S t) atTop
      (𝓝 ((gaussian (d+n)).real {g | ∀ i ∈ S, ‖Test.probe (F.mix t) g i‖^2 ≤ x})) := by
  classical
  let A := {g : Vec (d+n) | ∀ i ∈ S, ‖Test.probe (F.mix t) g i‖^2 ≤ x}
  have hm : MeasurableSet A := by
    unfold A
    simp_rw [Set.ofPred_forall]
    refine .iInter fun i => .iInter fun _ => measurableSet_le ?_ measurable_const
    fun_prop
  have he : (gaussian (d+n)).real A = ∫ g, A.indicator (fun _ => (1:ℝ)) g ∂gaussian (d+n) := by
    rw [integral_indicator hm, setIntegral_const]
    simp
  rw [he]
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
  · intro k; apply Continuous.aestronglyMeasurable; fun_prop
  · exact integrable_const _
  · intro k; exact .of_forall fun g => by rw [Real.norm_eq_abs]; exact (shell _ _).prod_le _ _
  · refine .of_forall fun g => ?_
    simpa only [A, Set.indicator_apply, Set.mem_ofPred_eq] using!
      shell_prod_limit x (Test.probe (F.mix t) g) S

theorem smooth_zero {x : ℝ} (hx : 0 < x) :
    Tendsto (fun k => F.smoothValue (shell x k) S 0) atTop (𝓝 ((1-exp (-x))^S.card)) := by
  have hm : MeasurableSet {z : Vec n | ∀ i ∈ S, ‖z i‖^2 ≤ x} := by
    simp_rw [Set.ofPred_forall]
    exact .iInter fun i => .iInter fun _ => measurableSet_le (by fun_prop) measurable_const
  have he := F.smooth_limit S 0 x
  simp only [mix_probe, sqrt_zero, sub_zero, sqrt_one, Complex.ofReal_zero, Complex.ofReal_one,
    zero_mul, zero_add, one_mul] at he
  rw [← independent_disks hx.le, ← (block_preserves d n).2.measureReal_preimage
    hm.nullMeasurableSet]
  exact he

variable [NeZero n]

theorem smooth_one (hS : S.Nonempty) (x : ℝ) :
    Tendsto (fun k => F.smoothValue (shell x k) S 1) atTop
      (𝓝 (1-rightTail d (F.selectedX S) x)) := by
  have hm : MeasurableSet {g | x < F.selectedX S g} := by
    apply measurableSet_lt measurable_const
    unfold selectedX X dotProduct
    have h := F.winner_measurable S
    fun_prop
  have he := F.smooth_limit S 1 x
  have hEq : {g | ∀ i ∈ S, ‖Test.probe (F.mix 1) g i‖^2 ≤ x} =
      headBlock (n := n) ⁻¹' {g | x < F.selectedX S g}ᶜ := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff, not_lt, mix_probe,
      sqrt_one, sub_self, sqrt_zero, Complex.ofReal_zero, Complex.ofReal_one,
      zero_mul, one_mul, add_zero]
    have h := F.wins hS (headBlock g)
    exact ⟨fun ht => ht _ h.1, fun ht i hi => (h.2 i hi).trans ht⟩
  rw [hEq, (block_preserves d n).1.measureReal_preimage hm.compl.nullMeasurableSet,
    measureReal_compl hm, probReal_univ] at he
  exact he

end Frame
end C1
