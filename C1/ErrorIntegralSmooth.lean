import C1.ErrorIntegralMix

/-! Smooth interpolation at fixed sampled columns. No density on the set of
all sampled coordinates, or uniform lower bound on a Gram determinant, is used. -/

noncomputable section
open Real MeasureTheory Set Matrix Finset
open scoped Topology
namespace C1.Frame
open ErrorIntegral
variable {d n : ℕ} (F : Frame d n) (T : Test) (S : Finset (Fin n))

def smoothValue (t : ℝ) : ℝ :=
  ∫ g, T.prodTest S (Test.probe (F.mix t) g) ∂gaussian (d+n)

lemma smoothValue_cont : Continuous (F.smoothValue T S) := by
  apply continuous_of_dominated (bound := fun _ => 1)
  · intro t; apply Continuous.aestronglyMeasurable; fun_prop
  · intro t; exact .of_forall fun g => by rw [Real.norm_eq_abs]; exact T.prod_le _ _
  · exact integrable_const _
  · refine .of_forall fun g => ?_
    apply (T.cont_prodTest S).comp
    apply continuous_pi
    intro i
    simp only [mix_probe]
    fun_prop

lemma smoothValue_deriv {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (F.smoothValue T S)
      (∑ i ∈ S, ∫ g, T.active (S.erase i) (F.mix t) i (F.velocity t i) g ∂gaussian (d+n)) t := by
  obtain ⟨a,ha,hat⟩ := exists_between ht.1
  obtain ⟨b,htb,hb⟩ := exists_between ht.2
  let B (i : Fin n) (g : Vec (d+n)) := T.K *
    ((2*√a)⁻¹ * ‖Test.probe (F.mix 1) g i‖ + (2*√(1-b))⁻¹ * ‖Test.probe (F.mix 0) g i‖)
  let D (r : ℝ) (g : Vec (d+n)) :=
    ∑ i ∈ S, T.active (S.erase i) (F.mix r) i (F.velocity r i) g
  have hi (i) (_ : i ∈ S) := T.int_active (S.erase i) (F.mix t) i (F.velocity t i)
  rw [← integral_finsetSum S hi]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gaussian (d+n))
    (F := fun y g => T.prodTest S (Test.probe (F.mix y) g)) (F' := D)
    (bound := fun g => ∑ i ∈ S, B i g) (Icc_mem_nhds hat htb)
    (.of_forall fun _ => by apply Continuous.aestronglyMeasurable; fun_prop)
    (int_bdd (by fun_prop) (T.prod_le S <| Test.probe (F.mix t) ·))
    (integrable_finsetSum S hi).aestronglyMeasurable ?_ ?_ ?_).2
  · refine .of_forall fun g r hr => ?_
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    exact (T.active_le _ _ _ _ _).trans (mul_le_mul_of_nonneg_left
      (F.velocity_bound ha hb hr g i) T.K0)
  · exact integrable_finsetSum S fun i _ => (((int_linear (F.mix 1 i)).const_mul _).add
      ((int_linear (F.mix 0 i)).const_mul _)).const_mul _
  · refine .of_forall fun g r hr => ?_
    exact T.prod_deriv S (p := fun y => Test.probe (F.mix y) g)
      (p' := Test.probe (F.velocity r) g)
      (F.mix_deriv ⟨ha.trans_le hr.1, hr.2.trans_lt hb⟩ g)

def pairTest (i j : Fin n) (p : Fin n → ℂ) : ℝ :=
  T.prodTest ((S.erase i).erase j) p *
    pairing (T.grad (p j)) ((star (F.v j) ⬝ᵥ F.v i) * T.grad (p i)) / 4

lemma pairTest_le (i j : Fin n) (p : Fin n → ℂ) :
    |F.pairTest T S i j p| ≤ T.K * (‖star (F.v j) ⬝ᵥ F.v i‖ * T.K) / 4 := by
  rw [pairTest, abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
  refine div_le_div_of_nonneg_right ((mul_le_of_le_one_left (abs_nonneg _) (T.prod_le _ _)).trans
    ((abs_pairing _ _).trans ?_)) (by norm_num)
  rw [norm_mul]
  exact mul_le_mul (T.grad_bound _)
    (mul_le_mul_of_nonneg_left (T.grad_bound _) (norm_nonneg _)) (by positivity) T.K0

@[fun_prop] lemma pairTest_cont (i j : Fin n) : Continuous (F.pairTest T S i j) := by
  unfold pairTest pairing
  fun_prop

def smoothPair (i j : Fin n) (t : ℝ) : ℝ :=
  ∫ g, F.pairTest T S i j (Test.probe (F.mix t) g) ∂gaussian (d+n)

lemma smoothPair_cont (i j : Fin n) : Continuous (F.smoothPair T S i j) := by
  apply continuous_of_dominated (bound := fun _ => T.K * (‖star (F.v j) ⬝ᵥ F.v i‖ * T.K) / 4)
  · intro t; apply Continuous.aestronglyMeasurable; fun_prop
  · intro t; exact .of_forall fun g => by rw [Real.norm_eq_abs]; exact F.pairTest_le _ _ _ _ _
  · exact integrable_const _
  · refine .of_forall fun g => ?_
    apply (F.pairTest_cont T S i j).comp
    apply continuous_pi
    intro k
    simp only [mix_probe]
    fun_prop

lemma smoothPair_eq_cross {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) {i j : Fin n} (hij : j ≠ i) :
    F.smoothPair T S i j t = ∫ g, T.cross (S.erase i) (F.mix t) i j (F.velocity t i) g
      ∂gaussian (d+n) := by
  refine integral_congr_ae (.of_forall fun g => ?_)
  have he : Test.probe (F.mix t) (F.velocity t i) j = (star (F.v j) ⬝ᵥ F.v i) / 2 := by
    rw [Test.probe, mix_velocity _ ht, ite_eq_right hij]
  simp only [pairTest, Test.cross, he, pairing]
  rw [div_mul_eq_mul_div, ← mul_div_assoc, Complex.div_ofNat_re]
  ring

theorem smooth_diff {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (F.smoothValue T S)
      (∑ i ∈ S, ∑ j ∈ S.erase i, F.smoothPair T S i j t) t := by
  refine (F.smoothValue_deriv T S ht).congr_deriv (sum_congr rfl fun i _ => ?_)
  rw [T.price _ _ _ _ (by rw [mix_velocity _ ht, ite_eq_left rfl])]
  exact sum_congr rfl fun j hj => (F.smoothPair_eq_cross T S ht (mem_erase.mp hj).1).symm

theorem smooth_ftc :
    F.smoothValue T S 1 - F.smoothValue T S 0 =
      ∑ i ∈ S, ∑ j ∈ S.erase i, ∫ t in Ioc (0:ℝ) 1, F.smoothPair T S i j t := by
  let A (i : Fin n) (t : ℝ) := ∑ j ∈ S.erase i, F.smoothPair T S i j t
  have ha (i j : Fin n) : IntegrableOn (F.smoothPair T S i j) (Ioc (0:ℝ) 1) :=
    ((F.smoothPair_cont T S i j).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  have hb (i : Fin n) : IntegrableOn (A i) (Ioc (0:ℝ) 1) :=
    integrable_finsetSum _ fun j _ => ha i j
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (f' := fun t => ∑ i ∈ S, A i t)
    (F.smoothValue_cont T S).continuousOn (fun _ => F.smooth_diff T S)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (integrable_finsetSum _ fun i _ => hb i)),
    intervalIntegral.integral_of_le zero_le_one, integral_finsetSum S (fun i _ => hb i)]
  exact sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => ha i j)

end C1.Frame
