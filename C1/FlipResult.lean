import C1.FlipIntegral

/-! Removal of shifts and restoration of scale for the winning score,
conditional only on the remaining-sample small-maximum estimate. -/
noncomputable section
open Real MeasureTheory Matrix Finset
namespace C1.Frame
open ErrorIntegral
variable {d n : ℕ} [NeZero n] (F : Frame d n) (A : Fin n → Mat d)

lemma change_eq (hA : F.Centered A) (i : Fin n) (z : ℂ) :
    (∫ g, ∑ S, F.changeValue i z (fun g => quad (A i) (pin (F.v i) z g)) S g ∂gaussian d) /
        F.w i =
      F.pinnedY A i z / F.w i -
        F.cleanMean i (‖z‖^2) (fun g => quad (A i) (pin (F.v i) z g)) := by
  let f := fun g => quad (A i) (pin (F.v i) z g)
  have hf : Integrable f (gaussian d) := pin_quad_int _ (hA.1 i) _ _
  have hi (S) : Integrable (F.changeValue i z f S) (gaussian d) :=
    ((hf.indicator (F.winSet_meas _ _ _)).sub
      (hf.indicator (F.clean_meas _ _ _))).const_mul _
  rw [integral_finsetSum _ (fun S _ => hi S),cleanMean,← sub_div]
  unfold pinnedY pinnedMean sampleMean
  rw [← sum_sub_distrib]
  refine congrArg (fun r => r / F.w i) (sum_congr rfl fun S _ => ?_)
  unfold changeValue
  rw [integral_const_mul,integral_sub (hf.indicator (F.winSet_meas _ _ _))
    (hf.indicator (F.clean_meas _ _ _)),integral_indicator (F.clean_meas _ _ _),mul_sub]
  have he : (F.winSet i z S).indicator f =
      fun g => F.onWin i (quad (A i)) S (pin (F.v i) z g) := by
    funext g
    by_cases h : F.winner S (pin (F.v i) z g) = i <;> simp [winSet,h,f,onWin]
  rw [he]

lemma weighted_sum (hd : 2 ≤ d) (hL : 2 ≤ log d)
    {c C : ℝ} (hC : 0 < C) (h : F.FlipSmall c C)
    (i : Fin n) (z : ℂ) (hz : 0 < ‖z‖^2)
    {f : Vec d → ℝ} {N : ℝ} (hn : 0 ≤ N) (hf : Integrable f (gaussian d))
    (hm : ∀ u : Vec d, mass u = 1 → ∀ a : ℂ,
      Tie.RMS (fun g => f (pin u a g)) (N * (1 + ‖a‖^2))) :
    |∫ g, ∑ S, F.changeValue i z f S g ∂gaussian d| / F.w i ≤
      (C * exp (-c * m d (‖z‖^2)) * N) * 72 *
        (flipConstant * (1+m d (‖z‖^2)) * delta d (‖z‖^2) * √(F.defect i)) := by
  have hc : 0 ≤ (C * exp (-c * m d (‖z‖^2)) * N) := by positivity
  let t := fun j => F.compressedWeight i j * flipRate d (‖z‖^2) (F.corr i j)
  have ht (j) : 0 ≤ t j := by
    have hh : 0 ≤ F.corr i j := sqrt_nonneg _
    apply mul_nonneg (mul_nonneg (F.pos j).le (sub_nonneg.mpr (F.ov_le_one i j)))
    unfold flipRate; split <;> positivity
  have hu := (sum_le_sum_of_subset_of_nonneg (subset_univ (F.rivals i))
    (fun j _ _ => ht j)).trans (F.flip_row hd hL hz i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by positivity))
  rw [div_le_iff₀ (F.pos i)]
  refine (F.charge_integral hd i z hz hf).trans ?_
  rw [mul_sum,sum_mul]
  refine sum_le_sum fun j hj => ?_
  have hij := (mem_filter.mp hj).2
  refine (mul_le_mul_of_nonneg_left (F.weighted_single hd hC h hij z hz hn hf hm)
    (F.pairMass_pos hij).le).trans_eq ?_
  rw [F.pairMass_weight]; unfold t; ring

lemma flip_sum_eta (hd : 2 ≤ d) (hL : 2 ≤ log d) (hA : F.Centered A)
    {c C : ℝ} (hC : 0 < C) (h : F.FlipSmall c C)
    (i : Fin n) (z : ℂ) (hz : 0 < ‖z‖^2) :
    |F.pinnedY A i z / F.w i -
        F.cleanMean i (‖z‖^2) (fun g => quad (A i) (pin (F.v i) z g))| ≤
      F.flipFactor A i z c C * 72 *
        (flipConstant * (1+m d (‖z‖^2)) * delta d (‖z‖^2) * √(F.defect i)) := by
  rw [← F.change_eq A hA,abs_div,abs_of_pos (F.pos i)]
  have hn := F.size_nonneg A i
  exact F.weighted_sum hd hL hC h i z hz
    (by positivity : 0 ≤ 100 * ((1 + |‖z‖^2-log d|)*F.size A i))
    (pin_quad_int _ (hA.1 i) _ _) (F.pin_twice_rms A hA (by linarith) i z)

theorem flip_of_small (hd : 2 ≤ d) (hL : 2 ≤ log d) (hA : F.Centered A)
    {c C : ℝ} (hC : 0 < C) (h : F.FlipSmall c C) :
    F.FlipEstimate A c (7200*C*flipConstant) := by
  intro i z hz
  let x := ‖z‖^2
  have hm : 0 ≤ m d x := by unfold m; positivity
  have hk : 0 < flipConstant := by linarith [flipConstant_ge]
  have hn := F.size_nonneg A i
  have hδ := delta_nonneg hd hz.le
  have h1 : 1 + m d x ≤ (1+m d x)^4 * (1+(1+x)/√(d:ℝ)) := by
    have h2 : 0 ≤ x := hz.le
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right
      (by positivity : 0 ≤ (1+x)/√(d:ℝ))))
    exact le_self_pow₀ (by linarith) (by decide)
  let M := 7200*C*flipConstant*(F.size A i * √(F.defect i)) *
    (exp (-c*m d x) * (1+|x-log d|) * delta d x)
  have hM : 0 ≤ M := by
    have : 0 ≤ delta d x := hδ
    unfold M; positivity
  refine (F.flip_sum_eta A hd hL hA hC h i z hz).trans ?_
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h1 hM).trans_eq ?_)
  · unfold M flipFactor x; ring
  · unfold M envelope x; ring

end C1.Frame
