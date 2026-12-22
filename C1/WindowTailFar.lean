import C1.WindowTailUnion

/-! Lower bound for the far-direction event at a fixed high coordinate. -/
noncomputable section
open MeasureTheory Real Filter Finset
namespace C1.Frame
open WindowTail
variable {d n : ℕ} [NeZero n] (F : Frame d n)

lemma selectedX_measurable (S : Sets n) : Measurable (F.selectedX S) := by
  let f (i : Fin n) (g : Vec d) := F.X g i
  have hf (j) : Measurable (f j) := by unfold f X dotProduct; fun_prop
  have hw := F.winner_measurable S
  have he : (fun g => ∑ j, if F.winner S g = j then f j g else 0) = F.selectedX S := by
    funext g; simp [selectedX, f]
  rw [← he]
  exact Finset.measurable_fun_sum _ fun j _ => Measurable.ite
    (measurableSet_eq_fun hw measurable_const) (hf j) measurable_const

lemma gapAt_measurable (i : Fin n) (S T : Sets n) :
    Measurable (F.gapAt i S T) := by
  unfold gapAt spread
  exact Measurable.ite (measurableSet_eq_fun (F.winner_measurable T) measurable_const)
    (Measurable.ite (measurableSet_le ((F.selectedX_measurable S).add measurable_const)
      (F.selectedX_measurable T)) measurable_const measurable_const)
    measurable_const

lemma gapAt_nonneg (i : Fin n) (S T : Sets n) (u : Vec d) : 0 ≤ F.gapAt i S T u := by
  unfold gapAt spread
  split_ifs <;> norm_num

lemma gapAt_window (i : Fin n) {x : ℝ} {S T : Sets n} (hS : S.Nonempty)
    (hi : i ∈ T) (v : Vec d) (hx : x+1 ≤ F.X v i) :
    1 - (∑ j ∈ S, if x < F.X v j then (1:ℝ) else 0)
      - (∑ j ∈ T.erase i, if x < F.X v j then (1:ℝ) else 0) ≤ F.gapAt i S T v := by
  let b (j : Fin n) := if x < F.X v j then (1:ℝ) else 0
  have hn (j) : 0 ≤ b j := by unfold b; split <;> norm_num
  have hSn : 0 ≤ ∑ j ∈ S, b j := sum_nonneg fun j _ ↦ hn j
  have hTn : 0 ≤ ∑ j ∈ T.erase i, b j := sum_nonneg fun j _ ↦ hn j
  have hz := F.gapAt_nonneg i S T v
  change 1 - (∑ j ∈ S, b j) - (∑ j ∈ T.erase i, b j) ≤ _
  have hbad (A : Sets n) (j) (hj : j ∈ A) (he : x < F.X v j) : 1 ≤ ∑ k ∈ A, b k := by
    have hb : b j = 1 := ite_eq_left he
    exact hb.symm.le.trans (single_le_sum (f := b) (fun k _ ↦ hn k) hj)
  obtain ⟨hw,hmax⟩ := F.wins (show T.Nonempty from ⟨i,hi⟩) v
  by_cases he : F.winner T v = i
  · by_cases hs : F.X v (F.winner S v) ≤ x
    · have hh : F.selectedX S v + 1 ≤ F.selectedX T v := by
        unfold selectedX
        rw [he]
        linarith
      rw [gapAt,ite_eq_left he,spread,ite_eq_left hh]
      linarith
    · linarith only [hz,hTn,hbad S _ (F.wins hS v).1 (not_le.mp hs)]
  · have hgt : x < F.X v (F.winner T v) := by linarith [hmax i hi]
    linarith only [hz,hSn,hbad (T.erase i) _ (mem_erase.mpr ⟨he,hw⟩) hgt]

lemma gapAt_integral (i : Fin n) {x : ℝ} {S T : Sets n} (hS : S.Nonempty)
    (hi : i ∈ T) (g : Vec d → Vec d) (hg : Measurable g)
    (hx : ∀ u, x+1 ≤ F.X (g u) i) :
    1 - (∑ j ∈ S, (gaussian d).real {u | x < F.X (g u) j})
      - (∑ j ∈ T.erase i, (gaussian d).real {u | x < F.X (g u) j}) ≤
        ∫ u, F.gapAt i S T (g u) ∂gaussian d := by
  let b (j : Fin n) (u : Vec d) := if x < F.X (g u) j then (1:ℝ) else 0
  have he (j) : MeasurableSet {u | x < F.X (g u) j} := by
    refine measurableSet_lt measurable_const ((show Measurable (fun v ↦ F.X v j) by
      unfold X dotProduct; fun_prop).comp hg)
  have hb (j) : Integrable (b j) (gaussian d) := by
    exact (integrable_const 1).indicator (he j)
  have hp (j) : (∫ u, b j u ∂gaussian d) = (gaussian d).real {u | x < F.X (g u) j} :=
    integral_indicator_one (he j)
  have hs (A : Sets n) : Integrable (fun u ↦ ∑ j ∈ A, b j u) (gaussian d) :=
    integrable_finsetSum A (fun j _ ↦ hb j)
  have hs' : Integrable (fun u ↦ 1 - ∑ j ∈ S, b j u) (gaussian d) :=
    (integrable_const 1).sub (hs S)
  have hu : Integrable (fun u ↦ F.gapAt i S T (g u)) (gaussian d) := by
    refine Integrable.of_bound ((F.gapAt_measurable i S T).comp hg).aestronglyMeasurable
      1 (ae_of_all _ (fun u ↦ ?_))
    unfold gapAt spread
    split_ifs <;> norm_num
  have h := integral_mono (hs'.sub (hs (T.erase i))) hu
    (fun u ↦ F.gapAt_window i hS hi (g u) (hx u))
  change (∫ u, 1 - (∑ j ∈ S, b j u) - ∑ j ∈ T.erase i, b j u ∂gaussian d) ≤ _ at h
  rw [integral_sub hs' (hs (T.erase i)),integral_sub (integrable_const _) (hs S),
    integral_finsetSum _ (fun i _ ↦ hb i),integral_finsetSum _ (fun i _ ↦ hb i)] at h
  simpa only [hp,integral_const,probReal_univ,one_smul] using h

/-- Conditional two-basis estimate. Only the one-coordinate upper tails
and the pinned threshold are needed, without any independence of coordinates. -/
theorem window_far {K B : ℝ} (hK : 256 ≤ K) (hB : 8 ≤ B) :
    ∀ᶠ d : ℕ in atTop, ∀ {n : ℕ} [NeZero n] (F : Frame d n) (i : Fin n) (g : Vec d → Vec d),
      Measurable g → (∀ u, log d + B + 1 ≤ F.X (g u) i) →
      F.WindowLaw (fun j => (gaussian d).real {u | log d+B < F.X (g u) j}) B i →
      F.w i * F.misses K i / 2 ≤ ∑ S, Volume.prob F.v F.w S *
        ∑ T, Volume.prob F.v F.w T * ∫ u, F.gapAt i S T (g u) ∂gaussian d := by
  filter_upwards [window_requirements hK hB] with d hh n hn F i g hg hx h
  obtain ⟨hd,h4,hBL,hKL,hcost⟩ := hh
  let p (j) := (gaussian d).real {u | log d+B < F.X (g u) j}
  have hp (j) : 0 ≤ p j := measureReal_nonneg
  let P := Volume.prob F.v F.w
  have hP (S) : 0 ≤ P S := Volume.prob_nonneg _ _ F.pos S
  let I (S T) := ∫ u, F.gapAt i S T (g u) ∂gaussian d
  have hI (S T) : 0 ≤ P S * (P T * I S T) := mul_nonneg (hP S) (mul_nonneg (hP T)
    (integral_nonneg fun u ↦ F.gapAt_nonneg i S T (g u)))
  by_cases hm : 0 < F.misses K i
  · refine (F.joint_cost i K p hm ((add_le_add
      (F.window_included p hp h (by linarith) h4 hBL hd)
      (F.window_omitted p hp h (by linarith) h4 hBL hd hKL hm)).trans hcost)).trans ?_
    apply sum_le_sum
    intro S _
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro T _
    by_cases hS : S.Nonempty
    · by_cases hs : S ⊆ (F.closeSet K i)ᶜ
      · by_cases hi : i ∈ T
        · rw [restrictedWeight,ite_eq_left hs,pinnedWeight,ite_eq_left hi]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (F.gapAt_integral i hS hi g hg hx) (hP T)) (hP S)
        · rw [pinnedWeight,ite_eq_right hi,zero_mul,mul_zero]
          exact hI S T
      · rw [restrictedWeight,ite_eq_right hs,zero_mul]
        exact hI S T
    · rw [not_nonempty_iff_eq_empty.mp hS]
      simp [restrictedWeight,Volume.prob,hd.ne]
  · refine le_trans (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (F.pos i).le (not_lt.mp hm)) (by norm_num)) ?_
    exact sum_nonneg fun S _ ↦ by rw [mul_sum]; exact sum_nonneg fun T _ ↦ hI S T

end C1.Frame
