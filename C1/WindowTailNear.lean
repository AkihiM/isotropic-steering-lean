import C1.WindowTailUnion

/-! Lower bound for a near-direction switch. The complex Gaussian is first
restricted to a disk in the direction of the displacement. Its mass is bounded
below uniformly over the center's phase. The volume-law estimate then subtracts
the competitors and both absolute errors. -/
noncomputable section
open MeasureTheory Real Filter Finset
namespace C1.WindowTail

lemma disk (c : ℂ) :
    exp (-((‖c‖ + 1)^2)) ≤ gaussianLine.real (Metric.ball c 1) := by
  have hi := (integrable_of_integral_eq_one integral_gaussian_density).integrableOn
    (s := Metric.ball c 1)
  rw [Measure.real, gaussianLine, withDensity_apply _ measurableSet_ball,
    ← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => by dsimp; positivity),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by dsimp; positivity)]
  have he : exp (-((‖c‖ + 1)^2)) =
      ∫ _z in Metric.ball c 1, exp (-((‖c‖ + 1)^2)) / π := by
    rw [setIntegral_const, Measure.real,Complex.volume_ball]
    norm_num [NNReal.coe_real_pi]
    field_simp
  conv_lhs => rw [he]
  apply setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hi measurableSet_ball
  intro z hz
  have hd : ‖c-z‖ < 1 := by rw [← dist_eq_norm,dist_comm]; exact hz
  have h : ‖z‖ ≤ ‖c‖ + 1 := (norm_le_norm_add_norm_sub c z).trans
    (add_le_add le_rfl hd.le)
  exact div_le_div_of_nonneg_right
    (exp_le_exp.mpr (neg_le_neg (pow_le_pow_left₀ (norm_nonneg _) h 2))) pi_pos.le

lemma disk_growth {a : ℂ} (ha : 0 < ‖a‖) {R t : ℝ} (hR : 0 ≤ R) (ht : 0 ≤ t) :
    ∃ c : ℂ, ‖c‖ = R ∧ ∀ z ∈ Metric.ball c 1,
      ‖a‖ + t * (R-1) ≤ ‖a + (t:ℂ) * z‖ := by
  let u := ((‖a‖⁻¹:ℝ) : ℂ) * a
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ha),inv_mul_cancel₀ ha.ne']
  have ha' : (‖a‖:ℂ) * u = a := by
    unfold u
    rw [← mul_assoc,← Complex.ofReal_mul,mul_inv_cancel₀ ha.ne',Complex.ofReal_one,one_mul]
  let c := (R : ℂ) * u
  have hc : ‖c‖ = R := by simp only [c,norm_mul,hu,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg hR]
  refine ⟨c,hc,fun z hz ↦ ?_⟩
  have he : ‖a + (t:ℂ)*c‖ = ‖a‖ + t*R := by
    rw [show a + (t:ℂ)*c = ((‖a‖ + t*R : ℝ):ℂ)*u by
      rw [Complex.ofReal_add,Complex.ofReal_mul,add_mul,ha',mul_assoc],
      norm_mul,hu,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have hcz : ‖z-c‖ ≤ 1 := by rw [← dist_eq_norm]; exact le_of_lt hz
  have hs : ‖a + (t:ℂ)*z - (a + (t:ℂ)*c)‖ ≤ t := by
    rw [add_sub_add_left_eq_sub,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg ht]
    exact mul_le_of_le_one_right ht hcz
  linarith only [hs,he,norm_le_norm_add_norm_sub (a + (t:ℂ)*z) (a + (t:ℂ)*c)]

/-- The uniform positive probability for all distances at most K. -/
theorem near {K : ℝ} (hK : 256 ≤ K) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {L w x : ℝ} {a : ℂ}, 2*K ≤ L → L ≤ x → x ≤ 2*L →
      0 ≤ w → w ≤ 1 → L*w ≤ K → ‖a‖^2 = (1-w)*x →
        ε ≤ gaussianLine.real {ζ | x + √(L*w) ≤ ‖a + (√w : ℂ)*ζ‖^2} := by
  let R := 2 + 2*√K
  refine ⟨exp (-((R+1)^2)),exp_pos _,?_⟩
  intro L w x a hL hx hx' hw hw' hs ha
  have hl : 0 < L := by linarith
  have ha' : L/2 ≤ ‖a‖^2 := by
    rw [ha]
    exact (show L/2 ≤ (1-w)*L by nlinarith).trans
      (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hw'))
  have ha0 : 0 < ‖a‖ := by nlinarith [norm_nonneg a]
  obtain ⟨c,hc,hc'⟩ := disk_growth ha0 (R := R) (by unfold R; positivity) (sqrt_nonneg w)
  refine (show exp (-((R+1)^2)) ≤ gaussianLine.real (Metric.ball c 1) by
    simpa only [hc] using disk c).trans (measureReal_mono ?_)
  intro z hz
  have hsw : √(L*w) ≤ 2*‖a‖*√w := by
    refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow, sq_sqrt hw,mul_pow]
    exact mul_le_mul_of_nonneg_right (by linarith) hw
  have hwx : x*w ≤ 2*√(L*w)*√K := by
    have hh := mul_le_mul_of_nonneg_left (sqrt_le_sqrt hs) (sqrt_nonneg (L*w))
    rw [← sq,sq_sqrt (by positivity)] at hh
    linarith only [hh,mul_le_mul_of_nonneg_right hx' hw]
  change x + √(L*w) ≤ _
  have hR : 0 ≤ R-1 := by unfold R; linarith [sqrt_nonneg K]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (hc' z hz) 2)
  have hh := mul_le_mul_of_nonneg_right hsw hR
  have hh' := sq_nonneg (√w * (R-1))
  unfold R at hh hh' ⊢
  linarith only [ha,hwx,hh,hh']

end C1.WindowTail

namespace C1.Frame
variable {d n : ℕ} [NeZero n] (F : Frame d n) (A : Fin n → Mat d) (i j : Fin n)

lemma window_switch_nonneg (S : Sets n) (g : Vec d) :
    0 ≤ F.switch A i j S g := by
  unfold switch
  split
  · exact le_max_right _ _
  · exact le_rfl

lemma window_switch {x0 : ℝ} {S : Sets n} (hS : i ∈ S) (v : Vec d)
    (hx : x0 < F.X v i) :
    let r := √(F.distance i j)
    ((if F.X v i + r ≤ F.X v j then (1:ℝ) else 0)
      - (∑ k ∈ S.erase i, if x0 < F.X v k then (1:ℝ) else 0)) * r -
      (|quad (A i) v| + |quad (A j) v|) ≤ F.switch A i j S v := by
  let r := √(F.distance i j)
  let b (k : Fin n) := if x0 < F.X v k then (1:ℝ) else 0
  let y := if F.X v i + r ≤ F.X v j then (1:ℝ) else 0
  have hn (k) : 0 ≤ b k := by unfold b; split <;> norm_num
  have hb : 0 ≤ ∑ k ∈ S.erase i, b k := sum_nonneg fun k _ ↦ hn k
  have hr : 0 ≤ r := sqrt_nonneg _
  change (y - ∑ k ∈ S.erase i, b k) * r - _ ≤ _
  by_cases hh : y ≤ ∑ k ∈ S.erase i, b k
  · exact le_trans (sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh)
      hr).trans (add_nonneg (abs_nonneg _) (abs_nonneg _)))) (F.window_switch_nonneg A i j S v)
  have hmax : F.winner S v = i := by
    by_contra he
    obtain ⟨hw,hm⟩ := F.wins (show S.Nonempty from ⟨i,hS⟩) v
    have hi : b (F.winner S v) = 1 := ite_eq_left (hx.trans_le (hm i hS))
    have hy : y ≤ 1 := by unfold y; split <;> norm_num
    exact hh (hy.trans (hi.symm.le.trans (single_le_sum (f := b) (fun k _ ↦ hn k)
      (mem_erase.mpr ⟨he,hw⟩))))
  have hy : F.X v i + r ≤ F.X v j := by
    by_contra he
    exact hh ((ite_eq_right he : y = 0).le.trans hb)
  rw [switch,ite_eq_left hmax]
  refine le_trans ?_ (le_max_left _ _)
  have h1 : y = 1 := ite_eq_left hy
  rw [h1]
  linarith only [mul_nonneg hb hr,hy,le_abs_self (quad (A i) v),neg_le_abs (quad (A j) v)]

lemma window_switch_integral {x0 : ℝ} {S : Sets n} (hS : i ∈ S)
    (g : Vec d → Vec d) (hg : Measurable g) (hx : ∀ u, x0 < F.X (g u) i)
    (hi : Integrable (fun u => quad (A i) (g u)) (gaussian d))
    (hj : Integrable (fun u => quad (A j) (g u)) (gaussian d))
    (hint : Integrable (fun u => F.switch A i j S (g u)) (gaussian d)) :
    let r := √(F.distance i j)
    ((gaussian d).real {u | F.X (g u) i + r ≤ F.X (g u) j}
      - (∑ k ∈ S.erase i, (gaussian d).real {u | x0 < F.X (g u) k})) * r -
      ((∫ u, |quad (A i) (g u)| ∂gaussian d) + (∫ u, |quad (A j) (g u)| ∂gaussian d)) ≤
      ∫ u, F.switch A i j S (g u) ∂gaussian d := by
  let r := √(F.distance i j)
  have hm (k) : Measurable (fun u => F.X (g u) k) :=
    (show Measurable (fun v ↦ F.X v k) by unfold X dotProduct; fun_prop).comp hg
  let b (k : Fin n) (u : Vec d) := if x0 < F.X (g u) k then (1:ℝ) else 0
  let y (u : Vec d) := if F.X (g u) i + r ≤ F.X (g u) j then (1:ℝ) else 0
  have he (k) : MeasurableSet {u | x0 < F.X (g u) k} := measurableSet_lt measurable_const (hm k)
  have hy : MeasurableSet {u | F.X (g u) i + r ≤ F.X (g u) j} :=
    measurableSet_le ((hm i).add measurable_const) (hm j)
  have hb (k) : Integrable (b k) (gaussian d) := (integrable_const 1).indicator (he k)
  have hiy : Integrable y (gaussian d) := (integrable_const 1).indicator hy
  have hp (k) : (∫ u, b k u ∂gaussian d) =
      (gaussian d).real {u | x0 < F.X (g u) k} := integral_indicator_one (he k)
  have hq : (∫ u, y u ∂gaussian d) =
      (gaussian d).real {u | F.X (g u) i + r ≤ F.X (g u) j} := integral_indicator_one hy
  have hs : Integrable (fun u ↦ ∑ k ∈ S.erase i, b k u) (gaussian d) :=
    integrable_finsetSum _ (fun k _ ↦ hb k)
  have hs' : Integrable (fun u ↦ (y u - ∑ k ∈ S.erase i, b k u)*r) (gaussian d) :=
    (hiy.sub hs).mul_const r
  have hc : Integrable (fun u ↦ |quad (A i) (g u)| + |quad (A j) (g u)|) (gaussian d) :=
    hi.abs.add hj.abs
  have h := integral_mono (hs'.sub hc) hint
    (fun u ↦ F.window_switch A i j hS (g u) (hx u))
  change (∫ u, (y u - ∑ k ∈ S.erase i, b k u)*r -
    (|quad (A i) (g u)| + |quad (A j) (g u)|) ∂gaussian d) ≤ _ at h
  rw [integral_sub hs' hc,integral_mul_const,integral_sub hiy hs,
    integral_finsetSum _ (fun k _ ↦ hb k),integral_add hi.abs hj.abs,hq] at h
  simpa only [hp] using h

/-- The conditional switch estimate. The inequality charges each competing
coordinate at its conditional inclusion rate, with no independence assumption. -/
theorem window_near {x0 ε C : ℝ} (g : Vec d → Vec d)
    (hg : Measurable g) (hx : ∀ u, x0 < F.X (g u) i)
    (hp : ε ≤ (gaussian d).real {u | F.X (g u) i + √(F.distance i j) ≤ F.X (g u) j})
    (hsum : (∑ k, F.w k * (1-F.ov i k) *
      (gaussian d).real {u | x0 < F.X (g u) k}) ≤ ε/2)
    (hi : Integrable (fun u => quad (A i) (g u)) (gaussian d))
    (hj : Integrable (fun u => quad (A j) (g u)) (gaussian d))
    (hcost : (∫ u, |quad (A i) (g u)| ∂gaussian d) + (∫ u, |quad (A j) (g u)| ∂gaussian d) ≤
      C * (F.size A i + F.size A j))
    (hint : ∀ S, Integrable (fun u => F.switch A i j S (g u)) (gaussian d)) :
    F.w i * (ε/2*√(F.distance i j) - C*(F.size A i + F.size A j)) ≤
      F.sampleMean (fun S u => F.switch A i j S (g u)) := by
  let r := √(F.distance i j)
  let q := (gaussian d).real {u | F.X (g u) i + r ≤ F.X (g u) j}
  let p (k) := (gaussian d).real {u | x0 < F.X (g u) k}
  let c := (∫ u, |quad (A i) (g u)| ∂gaussian d) + (∫ u, |quad (A j) (g u)| ∂gaussian d)
  calc
    _ ≤ F.w i * ((q - (∑ k, F.w k * (1-F.ov i k) * p k)) * r - c) := by
      apply mul_le_mul_of_nonneg_left _ (F.pos i).le
      exact sub_le_sub (mul_le_mul_of_nonneg_right (by unfold p q r; linarith only [hsum,hp])
        (sqrt_nonneg _)) hcost
    _ = ∑ S, F.pinnedWeight i S * ((q - ∑ k ∈ S.erase i, p k) * r - c) := by
      conv_rhs =>
        simp only [mul_sub,← mul_assoc,sum_sub_distrib,← sum_mul,F.pinned_total,F.pinned_cost]
      ring_nf
    _ ≤ _ := by
      refine sum_le_sum fun S _ ↦ ?_
      by_cases hS : i ∈ S
      · rw [pinnedWeight,ite_eq_left hS]
        exact mul_le_mul_of_nonneg_left
          (F.window_switch_integral A i j hS g hg hx hi hj (hint S))
          (Volume.prob_nonneg _ _ F.pos S)
      · rw [pinnedWeight,ite_eq_right hS,zero_mul]
        exact mul_nonneg (Volume.prob_nonneg _ _ F.pos S)
          (integral_nonneg fun u ↦ F.window_switch_nonneg A i j S (g u))

end C1.Frame
