import C1.Sample

/-! §5. The near-direction argument, from individual switching estimates
to an estimate uniform over the frame and all perturbations. -/
noncomputable section
open MeasureTheory Matrix Finset
namespace C1
def phi (u : ℝ) := u * min u 1

lemma phi_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ phi u :=
  mul_nonneg hu (le_min hu zero_le_one)

lemma absorb_linear {a C u r : ℝ} (ha : 0 < a) (hC : 0 ≤ C) (hu : 0 ≤ u)
    (hr : r ≤ 1) :
    C * r * u ≤ a / 4 * r ^ 2 + (C + C^2 / a) * phi u := by
  rcases le_total u 1 with h|h
  · rw [phi, min_eq_left h]
    have hh := sq_nonneg (a * r - 2 * C * u)
    field_simp
    nlinarith only [hh, mul_nonneg (mul_nonneg ha.le hC) (sq_nonneg u)]
  · rw [phi, min_eq_right h, mul_one]
    have ht := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC hr) hu
    exact ht.trans (le_add_of_nonneg_of_le (by positivity)
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hu))

namespace Frame
variable {d n : ℕ} (F : Frame d n)

def distance (i j : Fin n) := Real.log d * (1 - F.ov i j)
def closeSet (K : ℝ) (i : Fin n) := univ.filter fun j => F.distance i j ≤ K
def nearWeight (K : ℝ) (i j : Fin n) :=
  if F.distance i j ≤ K then Real.sqrt (min 1 (F.distance i j)) else 0
def nearRow (K : ℝ) (i : Fin n) :=
  ∑ j, F.w j * F.ov i j * F.nearWeight K i j ^ 2
def nearD (K : ℝ) := ∑ i, F.p i * F.nearRow K i
def joint (i j : Fin n) := F.p i * (F.w j * F.ov i j)

lemma joint_symm (i j : Fin n) : F.joint i j = F.joint j i := by
  rw [joint, joint, F.ov_symm i j, p, p]; ring

lemma joint_row (i : Fin n) : ∑ j, F.joint i j = F.p i := by
  simp only [joint, ← mul_sum, F.ov_total, mul_one]

lemma joint_col (j : Fin n) : ∑ i, F.joint i j = F.p j := by
  simp_rw [fun i => F.joint_symm i j]
  exact F.joint_row j

lemma nearWeight_nonneg (K : ℝ) (i j : Fin n) : 0 ≤ F.nearWeight K i j := by
  unfold nearWeight; split <;> positivity

lemma nearWeight_le (K : ℝ) (i j : Fin n) : F.nearWeight K i j ≤ 1 := by
  unfold nearWeight
  split
  · exact Real.sqrt_le_one.mpr (min_le_left _ _)
  · exact zero_le_one

variable [NeZero d]
lemma distance_nonneg (i j : Fin n) : 0 ≤ F.distance i j :=
  mul_nonneg (Real.log_nonneg (by exact_mod_cast NeZero.pos d))
    (sub_nonneg.mpr (F.ov_le_one i j))

lemma joint_nonneg (i j : Fin n) : 0 ≤ F.joint i j :=
  mul_nonneg (F.p_pos i).le (mul_nonneg (F.pos j).le (F.ov_nonneg i j))

lemma nearD_nonneg (K : ℝ) : 0 ≤ F.nearD K :=
  sum_nonneg fun i _ => mul_nonneg (F.p_pos i).le
    (sum_nonneg fun j _ => mul_nonneg (mul_nonneg (F.pos j).le (F.ov_nonneg i j)) (sq_nonneg _))

variable [NeZero n] (B : Fin n → Mat d)

def switch (i j : Fin n) (S : Sets n) (g : Vec d) : ℝ :=
  if F.winner S g = i then
    max (F.X g j + quad (B j) g - (F.X g i + quad (B i) g)) 0
  else 0

omit [NeZero d] in
lemma integrable_switch (i j : Fin n) (S : Sets n) :
    Integrable (F.switch B i j S) (gaussian d) := by
  have hi := (F.integrable_X i).add (integrable_quad (B i))
  have hj := (F.integrable_X j).add (integrable_quad (B j))
  have hs : MeasurableSet {g | F.winner S g = i} :=
    measurableSet_eq_fun (F.winner_measurable S) measurable_const
  refine (((hj.sub hi).sup (integrable_zero _ _ _)).indicator hs).congr (ae_of_all _ fun g => ?_)
  by_cases h : F.winner S g = i <;> simp [h, switch]

omit [NeZero d] in
lemma switch_le (i j : Fin n) (S : Sets n) (g : Vec d) :
    F.switch B i j S g ≤ if F.winner S g = i then F.regret B S g else 0 := by
  unfold switch
  split
  next h =>
    refine max_le ?_ (F.regret_nonneg B S g)
    rw [regret, selectedX, selectedY, h]
    exact sub_le_sub (Finset.le_sup' (fun a => F.X g a + quad (B a) g) (mem_univ j)) le_rfl
  · exact le_rfl

def switchMean (i j : Fin n) := F.sampleMean (F.switch B i j)
def factor (K : ℝ) (i j : Fin n) := F.w j * F.ov i j * F.nearWeight K i j

omit [NeZero d] in
lemma local_gain (K : ℝ) (S : Sets n) (g : Vec d) :
    (∑ i, ∑ j, F.factor K i j * F.switch B i j S g) ≤ F.regret B S g := by
  have h (i) : (∑ j, F.factor K i j * F.switch B i j S g) ≤
      if F.winner S g = i then F.regret B S g else 0 := by
    let t := if F.winner S g = i then F.regret B S g else 0
    have ht : 0 ≤ t := by unfold t; split <;> first | exact F.regret_nonneg B S g | exact le_rfl
    calc
      _ ≤ ∑ j, F.w j * F.ov i j * t := by
        apply sum_le_sum
        intro j _
        have hw := mul_nonneg (F.pos j).le (F.ov_nonneg i j)
        exact (mul_le_mul_of_nonneg_left (F.switch_le B i j S g)
          (mul_nonneg hw (F.nearWeight_nonneg K i j))).trans
            (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hw (F.nearWeight_le K i j)) ht)
      _ = t := by rw [← sum_mul, F.ov_total i, one_mul]
  exact (sum_le_sum fun i _ => h i).trans_eq (by simp)

omit [NeZero d] [NeZero n] in
lemma sampleMean_mono {f g : Sets n → Vec d → ℝ}
    (hf : ∀ S, Integrable (f S) (gaussian d)) (hg : ∀ S, Integrable (g S) (gaussian d))
    (h : ∀ S x, f S x ≤ g S x) : F.sampleMean f ≤ F.sampleMean g :=
  sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (integral_mono (hf S) (hg S) (h S))
    (Volume.prob_nonneg F.v F.w F.pos S)

omit [NeZero d] [NeZero n] in
lemma sampleMean_sum {ι : Type} [Fintype ι] (f : ι → Sets n → Vec d → ℝ)
    (hf : ∀ i S, Integrable (f i S) (gaussian d)) :
    F.sampleMean (fun S x => ∑ i, f i S x) = ∑ i, F.sampleMean (f i) := by
  have h (S) : (∫ x, ∑ i, f i S x ∂gaussian d) = ∑ i, ∫ x, f i S x ∂gaussian d :=
    integral_finsetSum _ fun i _ => hf i S
  simp only [sampleMean, h, Finset.mul_sum]
  rw [sum_comm]

omit [NeZero d] [NeZero n] in
lemma sampleMean_mul (c : ℝ) (f : Sets n → Vec d → ℝ) :
    F.sampleMean (fun S x => c * f S x) = c * F.sampleMean f := by
  simp only [sampleMean, integral_const_mul, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [NeZero d] in
lemma switchMean_le (K : ℝ) :
    (∑ i, ∑ j, F.factor K i j * F.switchMean B i j) ≤ F.G B := by
  let f (i j : Fin n) (S : Sets n) (g : Vec d) := F.factor K i j * F.switch B i j S g
  have hi (i j S) : Integrable (f i j S) (gaussian d) :=
    (F.integrable_switch B i j S).const_mul _
  have hs (i S) : Integrable (fun g => ∑ j, f i j S g) (gaussian d) :=
    integrable_finsetSum _ fun j _ => hi i j S
  have h : F.sampleMean (fun S g => ∑ i, ∑ j, f i j S g) ≤ F.G B :=
    F.sampleMean_mono (fun S => integrable_finsetSum _ fun i _ => hs i S)
      (F.integrable_regret B) (F.local_gain B K)
  rw [F.sampleMean_sum _ hs] at h
  refine le_trans (le_of_eq ?_) h
  apply sum_congr rfl
  intro i _
  rw [F.sampleMean_sum _ (hi i)]
  exact sum_congr rfl fun j _ => (F.sampleMean_mul _ (F.switch B i j)).symm

/-- Input from the Gaussian window calculation in §5. -/
def NearEstimate (K a C : ℝ) : Prop :=
  ∀ i j, F.distance i j ≤ K →
    F.p i * (a * Real.sqrt (F.distance i j) - C * (F.size B i + F.size B j)) ≤
      F.switchMean B i j

theorem gain_near {K a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C) (h : F.NearEstimate B K a C) :
    a / 2 * F.nearD K - 2 * (C + C^2 / a) * F.R B ≤ F.G B := by
  let P := C + C^2 / a
  let z (i : Fin n) := phi (F.size B i)
  have hz (i) : 0 ≤ z i := phi_nonneg (F.size_nonneg B i)
  have hP : 0 ≤ P := by unfold P; positivity
  have hpair (i j) :
      a/2 * (F.joint i j * F.nearWeight K i j ^ 2) -
      P * (F.joint i j * z i + F.joint i j * z j) ≤
      F.factor K i j * F.switchMean B i j := by
    by_cases he : F.distance i j ≤ K
    · let r := F.nearWeight K i j
      have hr : 0 ≤ r := F.nearWeight_nonneg _ _ _
      have hroot : r ≤ Real.sqrt (F.distance i j) := by
        unfold r nearWeight
        rw [ite_eq_left he]
        exact Real.sqrt_le_sqrt (min_le_right _ _)
      have hb : a / 2 * r^2 - P * (z i + z j) ≤
          r * (a * Real.sqrt (F.distance i j) - C * (F.size B i + F.size B j)) := by
        have hh (k) : C * r * F.size B k ≤ a/4 * r^2 + P * z k :=
          absorb_linear ha hC (F.size_nonneg _ _) (F.nearWeight_le _ _ _)
        linarith only [hh i, hh j, mul_le_mul_of_nonneg_left hroot (mul_nonneg ha.le hr)]
      have hw := mul_nonneg (mul_nonneg (F.pos j).le (F.ov_nonneg i j)) hr
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (h i j he) hw)
      have hm := mul_le_mul_of_nonneg_left hb (F.joint_nonneg i j)
      unfold factor
      unfold joint at *
      dsimp only [r] at *
      linarith only [hm]
    · have h0 : F.nearWeight K i j = 0 := ite_eq_right he
      have hj := F.joint_nonneg i j
      unfold factor
      rw [h0]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
        zero_sub, neg_nonpos]
      exact mul_nonneg hP (add_nonneg (mul_nonneg hj (hz i)) (mul_nonneg hj (hz j)))
  have hfirst : (∑ i, ∑ j, F.joint i j * F.nearWeight K i j ^ 2) = F.nearD K := by
    simp only [nearD, nearRow, joint, mul_sum, mul_assoc]
  have hrow : (∑ i, ∑ j, F.joint i j * z i) = F.R B := by
    simp only [← sum_mul, F.joint_row]
    rfl
  have hcol : (∑ i, ∑ j, F.joint i j * z j) = F.R B := by
    rw [sum_comm]
    simp only [← sum_mul, F.joint_col]
    rfl
  have hsum := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => hpair i j
  simp only [sum_sub_distrib, ← mul_sum, sum_add_distrib, hrow, hcol, hfirst] at hsum
  have := hsum.trans (F.switchMean_le B K)
  unfold P at this
  linarith only [this]

end Frame
end C1
