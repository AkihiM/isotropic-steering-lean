import C1.WindowTail

/-! The three correlation ranges in §3, and exclusion under the conditional
volume law in §5. The finite bounds are uniform in the number of outcomes. -/
noncomputable section
open MeasureTheory Real Filter Finset
namespace C1
namespace WindowTail

def base (L B : ℝ) := exp (8/L^3-B) + L^8 * exp (1-L/32)
def included (L B : ℝ) := base L B + 32*exp 1/L
def omitted (L B K : ℝ) := base L B + 4*exp (1-K/16)

lemma weight_exp {L w : ℝ} (hl : 0 < L) :
    w * exp (1-L*w/16) ≤ 16 * exp 1 / L := by
  rw [le_div_iff₀ hl,exp_sub]
  have h : L*w/16 ≤ exp (L*w/16) := by linarith [add_one_le_exp (L*w/16)]
  field_simp
  rw [mul_comm w L]
  linarith

end WindowTail
namespace Frame
open WindowTail

variable {d n : ℕ} (F : Frame d n) {B K : ℝ} {i : Fin n} (p : Fin n → ℝ)

/-- The one-coordinate law required after pinning i. -/
def WindowLaw (B : ℝ) (i : Fin n) : Prop :=
  ∀ j, ∃ a : ℂ, ‖a‖^2 ≤ F.ov i j * (log d + B + 2) ∧
    p j ≤ tail (log d + B) a (1 - F.ov i j)

variable (hp : ∀ j, 0 ≤ p j) (h : F.WindowLaw p B i)
  (hB : 0 ≤ B) (hL : 4 ≤ log d) (hBL : B ≤ log d)

include h hB hL in
lemma window_exp (j : Fin n) :
    p j ≤ exp (1 - F.distance i j / 16) := by
  obtain ⟨a,ha,he⟩ := h j
  refine he.trans (WindowTail.general (by linarith : 0 ≤ log d)
    (by linarith) (sub_nonneg.mpr (F.ov_le_one i j))
    (sub_le_self _ (F.ov_nonneg i j)) ?_)
  rwa [sub_sub_cancel]

include h hB hL hBL in
lemma window_small (j : Fin n) (hj : F.ov i j ≤ 1/(log d)^8) :
    p j ≤ exp (8/(log d)^3 - (log d+B)) := by
  obtain ⟨a,ha,he⟩ := h j
  refine he.trans (WindowTail.small hL
    (by linarith) (by linarith) (sub_nonneg.mpr (F.ov_le_one i j))
    (sub_le_self _ (F.ov_nonneg i j)) ?_ ?_) <;> rwa [sub_sub_cancel]

include h hB hL hBL in
lemma window_tiny_sum (hd : 0 < d) (s : Finset (Fin n))
    (hs : ∀ j ∈ s, F.ov i j ≤ 1/(log d)^8) :
    ∑ j ∈ s, F.w j * p j ≤ exp (8/(log d)^3 - B) := by
  let u := exp (8/(log d)^3 - (log d+B))
  calc
    _ ≤ ∑ j ∈ s, F.w j * u := sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
      (F.window_small p h hB hL hBL j (hs j hj)) (F.pos j).le
    _ ≤ ∑ j, F.w j * u := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun j _ _ ↦ mul_nonneg (F.pos j).le (exp_pos _).le)
    _ = _ := by
      rw [← sum_mul,F.sum_w]
      unfold u
      conv_lhs => lhs; rw [← exp_log (by positivity : 0 < (d:ℝ))]
      rw [← exp_add]
      congr 1
      ring

include hp h hB hL hBL in
lemma window_sum (hd : 0 < d) (s : Finset (Fin n)) (f : Fin n → ℝ)
    (hf : ∀ j ∈ s, f j ≤ p j) {C : ℝ} (hC : 0 ≤ C)
    (hh : ∀ j ∈ s, 1/2 ≤ F.ov i j → f j ≤ C) :
    ∑ j ∈ s, F.w j * f j ≤ base (log d) B + 2*C := by
  let L := log d
  have hL0 : 0 < L := by unfold L; linarith
  let u := exp (8/L^3 - (L+B))
  let t := L^8 * exp (1-L/32) + 2*C
  have hu : 0 ≤ u := (exp_pos _).le
  have ht : 0 ≤ t := by unfold t; positivity
  have hsplit (j) (hj : j ∈ s) : f j ≤ u + F.ov i j * t := by
    have ho := F.ov_nonneg i j
    by_cases hsmall : F.ov i j ≤ 1/L^8
    · exact ((hf j hj).trans (F.window_small p h hB hL hBL j hsmall)).trans
        (le_add_of_nonneg_right (mul_nonneg ho ht))
    by_cases hlarge : 1/2 ≤ F.ov i j
    · refine (hh j hj hlarge).trans (le_add_of_nonneg_of_le hu ?_)
      have ht' : 2*C ≤ t := le_add_of_nonneg_left (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left ht' ho]
    have hs : 1 ≤ F.ov i j * L^8 := (div_le_iff₀ (by positivity)).mp (not_le.mp hsmall).le
    have hx : p j ≤ exp (1-L/32) := by
      refine (F.window_exp p h hB hL j).trans (exp_le_exp.mpr ?_)
      change 1 - L * (1 - F.ov i j) / 16 ≤ _
      nlinarith
    refine ((hf j hj).trans hx).trans (le_add_of_nonneg_of_le hu ?_)
    calc
      _ ≤ (F.ov i j * L^8) * exp (1-L/32) := le_mul_of_one_le_left (exp_pos _).le hs
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) ho
  calc
    _ ≤ ∑ j ∈ s, F.w j * (u + F.ov i j * t) := sum_le_sum fun j hj ↦
      mul_le_mul_of_nonneg_left (hsplit j hj) (F.pos j).le
    _ ≤ ∑ j, F.w j * (u + F.ov i j * t) := sum_le_sum_of_subset_of_nonneg
      (subset_univ _) (fun j _ _ ↦ mul_nonneg (F.pos j).le
        (add_nonneg hu (mul_nonneg (F.ov_nonneg i j) ht)))
    _ = _ := by
      simp only [mul_add,← mul_assoc, sum_add_distrib,← sum_mul,F.sum_w,F.ov_total,one_mul]
      have hdu : d * u = exp (8/L^3 - B) := by
        unfold u L
        conv_lhs => lhs; rw [← exp_log (by positivity : 0 < (d:ℝ))]
        rw [← exp_add]
        congr 1
        ring
      rw [hdu]
      unfold t L base
      ring

include hp h hB hL hBL in
theorem window_included (hd : 0 < d) :
    ∑ j, F.w j * (1-F.ov i j) * p j ≤ included (log d) B := by
  have hL0 : 0 < log d := by linarith
  simp_rw [mul_assoc]
  let f (j) := (1-F.ov i j) * p j
  have hfp (j) (_ : j ∈ univ) : f j ≤ p j :=
    mul_le_of_le_one_left (hp j) (sub_le_self _ (F.ov_nonneg i j))
  have he (j) (_ : j ∈ univ) (_ : 1/2 ≤ F.ov i j) :
      f j ≤ 16 * exp 1 / log d :=
    (mul_le_mul_of_nonneg_left (F.window_exp p h hB hL j)
      (sub_nonneg.mpr (F.ov_le_one i j))).trans (weight_exp hL0)
  refine (F.window_sum p hp h hB hL hBL hd univ f hfp (by positivity) he).trans_eq ?_
  unfold included
  ring

include hp h hB hL hBL in
theorem window_omitted (hd : 0 < d) (hK : 2*K ≤ log d) (hm : 0 < F.misses K i) :
    let A := (F.closeSet K i)ᶜ
    ∑ j ∈ A, Volume.survivingInclusion F.v F.w A j * p j ≤ omitted (log d) B K := by
  let A := (F.closeSet K i)ᶜ
  let u := Volume.survivingInclusion F.v F.w A
  let C := exp (1-K/16)
  have hC : 0 ≤ C := (exp_pos _).le
  have hpC (j) (hj : j ∈ A) : p j ≤ C := by
    have hj' : ¬F.distance i j ≤ K := by simpa [A,closeSet] using hj
    exact (F.window_exp p h hB hL j).trans (exp_le_exp.mpr (by linarith))
  have hcost : ∑ j ∈ Aᶜ, F.w j ≤ 2 := by
    have hsmall (j) (hj : j ∈ Aᶜ) : F.distance i j ≤ K := by simpa [A,closeSet] using hj
    calc
      _ ≤ ∑ j ∈ Aᶜ, 2*(F.w j*F.ov i j) := by
        refine sum_le_sum fun j hj ↦ ?_
        have hj' := hsmall j hj
        unfold distance at hj'
        have hover : 1 ≤ 2 * F.ov i j := by nlinarith
        nlinarith only [mul_le_mul_of_nonneg_left hover (F.pos j).le]
      _ ≤ ∑ j, 2*(F.w j*F.ov i j) := sum_le_sum_of_subset_of_nonneg
        (subset_univ _) fun j _ _ ↦ mul_nonneg (by norm_num)
          (mul_nonneg (F.pos j).le (F.ov_nonneg i j))
      _ = _ := by rw [← mul_sum,F.ov_total,mul_one]
  have hinc : (∑ j ∈ A, (u j-F.w j) * p j) ≤ 2*C := by
    calc
      _ ≤ ∑ j ∈ A, (u j-F.w j)* C := sum_le_sum fun j hj ↦
        mul_le_mul_of_nonneg_left (hpC j hj) (sub_nonneg.mpr
          (Volume.survivingInclusion_ge F.v F.w A hm F.pos F.unit F.tight j hj))
      _ ≤ _ := by
        rw [← sum_mul,Volume.total_increase F.v F.w A hm F.unit F.tight]
        exact mul_le_mul_of_nonneg_right hcost hC
  have hbase := F.window_sum p hp h hB hL hBL hd A p (fun _ _ ↦ le_rfl)
    hC (fun j hj _ ↦ hpC j hj)
  simp only [sub_mul, sum_sub_distrib] at hinc
  change (∑ j ∈ A, u j * p j) ≤ base (log d) B + 4*C
  linarith

end Frame
end C1
