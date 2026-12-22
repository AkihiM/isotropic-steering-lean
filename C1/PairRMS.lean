import C1.PairMoment

/-! Elementary square-mean estimates. The event estimate is stated also
for fractional exclusions, to permit conditioning on the Gaussian and
then averaging the independent volume sample. -/
noncomputable section
open MeasureTheory Matrix Real
namespace C1.Tie
variable {d : ℕ}

structure RMS (f : Vec d → ℝ) (u : ℝ) : Prop where
  nonneg : 0 ≤ u
  int : Integrable f (gaussian d)
  sqInt : Integrable (fun g => f g ^ 2) (gaussian d)
  bound : (∫ g, f g ^ 2 ∂gaussian d) ≤ u ^ 2

namespace RMS
variable {f h : Vec d → ℝ} {u v : ℝ}

theorem const (c : ℝ) : RMS (fun _ : Vec d => c) |c| :=
  ⟨abs_nonneg _,integrable_const _,integrable_const _, by simp⟩

theorem centered (A : Mat d) (hA : A.IsHermitian) :
    RMS (fun g => quad A g - tr A) (2 * hs A) :=
  ⟨mul_nonneg (by norm_num) (hs_nn _),(integrable_quad _).sub (integrable_const _),
    (centered_sq A hA).1,(centered_sq A hA).2.trans_eq (by ring)⟩

theorem linear (w : Vec d) : RMS (fun g => 2 * lin w g) (2 * Real.sqrt (mass w)) := by
  have h := (integrable_quad (proj w)).const_mul (4:ℝ)
  have hh (g : Vec d) : (2 * lin w g)^2 ≤ 4 * quad (proj w) g := by
    linarith only [lin_sq w g]
  have hi : Integrable (fun g => (2 * lin w g)^2) (gaussian d) := by
    refine h.mono' (by apply Measurable.aestronglyMeasurable; unfold lin dotProduct; fun_prop) ?_
    filter_upwards with g
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hh g
  refine ⟨by positivity,(lin_int _).const_mul _,hi,(integral_mono hi h hh).trans_eq ?_⟩
  rw [integral_const_mul,integral_quad,tr_proj,mul_pow,Real.sq_sqrt (mass_nonneg _)]
  norm_num

lemma mono (hf : RMS f u) (h : u ≤ v) : RMS f v :=
  ⟨hf.nonneg.trans h,hf.int,hf.sqInt,hf.bound.trans (pow_le_pow_left₀ hf.nonneg h _)⟩

lemma add (hf : RMS f u) (hh : RMS h v) : RMS (fun g => f g + h g) (2 * (u + v)) := by
  have hd := (hf.sqInt.add hh.sqInt).const_mul (2:ℝ)
  have he (g) : (f g + h g)^2 ≤ 2 * (f g ^2 + h g ^2) := by
    linarith only [sq_nonneg (f g - h g)]
  have hi : Integrable (fun g => (f g + h g)^2) (gaussian d) := by
    refine hd.mono' ((hf.int.aestronglyMeasurable.add hh.int.aestronglyMeasurable).pow 2) ?_
    filter_upwards with g
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact he g
  refine ⟨mul_nonneg (by norm_num) (add_nonneg hf.nonneg hh.nonneg),hf.int.add hh.int,
    hi,(integral_mono hi hd he).trans ?_⟩
  simp only [Pi.add_apply,integral_const_mul,integral_add hf.sqInt hh.sqInt]
  linarith only [hf.bound,hh.bound,sq_nonneg u,sq_nonneg v,mul_nonneg hf.nonneg hh.nonneg]

theorem abs_le (hf : RMS f u) : (∫ g, |f g| ∂gaussian d) ≤ u := by
  apply le_of_sq_le_sq _ hf.nonneg
  refine le_trans ?_ hf.bound
  have hi : Integrable (fun g => |f g| ^ 2) (gaussian d) := by simpa using hf.sqInt
  simpa only [sq_abs] using scalar_sq_jensen hf.int.abs hi

private lemma frac_aux (hf : RMS f u) (p : Vec d → ℝ) (hi : Integrable p (gaussian d))
    (hp : ∀ g, 0 ≤ p g) (hq : ∀ g, p g ≤ 1) (x : ℝ) :
    2 * x * (∫ g, p g * |f g| ∂gaussian d) ≤
      x^2 * (∫ g, p g ∂gaussian d) + u^2 := by
  have hk : Integrable (fun g => p g * |f g|) (gaussian d) := by
    refine hf.int.abs.mono' (hi.aestronglyMeasurable.mul hf.int.abs.aestronglyMeasurable) ?_
    filter_upwards with g
    simp only [Real.norm_eq_abs,abs_mul,abs_abs,abs_of_nonneg (hp g)]
    exact mul_le_of_le_one_left (abs_nonneg _) (hq g)
  have h := integral_mono (hk.const_mul (2*x)) ((hi.const_mul (x^2)).add hf.sqInt)
    (fun g => show 2*x*(p g * |f g|) ≤ x^2 * p g + (f g)^2 by
      have hh := mul_nonneg (hp g) (sq_nonneg (x - |f g|))
      rw [sub_sq,sq_abs] at hh
      linarith only [hh,mul_le_of_le_one_left (sq_nonneg (f g)) (hq g)])
  simp only [Pi.add_apply,integral_const_mul,integral_add (hi.const_mul _) hf.sqInt] at h
  linarith only [h,hf.bound]

theorem fractional (hf : RMS f u) (p : Vec d → ℝ) (hi : Integrable p (gaussian d))
    (hp : ∀ g, 0 ≤ p g) (hq : ∀ g, p g ≤ 1) {δ : ℝ} (hd : 0 < δ)
    (hm : (∫ g, p g ∂gaussian d) ≤ δ^2) :
    (∫ g, p g * |f g| ∂gaussian d) ≤ δ * u := by
  let t := ∫ g, p g * |f g| ∂gaussian d
  have h := hf.frac_aux p hi hp hq (t / δ^2)
  have h₁ := mul_le_mul_of_nonneg_left hm (sq_nonneg (t / δ^2))
  have hh : 2 * (t / δ^2) * t ≤ (t / δ^2)^2 * δ^2 + u^2 := h.trans (add_le_add h₁ le_rfl)
  field_simp at hh
  apply le_of_sq_le_sq _ (mul_nonneg hd.le hf.nonneg)
  change t^2 ≤ _
  linarith only [hh]
end RMS
end C1.Tie
