import C1.PairDensity
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! The strip has Lebesgue measure in the two squared radial variables,
with the usual factor 1/4 from two complex polar changes of variables. -/
noncomputable section
open MeasureTheory Real Set
open scoped ENNReal
namespace C1.Tie

def theta := Ioo (-π) π

lemma coord_cont : Continuous (fun p : ℝ × ℝ => coord p.1 p.2) := by
  unfold coord circleMap; fun_prop

lemma disk_polar {x b : ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hb : ∀ t ∈ s, 0 < b+t ∧ b+t ≤ x+2)
    {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ t in s, ∫⁻ θ in theta, f (coord (b+t) θ)) ≤ 2 * ∫⁻ z in disk x, f z := by
  let g := (disk x).indicator f
  have hg : Measurable g := hf.indicator (disk_meas _)
  have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * g (Complex.polarCoord.symm p)) := by
    apply Measurable.mul (by fun_prop)
    apply hg.comp
    change Measurable (fun p => Complex.polarCoord.symm p)
    simp only [Complex.polarCoord_symm_apply]
    fun_prop
  have h₁ : (∫⁻ z in disk x, f z) =
      ∫⁻ ρ in Ioi (0:ℝ), ∫⁻ θ in theta, ENNReal.ofReal ρ * g (Complex.polarCoord.symm (ρ,θ)) := by
    rw [← lintegral_indicator (disk_meas _),← Complex.lintegral_comp_polarCoord_symm g,
      polarCoord_target,Measure.volume_eq_prod,← Measure.prod_restrict]
    exact lintegral_prod _ hm.aemeasurable
  let u (t : ℝ) := ∫⁻ θ in theta, g (coord (b+t) θ)
  have h₂ : (∫⁻ t in s, ∫⁻ θ in theta, f (coord (b+t) θ)) = ∫⁻ t in s, u t := by
    apply setLIntegral_congr_fun hs
    intro t ht
    refine lintegral_congr fun θ => ?_
    have hh : coord (b+t) θ ∈ disk x := (coord_sq (hb t ht).1.le θ).trans_le (hb t ht).2
    exact (Set.indicator_of_mem hh f).symm
  let φ := fun ρ : ℝ => ρ^2-b
  have him : s ⊆ φ '' Ioi 0 := by
    intro t ht
    refine ⟨√(b+t),sqrt_pos.mpr (hb t ht).1,?_⟩
    unfold φ
    rw [sq_sqrt (hb t ht).1.le]
    ring
  have hd (ρ : ℝ) (_ : ρ ∈ Ioi 0) : HasDerivWithinAt φ (2*ρ) (Ioi 0) ρ := by
    have he := ((hasDerivAt_pow 2 ρ).sub_const b).hasDerivWithinAt (s := Ioi 0)
    simpa only [Nat.cast_ofNat,show 2-1 = 1 by rfl,pow_one] using he
  have hφ : MonotoneOn φ (Ioi 0) := fun _ hx _ _ h =>
    sub_le_sub_right (pow_le_pow_left₀ (le_of_lt hx) h 2) _
  rw [h₂,h₁]
  refine (lintegral_mono_set him).trans_eq ?_
  rw [lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioi hd hφ,
    ← lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ∞)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
  have h₀ : 0 ≤ ρ := le_of_lt hρ
  rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,mul_assoc]
  unfold u
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine congrArg (fun y => 2*y) (lintegral_congr fun θ => ?_)
  unfold φ coord circleMap
  rw [add_sub_cancel,Real.sqrt_sq h₀,zero_add,Complex.polarCoord_symm_apply,
    Complex.exp_ofReal_mul_I]



def strip (x w : ℝ) (f : ℂ → ℂ → ℝ≥0∞) :=
  ∫⁻ r in Ioc x (x+1), ∫⁻ t in Ioc 0 w, ∫⁻ α in theta, ∫⁻ β in theta,
    f (coord r α) (coord (r+t) β)

def area (x : ℝ) (f : ℂ → ℂ → ℝ≥0∞) :=
  ∫⁻ a in disk x, ∫⁻ b in disk x, f a b

lemma strip_le {x w : ℝ} (hx : 0 ≤ x) (hw : w ≤ 1)
    {f : ℂ → ℂ → ℝ≥0∞} (hf : Measurable f.uncurry) :
    strip x w f ≤ 4 * area x f := by
  have hh (r) (hr : r ∈ Ioc x (x+1)) : (∫⁻ t in Ioc 0 w, ∫⁻ α in theta, ∫⁻ β in theta,
      f (coord r α) (coord (r+t) β)) ≤
      2 * ∫⁻ α in theta, ∫⁻ b in disk x, f (coord r α) b := by
    have ht : Measurable (Function.uncurry (fun t α => ∫⁻ β in theta,
        f (coord r α) (coord (r+t) β))) := by
      change Measurable (fun p : ℝ × ℝ => ∫⁻ β in theta, f (coord r p.2) (coord (r+p.1) β))
      apply Measurable.lintegral_prod_right
      exact hf.comp (show Measurable (fun p : (ℝ × ℝ) × ℝ =>
        (coord r p.1.2, coord (r+p.1.1) p.2)) by unfold coord circleMap; fun_prop)
    rw [lintegral_lintegral_swap ht.aemeasurable,← lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ∞)]
    refine lintegral_mono fun α => disk_polar measurableSet_Ioc (fun t ht => ?_)
      (hf.comp (show Measurable (fun b : ℂ => (coord r α,b)) by fun_prop))
    constructor <;> linarith [hr.1,hr.2,ht.1,ht.2]
  have h₀ : (∫⁻ r in Ioc x (x+1), ∫⁻ α in theta, ∫⁻ b in disk x, f (coord r α) b) ≤
      2 * area x f := by
    have hg : Measurable (fun a => ∫⁻ b in disk x, f a b) := hf.lintegral_prod_right
    have hu := disk_polar (x := x) (b := 0) (s := Ioc x (x+1)) measurableSet_Ioc
      (fun r hr => by constructor <;> linarith [hr.1,hr.2]) hg
    simpa only [zero_add,area] using hu
  unfold strip
  refine (setLIntegral_mono' measurableSet_Ioc hh).trans ?_
  rw [lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ∞)]
  refine (mul_le_mul_right h₀ 2).trans_eq ?_
  rw [← mul_assoc,show (2:ℝ≥0∞)*2 = 4 by norm_num]

def combined (f : ℂ → ℂ → ℝ≥0∞) (r t α β : ℝ) :=
  f (coord r α) (coord (r+t) β) + f (coord (r+t) α) (coord r β)

private lemma splitSum {μ ν : Measure ℝ} [SFinite ν] {p : ℝ → ℝ → ℝ≥0∞}
    (hp : Measurable p.uncurry) (q : ℝ → ℝ → ℝ≥0∞) :
    (∫⁻ a, ∫⁻ b, p a b + q a b ∂ν ∂μ) =
    (∫⁻ a, ∫⁻ b, p a b ∂ν ∂μ) + (∫⁻ a, ∫⁻ b, q a b ∂ν ∂μ) := by
  have h₁ (a) : Measurable (p a) := hp.comp (measurable_const.prodMk measurable_id)
  have h₂ : Measurable (fun a => ∫⁻ b, p a b ∂ν) := hp.lintegral_prod_right
  exact (lintegral_congr fun a => lintegral_add_left (μ := ν) (h₁ a) (q a)).trans
    (lintegral_add_left h₂ (fun a => ∫⁻ b, q a b ∂ν))

private lemma angles_sum {f : ℂ → ℂ → ℝ≥0∞} (hf : Measurable f.uncurry) (r t : ℝ) :
    (∫⁻ α in theta, ∫⁻ β in theta, combined f r t α β) =
      (∫⁻ α in theta, ∫⁻ β in theta, f (coord r α) (coord (r+t) β)) +
      (∫⁻ α in theta, ∫⁻ β in theta, f (coord (r+t) β) (coord r α)) := by
  let p := fun α β => f (coord r α) (coord (r+t) β)
  let q := fun α β => f (coord (r+t) β) (coord r α)
  have hu : Measurable p.uncurry :=
    hf.comp (show Measurable (fun p : ℝ × ℝ => (coord r p.1,coord (r+t) p.2)) by
      unfold coord circleMap; fun_prop)
  have hv : Measurable q.uncurry :=
    hf.comp (show Measurable (fun p : ℝ × ℝ => (coord (r+t) p.2,coord r p.1)) by
      unfold coord circleMap; fun_prop)
  let μ := volume.restrict theta
  exact (splitSum (μ := μ) (ν := μ) hu (fun a b => q b a)).trans
    (congrArg (fun z => (∫⁻ a, ∫⁻ b, p a b ∂μ ∂μ) + z)
      (lintegral_lintegral_swap (μ := μ) (ν := μ) (f := q) hv.aemeasurable).symm)

private lemma angle_meas {f : ℂ → ℂ → ℝ≥0∞} (hf : Measurable f.uncurry) :
    Measurable (fun p : ℝ × ℝ => ∫⁻ α in theta, ∫⁻ β in theta,
      f (coord p.1 α) (coord (p.1+p.2) β)) := by
  have hm : Measurable (fun p : ((ℝ × ℝ) × ℝ) × ℝ =>
      f (coord p.1.1.1 p.1.2) (coord (p.1.1.1+p.1.1.2) p.2)) :=
    hf.comp (show Measurable (fun p : ((ℝ × ℝ) × ℝ) × ℝ =>
      (coord p.1.1.1 p.1.2,coord (p.1.1.1+p.1.1.2) p.2)) by unfold coord circleMap; fun_prop)
  exact hm.lintegral_prod_right'.lintegral_prod_right'

theorem combined_le {x w : ℝ} (hx : 0 ≤ x) (hw : w ≤ 1)
    {f : ℂ → ℂ → ℝ≥0∞} (hf : Measurable f.uncurry) :
    (∫⁻ r in Ioc x (x+1), ∫⁻ t in Ioc 0 w, ∫⁻ α in theta, ∫⁻ β in theta,
      combined f r t α β) ≤ 8 * area x f := by
  let g := fun a b => f b a
  have hg : Measurable g.uncurry := hf.comp measurable_swap
  have he : area x g = area x f := (lintegral_lintegral_swap hf.aemeasurable).symm
  have h₁ := strip_le hx hw hf
  have h₂ := strip_le hx hw hg
  rw [he] at h₂
  refine le_trans ?_ (show strip x w f + strip x w g ≤ 8 * area x f from
    (add_le_add h₁ h₂).trans_eq (by rw [← add_mul,show (4:ℝ≥0∞)+4 = 8 by norm_num]))
  let p := fun r t => ∫⁻ α in theta, ∫⁻ β in theta, f (coord r α) (coord (r+t) β)
  let q := fun r t => ∫⁻ α in theta, ∫⁻ β in theta, g (coord r α) (coord (r+t) β)
  have hh : Measurable p.uncurry := angle_meas hf
  refine le_of_eq (Eq.trans ?_ (splitSum (μ := volume.restrict (Ioc x (x+1)))
    (ν := volume.restrict (Ioc 0 w)) hh q))
  exact lintegral_congr fun r => lintegral_congr fun t => angles_sum hf r t
end C1.Tie
