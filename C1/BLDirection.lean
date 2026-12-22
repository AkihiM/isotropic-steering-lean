import C1.BLTest

/-! The orthogonal velocity on the product Gaussian keeps the argument
of the differentiated test fixed. One directional integration by parts
therefore uses only first derivatives of the tests. -/
noncomputable section
open Matrix MeasureTheory Real Finset Filter
open scoped ComplexConjugate
namespace C1.BL
variable {d : ℕ}

lemma score_add (v x y : Vec d) : score v (x+y) = score v x + score v y :=
  dotProduct_add _ _ _
lemma score_scale (v x : Vec d) (a : ℂ) : score v (a • x) = a * score v x :=
  dotProduct_smul _ _ _
lemma score_real (v x : Vec d) (a : ℝ) : score v (a • x) = a • score v x := by
  rw [← Complex.coe_smul,score_scale,Complex.real_smul]
lemma score_unit (v : Vec d) (hv : mass v = 1) : score v v = 1 := by
  rw [score,dot_mass,hv,Complex.ofReal_one]

def direction (v : Vec d) (t : ℝ) (e : ℂ) : Vec d × ℂ :=
  (((-sin t) • e) • v, cos t • e)

lemma pair_direction (v : Vec d) (t : ℝ) (e : ℂ) (p : Vec d × ℂ) :
    pair (direction v t e) p = R (speed t (score v p.1) p.2) e := by
  rw [pair,direction]
  change (score (((-sin t) • e) • v) p.1).re + R (cos t • e) p.2 = _
  have he : (score (((-sin t) • e) • v) p.1).re = R ((-sin t) • e) (score v p.1) := by
    rw [score,star_smul,smul_dotProduct,smul_eq_mul,Complex.star_def]
    rfl
  rw [he,R_scale,R_scale,R_swap (speed _ _ _),speed]
  simp only [R_def,Complex.real_smul,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

lemma mix_direction (v : Vec d) (hv : mass v = 1) (t : ℝ) (e : ℂ) (p : Vec d × ℂ) (r : ℝ) :
    mix t (score v (p + r • direction v t e).1) (p + r • direction v t e).2 =
      mix t (score v p.1) p.2 := by
  simp only [Prod.fst_add,Prod.smul_fst,Prod.snd_add,Prod.smul_snd,direction,score_add,
    score_real,score_scale,score_unit v hv,mul_one,mix,Complex.real_smul,Complex.ofReal_neg]
  ring

lemma R_sum (a b : ℂ) : R a 1 * R b 1 + R a Complex.I * R b Complex.I = R a b := by
  simp [R_def]

def sectionGrad (T : Test) (v : Vec d) (t : ℝ) (p : Vec d × ℂ) :=
  T.grad (mix t (score v p.1) p.2)

def sectionSpeed (v : Vec d) (t : ℝ) (p : Vec d × ℂ) :=
  speed t (score v p.1) p.2

lemma sectionGrad_meas (T : Test) (v : Vec d) (t : ℝ) :
    Measurable (sectionGrad T v t) := by
  unfold sectionGrad mix
  have := T.gm
  have := score_meas v
  fun_prop

lemma sectionSpeed_int (v : Vec d) (t : ℝ) :
    Integrable (sectionSpeed v t) ((gaussian d).prod gaussianLine) := by
  unfold sectionSpeed speed
  exact (((score_int v).comp_fst gaussianLine).smul (-sin t)).add
    (((integrable_norm_iff (by fun_prop : AEStronglyMeasurable (fun z : ℂ => z)
      gaussianLine)).mp norm_int).comp_snd _ |>.smul (cos t))

structure Probe (v : Vec d) where
  H : Vec d → ℝ
  K : Vec d → ℂ
  hm : Measurable H
  km : Measurable K
  A : ℝ
  B : ℝ
  hA : ∀ g, ‖H g‖ ≤ A
  hB : ∀ g, ‖K g‖ ≤ B
  diff : ∀ g (a : ℂ), HasDerivAt (fun r : ℝ => H (g + r • (a • v))) (R (K g) a) 0

namespace Probe
variable {v : Vec d} (P : Probe v) (T : Test) (t : ℝ) (e : ℂ)

def part (p : Vec d × ℂ) := P.H p.1 * R (sectionGrad T v t p) e
def part' (p : Vec d × ℂ) := R (P.K p.1) ((-sin t) • e) * R (sectionGrad T v t p) e

lemma part_bound (p : Vec d × ℂ) :
    ‖P.part T t e p‖ ≤ P.A * (T.K * ‖e‖) := by
  rw [part,norm_mul,Real.norm_eq_abs (R _ _)]
  exact mul_le_mul (P.hA _) ((R_bound _ _).trans
    (mul_le_mul_of_nonneg_right (T.bound _) (norm_nonneg _))) (abs_nonneg _)
    ((norm_nonneg _).trans (P.hA 0))

lemma part_int : Integrable (P.part T t e) ((gaussian d).prod gaussianLine) := by
  have hm := P.hm
  have := sectionGrad_meas T v t
  exact Integrable.of_bound (by apply Measurable.aestronglyMeasurable; unfold part R; fun_prop) _ (ae_of_all _ (P.part_bound T t e))

lemma part'_int : Integrable (P.part' T t e) ((gaussian d).prod gaussianLine) := by
  have hm := P.km
  have := sectionGrad_meas T v t
  have hp : 0 ≤ P.B := (norm_nonneg _).trans (P.hB 0)
  refine Integrable.of_bound (by apply Measurable.aestronglyMeasurable; unfold part' R; fun_prop)
    (P.B * ‖(-sin t) • e‖ * (T.K*‖e‖)) (ae_of_all _ fun p => ?_)
  rw [part',norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact mul_le_mul ((R_bound _ _).trans (mul_le_mul_of_nonneg_right (P.hB _) (norm_nonneg _)))
    ((R_bound _ _).trans (mul_le_mul_of_nonneg_right (T.bound _) (norm_nonneg _)))
    (abs_nonneg _) (by positivity)

lemma motion_int : Integrable (fun p => P.part T t e p * pair (direction v t e) p)
    ((gaussian d).prod gaussianLine) := by
  have hm := (P.part_int T t e).aemeasurable
  have hn : Measurable (pair (direction v t e)) := by unfold pair R score dotProduct; fun_prop
  have hp : 0 ≤ P.A := (norm_nonneg _).trans (P.hA 0)
  have hk := T.K_nonneg
  refine (((sectionSpeed_int v t).norm.mul_const ‖e‖).const_mul (P.A * (T.K*‖e‖))).mono'
    (hm.mul hn.aemeasurable).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  rw [norm_mul,pair_direction,Real.norm_eq_abs (R _ _)]
  exact mul_le_mul (P.part_bound T t e p) (R_bound _ _) (abs_nonneg _) (by positivity)

lemma derivative (hv : mass v = 1) (p : Vec d × ℂ) :
    HasLineDerivAt ℝ (P.part T t e) (P.part' T t e p) p (direction v t e) := by
  unfold HasLineDerivAt part part' sectionGrad
  simp_rw [mix_direction v hv]
  exact (P.diff p.1 ((-sin t) • e)).mul_const _

end Probe
end C1.BL
