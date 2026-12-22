import C1.BLDirection

/-! Orthogonal Gaussian splitting without choosing orthonormal coordinates.
The exchange on two independent copies is a self-adjoint involution. -/
noncomputable section
open Matrix MeasureTheory Real Finset
open scoped ENNReal
namespace C1.BL
variable {d : ℕ}

structure Projector (d : ℕ) where
  op : Vec d →ₗ[ℂ] Vec d
  idem : ∀ x, op (op x) = op x
  symm : ∀ x y, score (op x) y = score x (op y)

namespace Projector
variable (P : Projector d)

def join (x y : Vec d) := x - P.op x + P.op y

def swap (p : Vec d × Vec d) := (P.join p.1 p.2, P.join p.2 p.1)

lemma swap_twice (p : Vec d × Vec d) : P.swap (P.swap p) = p := by
  rcases p with ⟨x,y⟩
  simp only [swap,join,map_add,map_sub,P.idem,sub_self,zero_add,Prod.mk.injEq]
  constructor <;> abel

lemma swap_norm (p : Vec d × Vec d) :
    mass (P.swap p).1 + mass (P.swap p).2 = mass p.1 + mass p.2 := by
  have he (x y : Vec d × Vec d) :
      score (P.swap x).1 y.1 + score (P.swap x).2 y.2 =
        score x.1 (P.swap y).1 + score x.2 (P.swap y).2 := by
    have hs (x y : Vec d) : star (P.op x) ⬝ᵥ y = star x ⬝ᵥ P.op y := P.symm _ _
    simp only [score,swap,join,star_add,star_sub,dotProduct_add,dotProduct_sub,
      add_dotProduct,sub_dotProduct,hs]
    ring
  have h := he p (P.swap p)
  rw [P.swap_twice] at h
  apply Complex.ofReal_injective
  simpa only [score,dot_mass,Complex.ofReal_add] using h

def swapEquiv : (Vec d × Vec d) ≃ₗ[ℂ] (Vec d × Vec d) where
  toFun := P.swap
  invFun := P.swap
  left_inv := P.swap_twice
  right_inv := P.swap_twice
  map_add' p q := by
    simp only [swap,join,Prod.fst_add,Prod.snd_add,map_add,Prod.mk_add_mk,Prod.mk.injEq]
    constructor <;> abel
  map_smul' a p := by
    apply Prod.ext <;>
      simp only [swap,join,Prod.smul_fst,Prod.smul_snd,map_smul,RingHom.id_apply,smul_add,smul_sub]

private def joint (p : Vec d × Vec d) : ℝ≥0∞ :=
  ENNReal.ofReal (exp (-(mass p.1 + mass p.2)) / (π ^ d * π ^ d))

private theorem joint_eq (d : ℕ) :
    (gaussian d).prod (gaussian d) = volume.withDensity (joint (d := d)) := by
  rw [gaussian_density,prod_withDensity (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  simp only [joint,mass,neg_add,Real.exp_add,← div_mul_div_comm]
  rw [ENNReal.ofReal_mul (by positivity)]

theorem preserving :
    MeasurePreserving P.swap ((gaussian d).prod (gaussian d)) ((gaussian d).prod (gaussian d)) := by
  let T := P.swapEquiv.restrictScalars ℝ
  have hm : Measurable P.swap := T.toLinearMap.continuous_of_finiteDimensional.measurable
  refine ⟨hm,?_⟩
  let c := ENNReal.ofReal |(LinearMap.det T.toLinearMap)⁻¹|
  have : (volume : Measure (Vec d × Vec d)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (Vec d)) (volume : Measure (Vec d))
  have hc : Measure.map P.swap volume = c • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume T.isUnit_det'.ne_zero
  have hf : Measurable (joint (d := d)) := by unfold joint mass; fun_prop
  let μ := (gaussian d).prod (gaussian d)
  have hp : Measure.map P.swap μ = c • μ := by
    unfold μ
    rw [joint_eq]
    ext s hs
    rw [Measure.map_apply hm hs,smul_apply,withDensity_apply _ hs,
      withDensity_apply _ (hm hs),← setLIntegral_smul_measure,← hc,setLIntegral_map hs hf hm]
    simp only [joint,P.swap_norm]
  have h1 := congrArg (fun ν : Measure (Vec d × Vec d) => ν Set.univ) hp
  simp [Measure.map_apply hm,μ] at h1
  rw [hp,← h1,one_smul]

theorem split_integral {f : Vec d → ℝ} (hf : Integrable f (gaussian d)) :
    (∫ g, f g ∂gaussian d) = ∫ g, ∫ u, f (P.join g u) ∂gaussian d ∂gaussian d := by
  have h : MeasurePreserving (fun p : Vec d × Vec d => P.join p.1 p.2)
      ((gaussian d).prod (gaussian d)) (gaussian d) :=
    measurePreserving_fst.comp P.preserving
  have he := integral_map h.measurable.aemeasurable
    (show AEStronglyMeasurable f _ from h.map_eq.symm ▸ hf.aestronglyMeasurable)
  rw [h.map_eq] at he
  exact he.trans (integral_prod _ (h.integrable_comp_of_integrable hf))

lemma split_integrable {f : Vec d → ℝ} (hf : Integrable f (gaussian d)) :
    Integrable (fun g => ∫ u, f (P.join g u) ∂gaussian d) (gaussian d) := by
  have h : MeasurePreserving (fun p : Vec d × Vec d => P.join p.1 p.2)
      ((gaussian d).prod (gaussian d)) (gaussian d) :=
    measurePreserving_fst.comp P.preserving
  exact (h.integrable_comp_of_integrable hf).integral_prod_left

lemma score_join (x g u : Vec d) :
    score x (P.join g u) = score (P.op x) u + score x (g - P.op g) := by
  rw [join,score_add,P.symm,add_comm]

end Projector
end C1.BL
