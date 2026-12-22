import C1.BLDirection

/-! Recover the logarithmic-gradient contribution of one factor by
summing the real and imaginary directional identities. -/
noncomputable section
open Matrix MeasureTheory Real Finset Filter
open scoped ComplexConjugate
namespace C1.BL
variable {d : ℕ}

lemma R_integral_right {f : ℂ → ℂ} (hf : Integrable f gaussianLine) (a : ℂ) :
    (∫ z, R a (f z) ∂gaussianLine) = R a (∫ z, f z ∂gaussianLine) := by
  simp_rw [R_swap a]
  exact R_integral hf _

namespace Probe
variable {v : Vec d} (P : Probe v) (T : Test) (t : ℝ)

def motion (p : Vec d × ℂ) := P.H p.1 * R (sectionGrad T v t p) (sectionSpeed v t p)
def change (p : Vec d × ℂ) := -sin t * R (P.K p.1) (sectionGrad T v t p)

lemma motion_split (p : Vec d × ℂ) :
    P.motion T t p = P.part T t 1 p * pair (direction v t 1) p +
      P.part T t Complex.I p * pair (direction v t Complex.I) p := by
  rw [motion,part,part,pair_direction,pair_direction,
    show sectionSpeed v t p = speed t (score v p.1) p.2 from rfl]
  rw [← R_sum (sectionGrad T v t p) (speed t (score v p.1) p.2)]
  ring

lemma change_split (p : Vec d × ℂ) :
    P.change T t p = P.part' T t 1 p + P.part' T t Complex.I p := by
  rw [change,part',part',R_smul,R_smul,
    ← R_sum (P.K p.1) (sectionGrad T v t p)]
  ring

lemma motion_integrable :
    Integrable (P.motion T t) ((gaussian d).prod gaussianLine) := by
  exact ((P.motion_int T t 1).add (P.motion_int T t Complex.I)).congr
    (ae_of_all _ fun p => (P.motion_split T t p).symm)

lemma change_integrable :
    Integrable (P.change T t) ((gaussian d).prod gaussianLine) := by
  exact ((P.part'_int T t 1).add (P.part'_int T t Complex.I)).congr
    (ae_of_all _ fun p => (P.change_split T t p).symm)

lemma integrated (hv : mass v = 1) :
    (∫ p, P.motion T t p ∂(gaussian d).prod gaussianLine) =
      (∫ p, P.change T t p ∂(gaussian d).prod gaussianLine) / 2 := by
  have he (e : ℂ) := stein (P.part_int T t e) (P.part'_int T t e)
    (P.motion_int T t e) (P.derivative T t e hv)
  simp_rw [P.motion_split T t,P.change_split T t]
  rw [integral_add (P.motion_int T t 1) (P.motion_int T t Complex.I),
    integral_add (P.part'_int T t 1) (P.part'_int T t Complex.I),he,he,add_div]

lemma identity (hv : mass v = 1) :
    (∫ g, P.H g * T.slope t (score v g) ∂gaussian d) =
      (∫ g, -sin t * R (P.K g) (T.D t (score v g)) ∂gaussian d) / 2 := by
  have h := P.integrated T t hv
  rw [integral_prod _ (P.motion_integrable T t),integral_prod _ (P.change_integrable T t)] at h
  have hm (g : Vec d) :
      (∫ z, P.motion T t (g,z) ∂gaussianLine) = P.H g * T.slope t (score v g) :=
    by simp only [motion]; rw [integral_const_mul]; rfl
  have hc (g : Vec d) : (∫ z, P.change T t (g,z) ∂gaussianLine) =
      -sin t * R (P.K g) (T.D t (score v g)) := by
    simp only [change,sectionGrad]
    rw [integral_const_mul,R_integral_right (T.D_int _ _)]
    rfl
  simpa only [hm,hc] using h

end Probe
end C1.BL
