import C1.MomentStein

/-! Recombine the two real derivatives on each complex coordinate
before summing over the coordinates. -/
noncomputable section
open Matrix MeasureTheory Finset
open scoped ComplexConjugate
namespace C1.Moment
open ErrorIntegral Tie
variable {d n : ℕ} (D : Test) (S : Finset (Fin n)) (V : Fin n → Vec d)
    (T : Mat d)
def e (k : Fin d) : Vec d := Pi.single k 1
def e' (k : Fin d) := Complex.I • e k

lemma e_re (k : Fin d) (g : Vec d) : lin (e k) g = (g k).re := by
  simp [lin,e,dotProduct,Pi.single_apply]
lemma e_im (k : Fin d) (g : Vec d) : lin (e' k) g = (g k).im := by
  simp [lin,e',e,dotProduct,Pi.single_apply]

lemma transfer (hT : T.IsHermitian) (v g : Vec d) : lin (T *ᵥ v) g = lin v (T *ᵥ g) := by
  rw [lin,star_mulVec,← dotProduct_mulVec,hT.eq]
  rfl

lemma combine_parts (hT : T.IsHermitian) (g : Vec d) :
    (∑ k, (part D S V (T *ᵥ e k) (e k) g + part D S V (T *ᵥ e' k) (e' k) g)) =
      2 * ((quad T g - tr T) * value D S V g) := by
  have he (k) : part D S V (T *ᵥ e k) (e k) g + part D S V (T *ᵥ e' k) (e' k) g =
      2 * (((star (g k) * (T *ᵥ g) k).re - (T k k).re) * value D S V g) := by
    simp only [part,transfer T hT,e_re,e_im]
    simp only [e',e,mulVec_smul,mulVec_single_one,col_apply,Pi.smul_apply,smul_eq_mul,
      Complex.star_def,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
      Complex.I_re,Complex.I_im]
    ring
  simp only [he,← mul_sum,← sum_mul,sum_sub_distrib,quad,tr,trace,diag_apply,dotProduct,
    Pi.star_apply,Complex.re_sum]

lemma pair_sum (p z g : ℂ) :
    g.re * pairing z p + g.im * pairing z (Complex.I * p) = pairing z (p * g) := by
  simp only [pairing_expand,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im]
  ring

lemma combine_terms (hT : T.IsHermitian) (i : Fin n) (g : Vec d) :
    (∑ k, (term D S V (T *ᵥ e k) (e k) i g + term D S V (T *ᵥ e' k) (e' k) i g)) =
      D.active (S.erase i) V i (T *ᵥ V i) g := by
  let z := D.grad (Test.probe V g i)
  have he (k) : term D S V (T *ᵥ e k) (e k) i g + term D S V (T *ᵥ e' k) (e' k) i g =
      value D (S.erase i) V g * pairing z (star (V i k) * (T *ᵥ g) k) := by
    have hv : Test.probe V (e k) i = star (V i k) := by simp [Test.probe,e]
    have hw : Test.probe V (e' k) i = Complex.I * star (V i k) := by
      rw [e',Test.probe,dotProduct_smul,smul_eq_mul]; exact congrArg (Complex.I * ·) hv
    simp only [term,transfer T hT,e_re,e_im,hv,hw]
    rw [← pair_sum (star (V i k)) z ((T *ᵥ g) k)]
    unfold z
    ring
  simp only [he,← mul_sum,Test.active,star_mulVec T,← dotProduct_mulVec,hT.eq]
  unfold value z pairing
  rw [← Complex.re_sum,← Finset.mul_sum]
  rfl

theorem ibp_smooth (hT : T.IsHermitian) :
    2 * (∫ g, (quad T g - tr T) * value D S V g ∂gaussian d) =
      ∑ i ∈ S, ∫ g, D.active (S.erase i) V i (T *ᵥ V i) g ∂gaussian d := by
  have hp (k) : Integrable (fun g => part D S V (T *ᵥ e k) (e k) g +
      part D S V (T *ᵥ e' k) (e' k) g) (gaussian d) :=
    (part_int _ _ _ _ _).add (part_int _ _ _ _ _)
  have ht (i k) : Integrable (fun g => term D S V (T *ᵥ e k) (e k) i g +
      term D S V (T *ᵥ e' k) (e' k) i g) (gaussian d) :=
    (term_int _ _ _ _ _ _).add (term_int _ _ _ _ _ _)
  rw [← integral_const_mul]
  simp_rw [← combine_parts D S V T hT,← combine_terms D S V T hT]
  rw [integral_finsetSum _ fun k _ => hp k]
  simp_rw [integral_add (part_int _ _ _ _ _) (part_int _ _ _ _ _),
    part_stein,← sum_add_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun k _ => ht i k]
  exact sum_congr rfl fun k _ => (integral_add (term_int _ _ _ _ _ _) (term_int _ _ _ _ _ _)).symm
end C1.Moment
