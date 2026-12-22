import C1.FaceWinner
import C1.FlipRMS

/-! The normal component of the vector field on a disk face.
Controlling it by the individual column length is essential when summing. -/
noncomputable section
open MeasureTheory Matrix Real
namespace C1
namespace Tie
variable {d : ℕ}

lemma lin_half (w g : Vec d) : 2 * lin (((2:ℂ)⁻¹) • w) g = lin w g := by
  simp [lin,star_smul,smul_dotProduct,Complex.mul_re]

lemma half_len (v : Vec d) : len (((2:ℂ)⁻¹) • v) = len v / 2 := by
  rw [len_smul,norm_inv]; norm_num; ring

lemma lin_pin_rms (v u : Vec d) (hu : mass u = 1) (a : ℂ) :
    RMS (fun g => lin v (pin u a g)) (4*(1+‖a‖^2)*len v) := by
  have h := pin_linear_rms (((2:ℂ)⁻¹) • v) u hu a
  simp_rw [lin_half,half_len] at h
  exact h.mono (by linarith)

lemma pin_lin (w v : Vec d) (z : ℂ) (g : Vec d) :
    lin (z • w) (pin v z g) = ‖z‖^2 * (star v ⬝ᵥ w).re +
      lin ((1-proj v) *ᵥ (z • w)) g := by
  rw [pin_formula,lin,dotProduct_add,Complex.add_re,lin,star_mulVec,← dotProduct_mulVec,
    compl_star,star_smul,dotProduct_smul,smul_dotProduct,smul_eq_mul,smul_eq_mul,← mul_assoc,
    Complex.star_def,Complex.mul_conj, Complex.normSq_eq_norm_sq,Complex.re_ofReal_mul,
    reverse_inner w v,Complex.conj_re]

end Tie
namespace Frame
open Tie
variable {d n : ℕ} (F : Frame d n)

def faceFn (T : Mat d) (i : Fin n) (z : ℂ) (g : Vec d) :=
  F.field T i z (pin (F.v i) z g)
def faceVec (T : Mat d) (i : Fin n) (z : ℂ) :=
  (1-proj (F.v i)) *ᵥ (z • (T *ᵥ F.v i))

lemma faceFn_eq (T : Mat d) (i : Fin n) (z : ℂ) (g : Vec d) :
    F.faceFn T i z g = ‖z‖^2 * quad T (F.v i) + lin (F.faceVec T i z) g :=
  pin_lin _ _ _ _

lemma faceFn_int (T : Mat d) (i : Fin n) (z : ℂ) :
    Integrable (F.faceFn T i z) (gaussian d) := by
  have he := funext (F.faceFn_eq T i z)
  rw [he]
  exact (integrable_const _).add (lin_int _)

lemma field_diag (T : Mat d) (i : Fin n) :
    |quad T (F.v i)| ≤ len (T *ᵥ F.v i) := by
  simpa only [len_unit (F.norm_one i),one_mul,quad,lin] using lin_le (F.v i) (T *ᵥ F.v i)

lemma field_rms (T : Mat d) (i : Fin n) (z : ℂ) (u : Vec d) (hu : mass u = 1) (a : ℂ) :
    RMS (fun g => F.faceFn T i z (pin u a g))
      (10*(1+‖z‖^2)*len (T *ᵥ F.v i)*(1+‖a‖^2)) := by
  have hp := projected_le _ (compl_star (F.v i)) (comp_idem _ (proj_idem _ (F.norm_one i)))
    (z • (T *ᵥ F.v i))
  rw [len_smul] at hp
  have hv : len (F.faceVec T i z) ≤ (1+‖z‖^2) * len (T *ᵥ F.v i) := hp.trans
    (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (‖z‖-1)]) (len_nn _))
  simp_rw [F.faceFn_eq]
  refine ((RMS.const _).add (lin_pin_rms _ u hu a)).mono ?_
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  have hn := len_nn (T *ᵥ F.v i)
  linarith only [mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 1+‖a‖^2),
    mul_le_mul_of_nonneg_left (F.field_diag T i) (sq_nonneg ‖z‖), hn,
    mul_nonneg (sq_nonneg ‖a‖) (mul_nonneg (by positivity : 0 ≤ 1+‖z‖^2) hn)]

end Frame
end C1
