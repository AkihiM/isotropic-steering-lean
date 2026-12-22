import C1.SmallFrame
import C1.ErrorIntegralMix

/-! Adding independent noises does not spoil the Bessel bound. Shrink each
linear test to its projected length for the disk comparison, at the cost
of shrinking its center by the same factor. -/
noncomputable section
open Matrix MeasureTheory Real Finset Filter
namespace C1.BL
variable {d n : ℕ}

lemma resize (v : Vec d) {r : ℝ} (hr : 0 ≤ r) (hv : r ≤ mass v) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ mass ((s:ℂ) • v) = r := by
  rcases eq_or_lt_of_le (mass_nonneg v) with h|h
  · exact ⟨0,le_rfl,zero_le_one,by simp [mass,show r = 0 by linarith]⟩
  refine ⟨√(r / mass v),sqrt_nonneg _,sqrt_le_one.mpr ((div_le_one h).mpr hv),?_⟩
  simp only [mass,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,← mul_sum,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [sq_sqrt (by positivity)]
  exact div_mul_cancel₀ _ h.ne'

lemma score_rescale (v g : Vec d) (s : ℝ) : score ((s:ℂ) • v) g = (s:ℂ) * score v g := by
  simp [score,star_smul,smul_dotProduct]

lemma scaled_bound (a : ℂ) {s : ℝ} (h₀ : 0 ≤ s) (h₁ : s ≤ 1) :
    ‖(s:ℂ) * a‖^2 ≤ ‖a‖^2 := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h₀]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) h₁) _

theorem rescaled_disks (v : Fin n → Vec d) (w r : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hr : ∀ i, 0 ≤ r i) (hu : ∀ i, r i ≤ 1) (hv : ∀ i, r i ≤ mass (v i))
    (hb : ∀ g : Vec d, ∑ i, w i * ‖score (v i) g‖^2 ≤ mass g)
    (a : Fin n → ℂ) {x : ℝ} (hx : 0 ≤ x)
    {A : ℝ} (hA : 0 ≤ A) {f : Vec d → ℝ}
    (hf : ∀ g, f g ≤ A * exp (-(∑ i, if x < ‖score (v i) g + a i‖^2 then
      w i * r i else 0))) :
    (∫ g, f g ∂gaussian d) ≤ A * exp (kappa *
      ((∑ j, w j * (1-r j)) - (∑ j, w j)*exp (-x))) := by
  choose s hs hs' he using fun i => resize (v i) (hr i) (hv i)
  let u (i) := (s i : ℂ) • v i
  have hn (i) : mass (u i) = r i := he i
  have hb' (g) : ∑ i, w i * ‖score (u i) g‖^2 ≤ mass g := by
    refine le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i)) (hb g)
    rw [show u i = _ from rfl,score_rescale]
    exact scaled_bound _ (hs i) (hs' i)
  have hu' (i) := (hn i).le.trans (hu i)
  simp_rw [← hn]
  refine projected_disks u w hw hu' hb' (fun i => (s i:ℂ)*a i) hx hA (fun g => ?_)
  refine (hf g).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (neg_le_neg (sum_le_sum fun i _ => ?_))) hA)
  rw [hn]
  unfold u
  rw [score_rescale,← mul_add]
  have h := scaled_bound (score (v i) g + a i) (hs i) (hs' i)
  split
  next hh => rw [ite_eq_left (hh.trans_le h)]
  · split
    · exact mul_nonneg (hw i) (hr i)
    · exact le_rfl

lemma mixed_sq (a b : ℂ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖(√t:ℂ)*a + (√(1-t):ℂ)*b‖^2 ≤ ‖a‖^2 + ‖b‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sqrt_nonneg _),abs_of_nonneg (sqrt_nonneg _)]
  have h : (√t)^2+(√(1-t))^2=1 := by rw [sq_sqrt ht.1,sq_sqrt (sub_nonneg.mpr ht.2)];ring
  linarith only [sq_nonneg (√(1-t)*‖a‖ - √t*‖b‖),congrArg (fun r => r*(‖a‖^2+‖b‖^2)) h]

end C1.BL

namespace C1.Frame
open Volume
variable {d n : ℕ} (F : Frame d n) (K : Sets n)

def smallMix (t : ℝ) (i : Fin n) : Vec (d+n) :=
  Fin.append ((√t:ℂ) • projected F.v K i) ((√(1-t):ℂ) • (Pi.single i 1 : Vec n))

lemma smallMix_score (t : ℝ) (i : Fin n) (g : Vec (d+n)) :
    BL.score (F.smallMix K t i) g =
      (√t:ℂ) * BL.score (projected F.v K i) (headBlock g) + (√(1-t):ℂ) * tailBlock g i := by
  rw [BL.score,smallMix,append_dot]
  simp [star_smul,smul_dotProduct,BL.score]

variable (hK : (Volume.gram F.v K).det ≠ 0)
include hK in
lemma smallMix_mass {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (i : Fin n) :
    mass (projected F.v K i) ≤ mass (F.smallMix K t i) := by
  have hi : mass (Pi.single i (1:ℂ) : Vec n) = 1 := by
    simp [mass,Pi.single_apply,apply_ite norm,ite_pow]
  have he : mass (F.smallMix K t i) = t * mass (projected F.v K i) + (1-t) := by
    conv_rhs => rhs; rw [← mul_one (1-t)]; rhs; rw [← hi]
    unfold mass smallMix
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right,Pi.smul_apply,smul_eq_mul,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,sq_sqrt ht.1,
      sq_sqrt (sub_nonneg.mpr ht.2),← Finset.mul_sum]
  rw [he]
  nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2)
    (sub_nonneg.mpr (F.projected_norm K hK i))]

include hK in
lemma smallMix_bessel {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (g : Vec (d+n)) :
    ∑ i, F.w i * ‖BL.score (F.smallMix K t i) g‖^2 ≤ mass g := by
  have he : mass g = mass (headBlock g (d := d)) + mass (tailBlock g (d := d)) := by
    unfold mass
    rw [Fin.sum_univ_add]
    rfl
  rw [he]
  refine le_trans ?_ (add_le_add (F.projected_bessel K hK
    (headBlock g (d := d))) (le_refl (mass (tailBlock g (d := d)))))
  unfold mass
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [F.smallMix_score]
  refine (mul_le_mul_of_nonneg_left (BL.mixed_sq _ _ ht) (F.pos i).le).trans ?_
  rw [mul_add]
  exact add_le_add le_rfl (mul_le_of_le_one_left (sq_nonneg _)
    (weight_le_one _ _ F.pos F.unit F.tight i))

include hK in
theorem small_mixed (a : Fin n → ℂ) {x t : ℝ} (hx : 0 ≤ x) (ht : t ∈ Set.Icc (0:ℝ) 1)
    {f : Vec (d+n) → ℝ} (hf : ∀ g, f g ≤ F.smallMass K x
      (fun i => BL.score (F.smallMix K t i) g + a i)) :
    (∫ g, f g ∂gaussian (d+n)) ≤ F.inclusionMass K *
      exp (BL.kappa * (K.card - (d:ℝ)*exp (-x))) := by
  have hh := BL.rescaled_disks (F.smallMix K t) F.w
    (fun i => mass (projected F.v K i)) (fun i => (F.pos i).le)
    (fun _ => mass_nonneg _) (F.projected_norm K hK) (F.smallMix_mass K hK ht)
    (F.smallMix_bessel K hK ht) a hx (F.inclusionMass_pos K hK).le
    (fun g => (hf g).trans (F.small_pointwise K hK x _))
  rwa [F.projected_deficit K hK,F.sum_w] at hh

end C1.Frame
