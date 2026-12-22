import C1.CenteredTest
import C1.RadialLaw

/-! The last integration in §7 can be done before separating phases. All
leading terms are radial. This proof does not choose a version of a signed
conditional density. -/
noncomputable section
open MeasureTheory Real Set
namespace C1
open ErrorIntegral

def envelope (c : ℝ) (d : ℕ) (x : ℝ) :=
  (1 + m d x)^4 * exp (-c * m d x) * (1 + |x - log d|) *
    (1 + (1 + x) / √(d : ℝ)) * delta d x

lemma envelope_nonneg {d : ℕ} (hd : 2 ≤ d) (c : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ envelope c d x := by
  have := delta_nonneg hd hx
  unfold envelope m
  positivity

lemma envelope_integral {d : ℕ} (hd : 2 ≤ d) {c : ℝ} (hc : 0 < c) :
    Integrable (fun z : ℂ => d * envelope c d (‖z‖^2)) gaussianLine ∧
    (∫ z : ℂ, d * envelope c d (‖z‖^2) ∂gaussianLine) ≤ (4*coeff c 4 1)/log d := by
  have hm : Measurable (fun x => d * envelope c d x) := by unfold envelope m delta; fun_prop
  have he : (fun x => exp (-x) * (d * envelope c d x)) = integrand c 4 1 d := by
    funext x; unfold envelope integrand m; ring
  rw [gaussianLine_radial_int hm,integral_gaussian_radius hm,he]
  exact estimate hc 4 1 hd

namespace Frame
variable {d n : ℕ} [NeZero n] (F : Frame d n) (A : Fin n → Mat d)

def pinnedY (i : Fin n) := F.pinnedMean i (F.onWin i (quad (A i)))

def PinnedEstimate (c C : ℝ) : Prop :=
  ∀ i (z : ℂ), 0 < ‖z‖^2 →
    |F.pinnedY A i z - F.w i * F.leading A i (‖z‖^2)| ≤
      C * F.cost A i * (d * envelope c d (‖z‖^2))

lemma pinnedY_integrable (i : Fin n) : Integrable (F.pinnedY A i) gaussianLine :=
  F.pinned_integrable i (F.onWin_integrable i (integrable_quad _))

theorem selectedY_integral :
    F.sampleMean (F.selectedY A) = ∫ z, ∑ i, F.pinnedY A i z ∂gaussianLine := by
  rw [integral_finsetSum _ (fun i _ => F.pinnedY_integrable A i)]
  have h := F.onWin_sum (fun i => quad (A i)) (fun _ => integrable_quad _)
  refine h.symm.trans ?_
  exact Finset.sum_congr rfl fun i _ =>
    F.pinned_mean i (F.onWin_integrable i (integrable_quad _))

lemma cancel_w [NeZero d] (hA : F.Centered A) (x : ℝ) :
    ∑ i, F.w i * F.leading A i x = 0 := by
  have he (i) : F.w i = d * F.p i := by
    rw [p, mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne d)]
  simp_rw [he, mul_assoc]
  rw [← Finset.mul_sum, F.leading_cancel A hA, mul_zero]

theorem pinned_error (hd : 2 ≤ d) (hA : F.Centered A) {c C : ℝ} (hc : 0 < c)
    (hC : 0 ≤ C) (h : F.PinnedEstimate A c C) :
    |F.sampleMean (F.selectedY A)| ≤
      C * (2 * (F.D + F.R A)) * (4 * coeff c 4 1 / log d) := by
  have : NeZero d := ⟨by omega⟩
  let M := C * (2 * (F.D + F.R A))
  have hM : 0 ≤ M := mul_nonneg hC (mul_nonneg (by norm_num)
    (add_nonneg F.D_nonneg (F.R_nonneg A)))
  have hp : ∀ᵐ z : ℂ ∂gaussianLine, 0 < ‖z‖^2 := by
    apply ae_iff.mpr
    have he : {a : ℂ | ¬0 < ‖a‖^2} = {a | 0 < ‖a‖^2}ᶜ := rfl
    rw [he,prob_compl_eq_one_sub (by measurability),gaussianLine_tail le_rfl]
    simp
  have hpt : ∀ᵐ z ∂gaussianLine, |∑ i, F.pinnedY A i z| ≤ M * (d * envelope c d (‖z‖^2)) := by
    filter_upwards [hp] with z hz
    have he : ∑ i, F.pinnedY A i z =
        ∑ i, (F.pinnedY A i z - F.w i * F.leading A i (‖z‖^2)) := by
      rw [Finset.sum_sub_distrib,F.cancel_w A hA,sub_zero]
    rw [he]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => h i z hz).trans ?_)
    rw [← Finset.sum_mul,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (F.total_cost A) hC)
      (mul_nonneg (Nat.cast_nonneg _) (envelope_nonneg hd c hz.le))
  rw [F.selectedY_integral]
  have hi : Integrable (fun z => ∑ i, F.pinnedY A i z) gaussianLine :=
    integrable_finsetSum _ fun i _ => F.pinnedY_integrable A i
  refine abs_integral_le_integral_abs.trans ((integral_mono_ae hi.abs
    ((envelope_integral hd hc).1.const_mul M) hpt).trans ?_)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (envelope_integral hd hc).2 hM

end Frame
end C1
