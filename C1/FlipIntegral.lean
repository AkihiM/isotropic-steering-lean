import C1.FlipCharge
import C1.FlipRMS

/-! Integrating the weighted single-disk change after a second pin. -/
noncomputable section
open Real MeasureTheory Matrix
namespace C1.Frame
open ErrorIntegral
variable {d n : ℕ} [NeZero n] (F : Frame d n)

/-- Only a small-maximum estimate remains here. A conditional survival
fraction is bounded uniformly in the two complex coordinates. -/
def FlipSmall (c C : ℝ) : Prop :=
  ∀ i j, F.correlation i j < 1 → ∀ z : ℂ, 0 < ‖z‖^2 → ∀ a : ℂ,
    (∫ g, F.survival i j z (pin (F.compressedDirection i j) a g) ∂gaussian d) ≤
      (C * exp (-c * m d (‖z‖^2)))^2

omit [NeZero n] in
lemma coord_unit {i j : Fin n} (h : F.correlation i j < 1) :
    mass (F.compressedDirection i j) = 1 := by
  apply F.compressed_unit i j
  have hp := F.pairMass_pos h
  rw [F.pairMass_weight] at hp
  exact (pos_of_mul_pos_right hp (F.pos i).le).ne'

variable (A : Fin n → Mat d)

def flipFactor (i : Fin n) (z : ℂ) (c C : ℝ) :=
  C * exp (-c * m d (‖z‖^2)) * (100 * ((1 + |‖z‖^2-log d|)*F.size A i))

lemma weighted_single (hd : 2 ≤ d)
    {c C : ℝ} (hC : 0 < C) (h : F.FlipSmall c C) {i j : Fin n}
    (hij : F.correlation i j < 1) (z : ℂ) (hz : 0 < ‖z‖^2)
    {f : Vec d → ℝ} {N : ℝ} (hn : 0 ≤ N) (hf : Integrable f (gaussian d))
    (hm : ∀ u : Vec d, mass u = 1 → ∀ a : ℂ,
      Tie.RMS (fun g => f (pin u a g)) (N * (1 + ‖a‖^2))) :
    (∫ g in F.hit i j z, F.survival i j z g * |f g| ∂gaussian d)
      ≤ (C * exp (-c * m d (‖z‖^2)) * N) * (72 * flipRate d (‖z‖^2) (F.corr i j)) := by
  let u := F.compressedDirection i j
  have hu : mass u = 1 := F.coord_unit hij
  let G := (F.hit i j z).indicator (fun g => F.survival i j z g * |f g|)
  have hi : Integrable G (gaussian d) := F.share_int hij z hf
  have hh (a : ℂ) : (∫ g, G (pin u a g) ∂gaussian d) ≤
      (C * exp (-c * m d (‖z‖^2)) * N) * bandCost d (‖z‖^2) (F.corr i j) (‖a‖^2) := by
    have he (g) : pin u a g ∈ F.hit i j z ↔
        ‖a‖^2 ∈ bandSet d (‖z‖^2) (F.corr i j) := by
      change ‖star u ⬝ᵥ pin u a g‖^2 ∈ bandSet d (‖z‖^2) (F.corr i j) ↔ _
      rw [inner_pin hu]
    by_cases ha : ‖a‖^2 ∈ bandSet d (‖z‖^2) (F.corr i j)
    · have hmeas : Measurable (pin u a) := by unfold pin dotProduct; fun_prop
      have hs := (hm u hu a).fractional
        (fun g => F.survival i j z (pin u a g)) (F.survival_int hij z hmeas)
        (fun g => (F.survival_bounds hij z _).1) (fun g => (F.survival_bounds hij z _).2)
        (mul_pos hC (exp_pos _)) (h i j hij z hz a)
      unfold G bandCost
      simp only [Set.indicator, he, ha, ite_true]
      exact hs.trans_eq (mul_assoc _ _ _).symm
    · unfold G bandCost
      simp only [Set.indicator, he, ha, ite_false]
      simp
  rw [← integral_indicator (F.hit_meas i j z)]
  change (∫ g, G g ∂gaussian d) ≤ _
  rw [integral_pin hu hi]
  refine (integral_mono (integrate_pin hu hi) ((bandCost_int _ _ _).const_mul _) hh).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (band_integral hd hz (sqrt_nonneg _) (F.corr_le_one i j))
    (by positivity)

end C1.Frame
