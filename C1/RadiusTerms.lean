import C1.RadiusBound

/-! The three errors after conditioning on one index. The estimates below
apply to the concrete tests with the original volume probabilities. -/
noncomputable section
open MeasureTheory Real Matrix
namespace C1
open ErrorIntegral

def core (c : ℝ) (d : ℕ) (x : ℝ) :=
  (1 + m d x)^4 * exp (-c * m d x) * (1 + (1 + x) / √(d : ℝ)) * delta d x

lemma core_nonneg {d : ℕ} (hd : 2 ≤ d) (c : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ core c d x := by
  have := delta_nonneg hd hx
  unfold core m
  positivity

lemma envelope_factor (c : ℝ) (d : ℕ) (x : ℝ) :
    envelope c d x = (1 + |x-log d|)*core c d x := by unfold core envelope; ring

namespace Frame
variable {d n : ℕ} (F : Frame d n) (A : Fin n → Mat d)

def radCost (i : Fin n) := F.size A i * (√(F.defect i) + √F.D)

lemma size_hs' (i : Fin n) : hs (A i) ≤ F.size A i := by
  unfold size
  exact (le_add_of_nonneg_left (abs_nonneg _)).trans
    (le_add_of_nonneg_right (by positivity))

lemma meanAt_le (i : Fin n) (x : ℝ) :
    |F.meanAt A i x| ≤ (1 + |x - log d|)*F.size A i := by
  have he : F.meanAt A i x = F.beta A i + (x-log d)*quad (A i) (F.v i) := by
    unfold meanAt beta; ring
  have hb : |F.beta A i| ≤ F.size A i := by
    unfold size
    exact (le_add_of_nonneg_right (hs_nn _)).trans (le_add_of_nonneg_right (by positivity))
  rw [he,add_mul,one_mul]
  refine (abs_add_le _ _).trans (add_le_add hb ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((quad_le_hs _ _ (F.norm_one i)).trans (F.size_hs' A i))
    (abs_nonneg _)

lemma transverse_le' (i : Fin n) : hs (F.transverse A i) ≤ F.size A i := by
  have h := compl_star (F.v i)
  have hi := comp_idem _ (proj_idem _ (F.norm_one i))
  exact (hs_project_right _ h hi _).trans ((hs_project_left _ h hi _).trans (F.size_hs' A i))

lemma compressed_control (hd : 2 ≤ d) (hL : 1 ≤ log d) (i : Fin n) :
    F.compressedD (log d) i ≤ 24*(√(F.defect i) + √F.D) ∧
    √(F.compressedD (log d) i) ≤ 5*(√(F.defect i) + √F.D) := by
  have : NeZero d := ⟨by omega⟩
  have h : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have h0 := F.defect_nonneg i
  have h1 := F.D_nonneg
  have he : F.compressedD (log d) i ≤ 24*(F.D + F.defect i) := by
    refine (F.compression hd hL i).trans ?_
    linarith only [h1,div_le_self (show 0 ≤ 24*F.defect i by positivity) h]
  constructor
  · have hs (x : ℝ) (h : 0 ≤ x) (h' : x ≤ 1) : x ≤ √x := by
      nlinarith only [sq_sqrt h, sqrt_nonneg x, sqrt_le_one.mpr h']
    linarith only [he,hs _ h0 (F.defect_le_one i),hs _ h1 F.D_le_one]
  · apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    nlinarith only [he,h0,h1,sq_sqrt h0, sq_sqrt h1,mul_nonneg (sqrt_nonneg (F.defect i))
      (sqrt_nonneg F.D)]

/-- The scalar and centered moment bounds applied on the compressed frame. -/
def RestoredScalar (c C : ℝ) : Prop :=
  ∀ i x, 0 < x →
    |F.cleanProb i x - (1 - exp (-x))^(d-1)| ≤ C * F.compressedD (log d) i * core c d x

def RestoredMoment (c C : ℝ) : Prop :=
  ∀ i x, 0 < x → ∀ T : Mat d, T.IsHermitian →
    (1 - proj (F.v i))*T*(1-proj (F.v i)) = T →
    |F.cleanMoment i x T + x*exp (-x)*(1-exp (-x))^(d-2)*tr T| ≤
      C * hs T * √(F.compressedD (log d) i) * core c d x

variable [NeZero n]

def FlipEstimate (c C : ℝ) : Prop :=
  ∀ i (z : ℂ), 0 < ‖z‖^2 →
    |F.pinnedY A i z / F.w i -
        F.cleanMean i (‖z‖^2) (fun g => quad (A i) (pin (F.v i) z g))| ≤
      C * (F.size A i * √(F.defect i)) * envelope c d (‖z‖^2)

end Frame
end C1
