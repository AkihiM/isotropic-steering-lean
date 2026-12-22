import C1.Sufficiency
import Mathlib.Analysis.Matrix.PosDef

/-! The Haar parent as an actual POVM. Operations are checked on matrix entries
and on vector states, including arbitrary measurable events. -/
noncomputable section
open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal
namespace C1.Parent
variable {d : ℕ} [NeZero d]

def post (w : Sphere d → ℝ) : Mat d := Matrix.of fun i j =>
  ∫ ψ, (w ψ : ℂ) * ((d:ℂ) * proj ψ.val i j) ∂gaussianSphere d

lemma post_test (w : Sphere d → ℝ) (hw : Measurable w) (hb : ∀ ψ, |w ψ| ≤ 1)
    (x : Vec d) :
    star x ⬝ᵥ post w *ᵥ x =
      ((∫ ψ, w ψ * (d * quad (proj ψ.val) x) ∂gaussianSphere d : ℝ) : ℂ) := by
  have := compact_gaussianSphere d
  let Z (ψ : Sphere d) (i j : Fin d) := (w ψ : ℂ) * ((d:ℂ) * proj ψ.val i j)
  have hi (i j) : Integrable (fun ψ => Z ψ i j) (gaussianSphere d) := by
    have hc : Continuous (fun ψ : Sphere d => (d:ℂ) * proj ψ.val i j) := by
      exact continuous_const.mul (((continuous_apply i).comp continuous_subtypeVal).mul
        (continuous_star.comp ((continuous_apply j).comp continuous_subtypeVal)))
    refine (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).mono
      (((Complex.continuous_ofReal.measurable.comp hw).mul hc.measurable).aestronglyMeasurable) (ae_of_all _ fun ψ => ?_)
    simp only [Z, norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (by positivity) (hb ψ)
  calc
    _ = ∫ ψ, star x ⬝ᵥ (Matrix.of (Z ψ)) *ᵥ x ∂gaussianSphere d := by
      simp only [post,dotProduct,mulVec,of_apply]
      rw [integral_finsetSum _ (fun i _ => (integrable_finsetSum _ (fun j _ =>
        (hi i j).mul_const (x j))).const_mul (star x i))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_const_mul,integral_finsetSum _ (fun j _ => (hi i j).mul_const (x j))]
      simp only [Z,integral_mul_const]
    _ = _ := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (ae_of_all _ fun ψ => ?_)
      have he : Matrix.of (Z ψ) = (w ψ:ℂ) • ((d:ℂ) • proj ψ.val) := rfl
      dsimp only
      rw [he, Matrix.smul_mulVec, Matrix.smul_mulVec,dotProduct_smul,dotProduct_smul,
        smul_eq_mul, smul_eq_mul,proj_mul,dotProduct_smul,smul_eq_mul,reverse_inner x ψ.val,
        Complex.mul_conj,Complex.normSq_eq_norm_sq,quad_proj]
      push_cast
      rfl

lemma post_eq (w : Sphere d → ℝ) (hw : Measurable w) (hb : ∀ ψ, |w ψ| ≤ 1)
    (A : Mat d) (ha : A.IsHermitian)
    (h : ∀ x, (∫ ψ, w ψ * (d * quad (proj ψ.val) x) ∂gaussianSphere d) = quad A x) :
    post w = A := by
  apply ext_iff_dotProduct_mulVec_of_complex.mpr
  intro x
  rw [post_test w hw hb,h]
  exact Complex.ext rfl (isHermitian_iff_im_dotProduct_mulVec_eq_zero_of_complex.mp ha x).symm


def density (x : Vec d) (ψ : Sphere d) : ℝ := d * quad (proj ψ.val) x

omit [NeZero d] in
lemma density_nn (x : Vec d) (ψ : Sphere d) : 0 ≤ density x ψ := by
  rw [density,quad_proj]; positivity

lemma density_int (x : Vec d) : Integrable (density x) (gaussianSphere d) := by
  have := compact_gaussianSphere d
  have hc : Continuous (fun ψ : Sphere d => quad (proj ψ.val) x) := by
    simpa only [Borel.transpose_quad,star_star] using Borel.continuous_test (star x)
  exact (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _

lemma density_mean (x : Vec d) : (∫ ψ, density x ψ ∂gaussianSphere d) = mass x := by
  have h (ψ : Sphere d) : quad (proj ψ.val) x = quad (proj x) ψ.val := by
    rw [quad_proj,quad_proj,reverse_inner,Complex.norm_conj]
  simp_rw [density,h]
  rw [integral_const_mul, gaussianSphere_quad,tr_proj,mul_div_cancel₀ _
    (Nat.cast_ne_zero.mpr (NeZero.ne d) : (d:ℝ) ≠ 0)]

def pick (s : Set (Sphere d)) : Sphere d → ℝ := s.indicator (fun _ => 1)

omit [NeZero d] in
lemma pick_bound (s : Set (Sphere d)) (ψ : Sphere d) : |pick s ψ| ≤ 1 := by
  by_cases h : ψ ∈ s <;> simp [pick,h]

lemma event_test {s : Set (Sphere d)} (hs : MeasurableSet s) (x : Vec d) :
    star x ⬝ᵥ post (pick s) *ᵥ x = ((∫ ψ in s, density x ψ ∂gaussianSphere d : ℝ) : ℂ) := by
  rw [post_test (pick s) (measurable_const.indicator hs) (pick_bound s),← integral_indicator hs]
  congr 2
  funext ψ
  by_cases h : ψ ∈ s <;> simp [pick,h,density]

/-- The parent has density d times the rank-one projection. -/
def haar (d : ℕ) [NeZero d] : POVM d (Sphere d) where
  effect s := post (pick s)
  positive s hs := by
    refine posSemidef_iff_dotProduct_mulVec_of_complex.mpr fun x => ?_
    rw [event_test hs]
    exact_mod_cast integral_nonneg (μ := (gaussianSphere d).restrict s) (density_nn x)
  total := by
    apply ext_iff_dotProduct_mulVec_of_complex.mpr
    intro x
    rw [event_test MeasurableSet.univ,Measure.restrict_univ,density_mean,one_mulVec,dot_mass]
  law x := (gaussianSphere d).withDensity fun ψ => ENNReal.ofReal (density x ψ)
  finite x := by
    apply isFiniteMeasure_withDensity
    rw [← ofReal_integral_eq_lintegral_ofReal (density_int x) (.of_forall (density_nn x))]
    exact ENNReal.ofReal_ne_top
  evaluate x s hs := by
    rw [measureReal_def,withDensity_apply _ hs,← ofReal_integral_eq_lintegral_ofReal
      (density_int x).integrableOn (.of_forall (density_nn x)),ENNReal.toReal_ofReal
      (integral_nonneg (density_nn x)),quad,event_test hs,Complex.ofReal_re]


theorem haar_entry {s : Set (Sphere d)} (hs : MeasurableSet s) (i j : Fin d) :
    (haar d).effect s i j = ∫ ψ in s, (d:ℂ) * proj ψ.val i j ∂gaussianSphere d := by
  rw [← integral_indicator hs]
  change (∫ ψ, (pick s ψ : ℂ) * _ ∂gaussianSphere d) = _
  refine integral_congr_ae (ae_of_all _ fun ψ => ?_)
  by_cases h : ψ ∈ s <;> simp [pick,h]

/-- The very same response kernel works for every matrix entry. -/
theorem postprocessing {η : ℝ} (h : Simulates (gaussianSphere d) (fun ψ => (proj ψ.val)ᵀ) η)
    {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y] (M : POVM d Y) :
    ∃ κ : Kernel (Sphere d) Y, IsMarkovKernel κ ∧ ∀ s, MeasurableSet s →
      post (fun ψ => (κ ψ).real s) = noise η (M.effect s) := by
  obtain ⟨κ,hκ,hk⟩ := h Y M
  refine ⟨κ,hκ,fun s hs => post_eq (fun ψ => (κ ψ).real s) (κ.measurable_coe hs).ennreal_toReal
    (fun ψ => by rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one) _ ?_ ?_⟩
  · exact (hermitian_scale (M.positive s hs).isHermitian _).add
      (hermitian_scale isHermitian_one _)
  · intro x
    have he := hk s hs (star x)
    simp only [Borel.transpose_quad,Borel.cond_quad,star_star] at he
    have hmul (ψ : Sphere d) := mul_left_comm ((κ ψ).real s) (d:ℝ) (quad (proj ψ.val) x)
    simp_rw [hmul]
    rw [integral_const_mul,he,mul_div_cancel₀ _
      (Nat.cast_ne_zero.mpr (NeZero.ne d) : (d:ℝ) ≠ 0)]

end C1.Parent
