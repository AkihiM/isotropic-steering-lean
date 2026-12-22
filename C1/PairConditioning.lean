import C1.PairLocal

/-! Exact disintegration by two successive orthogonal Gaussian exchanges.
No conditional expectation or almost-everywhere version of the prescribed
value map is needed. -/
noncomputable section
open Matrix Real MeasureTheory
open scoped ENNReal ComplexConjugate
namespace C1
namespace Tie
variable {d : ℕ}

lemma lintegral_pin {u : Vec d} (hu : mass u = 1) {f : Vec d → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ g, f g ∂gaussian d) = ∫⁻ z, ∫⁻ g, f (pin u z g) ∂gaussian d ∂gaussianLine := by
  have hp := gaussian_pin u hu
  have he := lintegral_map (μ := gaussianLine.prod (gaussian d)) hf hp.measurable
  rw [hp.map_eq] at he
  exact he.trans (lintegral_prod _ (hf.comp hp.measurable).aemeasurable)
end Tie

namespace Frame
open Tie
variable {d n : ℕ} (F : Frame d n)

def innovation (i j : Fin n) := F.v j - (star (F.v i) ⬝ᵥ F.v j) • F.v i
def orthogonal (i j : Fin n) := Volume.normalized (F.innovation i j)
def noiseScale (i j : Fin n) := √(1 - F.ov i j)
def secondCoord (i j : Fin n) (a z : ℂ) :=
  (star (F.v j) ⬝ᵥ F.v i) * a + (F.noiseScale i j : ℂ) * z

lemma pairQ_null {i j : Fin n} (h : F.correlation i j < 1) (k : Fin n)
    (hk : k ∈ ({i,j} : Sets n)) : F.pairQ i j *ᵥ F.v k = 0 := by
  have hc := Volume.Q_kills F.v _ (F.gram_pair_unit h)
  funext l
  exact congrArg (fun M => M l ⟨k,hk⟩) hc

lemma residual_mass (i j : Fin n) : mass (F.innovation i j) = 1 - F.ov i j := by
  rw [innovation,mass_residual _ _ (F.norm_one _),F.norm_one]
  rfl

lemma orthogonal_unit {i j : Fin n} (h : F.correlation i j < 1) :
    mass (F.orthogonal i j) = 1 := by
  refine Volume.unit_normalized _ ?_
  intro hz
  have hm := (mass_eq_zero.mpr hz).symm.trans (F.residual_mass i j)
  change 0 = 1 - F.correlation i j ^ 2 at hm
  nlinarith only [hm,h,show 0 ≤ F.correlation i j from norm_nonneg _]

lemma innovation_formula (i j : Fin n) :
    F.innovation i j = (F.noiseScale i j : ℂ) • F.orthogonal i j := by
  rw [noiseScale,← F.residual_mass]
  exact (Volume.reconstruct _).symm

lemma pin_orthogonal {i j : Fin n} (h : F.correlation i j < 1) (a z : ℂ) (g : Vec d) :
    pin (F.v i) a (pin (F.orthogonal i j) z g) =
      F.pairPinned i j a (F.secondCoord i j a z) g := by
  let u := F.orthogonal i j
  let v := pin (F.v i) a (pin u z g)
  let Q := F.pairQ i j
  have h₀ : star (F.v i) ⬝ᵥ u = 0 := by
    simp only [u,orthogonal,Volume.normalized,innovation,dotProduct_smul,dotProduct_sub,dot_mass,
      F.norm_one,Complex.ofReal_one,smul_eq_mul,mul_one,sub_self,mul_zero]
  have h₁ : star u ⬝ᵥ F.v i = 0 := by rw [reverse_inner,h₀,map_zero]
  have h₂ : star (F.v i) ⬝ᵥ v = a := inner_pin (F.norm_one i) _ _
  have h₃ : star u ⬝ᵥ v = z := by
    unfold v
    rw [pin,dotProduct_add,dotProduct_smul,h₁,smul_zero,add_zero]
    exact inner_pin (F.orthogonal_unit h) _ _
  have h₄ : star (F.v j) ⬝ᵥ v = F.secondCoord i j a z := by
    have hf : F.v j = (F.noiseScale i j : ℂ) • u + (star (F.v i) ⬝ᵥ F.v j) • F.v i :=
      sub_eq_iff_eq_add.mp (F.innovation_formula i j)
    conv_lhs => rw [hf]
    rw [star_add,star_smul,star_smul,add_dotProduct,smul_dotProduct,smul_dotProduct,h₂,h₃,
      Complex.star_def,Complex.conj_ofReal,← reverse_inner (F.v j),add_comm]
    rfl
  have hq (k) (hk : k ∈ ({i,j} : Sets n)) : Q *ᵥ F.v k = 0 := F.pairQ_null h k hk
  have hq₀ : Q *ᵥ u = 0 := by
    simp only [u,orthogonal,Volume.normalized,mulVec_smul,innovation,mulVec_sub,
      hq i (by simp),hq j (by simp),smul_zero,sub_self]
  have hq₁ : Q *ᵥ v = Q *ᵥ g := by
    simp only [v,pin,mulVec_add,mulVec_smul,hq₀,hq i (by simp),smul_zero,add_zero]
  have hq₂ (k) (hk : k ∈ ({i,j} : Sets n)) : star (F.v k) ⬝ᵥ Q *ᵥ g = 0 := by
    have hq' := congrArg (fun v : Vec d => star v ⬝ᵥ g) (F.pairQ_null h k hk)
    simpa only [star_mulVec,← dotProduct_mulVec,F.pairQ_star,star_zero,zero_dotProduct] using hq'
  change v = Q *ᵥ g + _
  rw [add_comm,← sub_eq_iff_eq_add]
  refine F.shift_unique ?_ ?_ ?_
  · rw [dotProduct_sub,h₂,hq₂ i (by simp),sub_zero]
  · rw [dotProduct_sub,h₄,hq₂ j (by simp),sub_zero]
  · change Q *ᵥ (v - Q *ᵥ g) = 0
    rw [mulVec_sub,hq₁,mulVec_mulVec,show Q * Q = Q from F.pairQ_idem h,sub_self]

theorem lintegral_pair {i j : Fin n} (h : F.correlation i j < 1) {f : Vec d → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ g, f g ∂gaussian d) =
      ∫⁻ a, ∫⁻ z, ∫⁻ g, f (F.pairPinned i j a (F.secondCoord i j a z) g)
        ∂gaussian d ∂gaussianLine ∂gaussianLine := by
  rw [lintegral_pin (F.norm_one i) hf]
  refine lintegral_congr fun a => ?_
  have hm : Measurable (fun g => f (pin (F.v i) a g)) := hf.comp (F.pin_cont _ _).measurable
  rw [lintegral_pin (F.orthogonal_unit h) hm]
  simp only [F.pin_orthogonal h]

end Frame
end C1
