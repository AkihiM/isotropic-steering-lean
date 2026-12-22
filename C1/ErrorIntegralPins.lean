import C1.ErrorIntegralRegressionMix

/-! Conditioning simultaneously on the two active coordinates. -/
noncomputable section
open Real MeasureTheory Set Matrix Finset
namespace C1
open ErrorIntegral
variable {q d n : ℕ}

lemma pin_orthogonal {u v : Vec q} (h : star u ⬝ᵥ v = 0) (z : ℂ) (g : Vec q) :
    star v ⬝ᵥ pin u z g = star v ⬝ᵥ g := by
  rw [pin, dotProduct_add, dotProduct_smul, reverse_inner v u, h, map_zero, smul_zero, add_zero]

lemma pin_decomp (a b : Vec q) (ha : mass a = 1) (hb : mass b = 1)
    (h : 0 < 1-‖star a ⬝ᵥ b‖^2) :
    let u := Volume.normalized (b - (star a ⬝ᵥ b) • a)
    mass u = 1 ∧ star a ⬝ᵥ u = 0 ∧
      b = (star a ⬝ᵥ b) • a + (√(1-‖star a ⬝ᵥ b‖^2):ℂ) • u := by
  let w := b - (star a ⬝ᵥ b) • a
  have hm : mass w = 1-‖star a ⬝ᵥ b‖^2 := by unfold w; rw [mass_residual a b ha, hb]
  have hw : w ≠ 0 := mt mass_eq_zero.mpr (hm.trans_gt h).ne'
  refine ⟨Volume.unit_normalized _ hw, ?_, ?_⟩
  · rw [Volume.normalized, dotProduct_smul, dotProduct_sub, dotProduct_smul, dot_mass,
      ha, Complex.ofReal_one, smul_eq_mul, smul_eq_mul, mul_one, sub_self, mul_zero]
  · rw [← hm, show √(mass w) = Volume.len w from rfl, Volume.reconstruct w]
    exact (add_sub_cancel _ _).symm

/-- Smooth test disintegration for two Gaussian coordinates. -/
theorem pin_twice_integral (a b : Vec q) (ha : mass a = 1) (hb : mass b = 1)
    (h : 0 < 1-‖star a ⬝ᵥ b‖^2) (f : Vec q → ℝ)
    (hf : Continuous f) {B : ℝ} (hB : ∀ g, |f g| ≤ B) :
    (∫ g, f g ∂gaussian q) =
      ∫ z, ∫ y, ∫ g, f (pin a z
        (pin (Volume.normalized (b - (star a ⬝ᵥ b) • a)) y g)) ∂gaussian q
          ∂gaussianLine ∂gaussianLine := by
  rw [integral_pin ha (int_bdd hf hB)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  exact integral_pin (pin_decomp a b ha hb h).1
    (int_bdd (f := fun g => f (pin a z g))
      (by unfold pin dotProduct; fun_prop) (fun g => hB _))

namespace Frame
variable (F : Frame d n)

def pinPoint (i j : Fin n) (t : ℝ) (z w : ℂ) (g : Vec (d+n)) (l : Fin n) :=
  if l = i then z else if l = j then w else
    star (F.regDirection i j t l) ⬝ᵥ g + F.regShift i j t z w l

@[fun_prop] lemma pinPoint_cont (i j : Fin n) (t : ℝ) :
    Continuous (fun p : ℂ × ℂ × Vec (d+n) => F.pinPoint i j t p.1 p.2.1 p.2.2) := by
  apply continuous_pi
  intro l
  unfold pinPoint regShift dotProduct
  split_ifs <;> fun_prop

lemma pinPoint_eval {i j : Fin n} (h : F.correlation i j < 1) {t : ℝ}
    (ht : t ∈ Ioc (0:ℝ) 1) (z y : ℂ) (g : Vec (d+n)) :
    let a := F.mix t i
    let b := F.mix t j
    let u := Volume.normalized (b - (star a ⬝ᵥ b) • a)
    let w := star (F.mixCorr i j t) * z + (√(F.mixGap i j t):ℂ) * y
    Test.probe (F.mix t) (pin a z (pin u y g)) = F.pinPoint i j t z w g := by
  let a := F.mix t i
  let b := F.mix t j
  let u := Volume.normalized (b - (star a ⬝ᵥ b) • a)
  let w := star (F.mixCorr i j t) * z + (√(F.mixGap i j t):ℂ) * y
  let G := pin a z (pin u y g)
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
  obtain ⟨hu,hao,hb⟩ := pin_decomp a b (F.mix_unit ht' i) (F.mix_unit ht' j) (F.mixGap_pos h ht')
  have hi : star a ⬝ᵥ G = z := inner_pin (F.mix_unit ht' i) _ _
  have hj : star b ⬝ᵥ G = w := by
    have hu' : star u ⬝ᵥ G = y := (pin_orthogonal hao z _).trans (inner_pin hu _ _)
    conv_lhs => arg 1; arg 1; rw [hb]
    rw [star_add, star_smul, star_smul, add_dotProduct, smul_dotProduct, smul_dotProduct,
      hi, hu', smul_eq_mul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
    rfl
  change Test.probe (F.mix t) G = F.pinPoint i j t z w g
  funext l
  rw [pinPoint, Test.probe]
  split
  next he => subst l; exact hi
  split
  next he => subst l; exact hj
  next hli hlj =>
    have hl : l ∉ ({i,j} : Finset (Fin n)) := by simp [hli, hlj]
    let r := F.regDirection i j t l
    have hr : star a ⬝ᵥ r = 0 := F.regDirection_left h hl ht
    have hs : star b ⬝ᵥ r = 0 := F.regDirection_right h hl ht
    have hv : star u ⬝ᵥ r = 0 := by
      unfold u
      rw [Volume.normalized, star_smul, smul_dotProduct, star_sub, star_smul, sub_dotProduct,
        smul_dotProduct, hr, hs, smul_zero, sub_zero, smul_zero]
    have he : star (F.regDirection i j t l) ⬝ᵥ G = star (F.regDirection i j t l) ⬝ᵥ g :=
      (pin_orthogonal hr _ _).trans (pin_orthogonal hv _ _)
    rw [← he, F.regDirection_mix, star_sub, star_add, star_smul, star_smul, sub_dotProduct,
      add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, regShift]
    change star (F.mix t l) ⬝ᵥ G = star (F.mix t l) ⬝ᵥ G -
      (star (F.regA i j t l) * (star a ⬝ᵥ G) + star (F.regA j i t l) * (star b ⬝ᵥ G)) + _
    rw [hi, hj, sub_add_cancel]

def pinnedPair (T : Test) (S : Finset (Fin n)) (i j : Fin n) (t : ℝ) (z w : ℂ) :=
  ∫ g, F.pairTest T S i j (F.pinPoint i j t z w g) ∂gaussian (d+n)

theorem smoothPair_pinned (T : Test) (S : Finset (Fin n)) {i j : Fin n}
    (h : F.correlation i j < 1) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    F.smoothPair T S i j t =
      ∫ z, ∫ y, F.pinnedPair T S i j t z
        (star (F.mixCorr i j t) * z + (√(F.mixGap i j t):ℂ) * y)
          ∂gaussianLine ∂gaussianLine := by
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
  unfold smoothPair
  rw [pin_twice_integral _ _ (F.mix_unit ht' i) (F.mix_unit ht' j)
    (F.mixGap_pos h ht') _ (by fun_prop) (fun g => F.pairTest_le T S i j _)]
  simp_rw [F.pinPoint_eval h ht, pinnedPair]

end Frame
end C1
