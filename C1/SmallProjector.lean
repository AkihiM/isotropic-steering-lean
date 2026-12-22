import C1.SmallExchange
import C1.SmallMix
import C1.ErrorIntegralLaw

/-! Freeze the prescribed columns of the frame together with their own
independent noises. The projection leaves precisely the small-maximum test
on the residual rows. -/
noncomputable section
open Matrix MeasureTheory Real Finset
namespace C1
variable {d n : ℕ}

lemma append_head (a : Vec d) (b : Vec n) : headBlock (Fin.append a b) = a := by
  funext k; exact Fin.append_left _ _ _
lemma append_tail (a : Vec d) (b : Vec n) : tailBlock (Fin.append a b) = b := by
  funext k; exact Fin.append_right _ _ _
lemma append_blocks (v : Vec (d+n)) : Fin.append (headBlock v (d := d)) (tailBlock v) = v := by
  funext k
  refine Fin.addCases ?_ ?_ k
  · intro i; exact Fin.append_left _ _ _
  · intro i; exact Fin.append_right _ _ _

namespace Frame
open Volume
variable (F : Frame d n) (K : Sets n)

def noiseMask (u : Vec n) := fun k => if k ∈ K then (0:ℂ) else u k

lemma noiseMask_symm (u v : Vec n) :
    star (noiseMask K u) ⬝ᵥ v = star u ⬝ᵥ noiseMask K v := by
  refine sum_congr rfl fun i _ => ?_
  simp only [noiseMask,Pi.star_apply]
  split <;> simp

def remMap : Vec (d+n) →ₗ[ℂ] Vec (d+n) where
  toFun g := Fin.append (Q F.v K *ᵥ headBlock g) (noiseMask K (tailBlock g))
  map_add' g u := by
    have h : headBlock (g+u) (d := d) = headBlock g + headBlock u := rfl
    funext k
    refine Fin.addCases ?_ ?_ k
    · intro i
      simp only [Pi.add_apply,Fin.append_left,h,mulVec_add]
    · intro i
      simp only [Pi.add_apply,Fin.append_right,noiseMask,tailBlock]
      split <;> simp
  map_smul' a g := by
    have h : headBlock (a • g) (d := d) = a • headBlock g := rfl
    funext k
    refine Fin.addCases ?_ ?_ k
    · intro i
      simp only [Pi.smul_apply,Fin.append_left,h,mulVec_smul,RingHom.id_apply]
    · intro i
      simp only [Pi.smul_apply,Fin.append_right,noiseMask,tailBlock,RingHom.id_apply]
      split <;> simp

lemma remMap_eq (g : Vec (d+n)) :
    F.remMap K g = Fin.append (Q F.v K *ᵥ headBlock g) (noiseMask K (tailBlock g)) := rfl

lemma remMap_symm (g u : Vec (d+n)) : BL.score (F.remMap K g) u = BL.score g (F.remMap K u) := by
  rw [BL.score,BL.score,F.remMap_eq,F.remMap_eq,append_dot]
  conv_rhs => lhs; arg 1; rw [← append_blocks g (d := d)]
  rw [append_inner,star_mulVec,← dotProduct_mulVec,Q_star,noiseMask_symm]

variable (hK : (Volume.gram F.v K).det ≠ 0)
include hK in
lemma remMap_idem (g : Vec (d+n)) : F.remMap K (F.remMap K g) = F.remMap K g := by
  rw [F.remMap_eq,F.remMap_eq,append_head,append_tail,mulVec_mulVec,Q_idem _ _ hK]
  congr 1
  funext k
  unfold noiseMask
  split <;> rfl

def remProj (h : (Volume.gram F.v K).det ≠ 0) : BL.Projector (d+n) :=
  ⟨F.remMap K,F.remMap_idem K h,F.remMap_symm K⟩

include hK in
lemma remMap_reg {i j : Fin n} (hi : i ∈ K) (hj : j ∈ K) (t : ℝ) (k : Fin n) :
    F.remMap K (F.regDirection i j t k) =
      if k ∈ K then 0 else F.smallMix K t k := by
  have hv (l : Fin n) (hl : l ∈ K) : Q F.v K *ᵥ F.v l = 0 := F.projected_kills K hK hl
  rw [F.remMap_eq,regDirection,append_head,append_tail]
  simp only [regVector,mulVec_smul,mulVec_sub,mulVec_add,hv i hi,hv j hj,smul_zero,
    add_zero,sub_zero]
  have hn (l : Fin n) : noiseMask K ((√(1-t):ℂ) • noiseVec i j k
      (F.regA i j t k) (F.regA j i t k)) l =
      if k ∈ K then 0 else ((√(1-t):ℂ) • (Pi.single k 1 : Vec n)) l := by
    by_cases he : l ∈ K
    · by_cases hk : k ∈ K
      · simp [noiseMask,he,hk]
      · have hne : l ≠ k := by rintro rfl; contradiction
        simp [noiseMask,he,hk,hne]
    · have hne : l ≠ i := by rintro rfl; contradiction
      have hne' : l ≠ j := by rintro rfl; contradiction
      by_cases hk : k ∈ K
      · have hne'' : l ≠ k := by rintro rfl; contradiction
        simp [noiseMask,he,hk,hne,hne',hne'',noiseVec]
      · simp [noiseMask,he,hk,hne,hne',noiseVec]
  split
  next hk =>
    rw [hv k hk,smul_zero]
    funext r
    refine Fin.addCases ?_ ?_ r
    · intro i'; rw [Fin.append_left]; rfl
    · intro i'; rw [Fin.append_right,hn,ite_eq_left hk]; rfl
  next hk =>
    unfold smallMix projected
    congr 1
    funext l
    exact (hn l).trans (ite_eq_right hk)

include hK in
lemma remMap_std {i j l : Fin n} (hi : i ∈ K) (hj : j ∈ K) (hl : l ∈ K) (t : ℝ) :
    F.remMap K (F.stdDirection i j t l) = 0 := by
  unfold stdDirection
  split
  · let v := (Pi.single (Fin.natAdd d l) 1 : Vec (d+n))
    have hh : headBlock v (d := d) = 0 := by
      funext k
      have hn : Fin.castAdd n k ≠ Fin.natAdd d l := by
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_castAdd,Fin.val_natAdd] at hv
        omega
      simp [v,headBlock,hn]
    have ht : noiseMask K (tailBlock v (d := d)) = 0 := by
      funext k
      by_cases h : k = l
      · simp [noiseMask,h,hl]
      · simp [noiseMask,v,tailBlock,h]
    rw [F.remMap_eq,hh,ht,mulVec_zero]
    funext k
    refine Fin.addCases ?_ ?_ k
    · intro k; exact Fin.append_left _ _ _
    · intro k; exact Fin.append_right _ _ _
  · rw [normalized,map_smul,F.remMap_reg K hK hi hj,ite_eq_left hl,smul_zero]

include hK in
lemma reg_join {i j : Fin n} (h : F.correlation i j < 1)
    (hi : i ∈ K) (hj : j ∈ K) {t : ℝ} (ht : t ∈ Set.Ioc (0:ℝ) 1) (g u : Vec (d+n))
    {l : Fin n} (hl : l ∉ K) :
    (√(F.regVariance i j t l):ℂ) * F.regSample i j t ((F.remProj K hK).join g u) l =
      BL.score (F.smallMix K t l) u +
        BL.score (F.regDirection i j t l) (g - F.remMap K g) := by
  have hl' : l ∉ ({i,j} : Sets n) := by
    exact fun hh => hl ((insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩) hh)
  rw [F.regSample_eq h hl' ht]
  exact ((F.remProj K hK).score_join _ _ _).trans (by
    change BL.score (F.remMap K (F.regDirection i j t l)) u + _ = _
    rw [F.remMap_reg K hK hi hj,ite_eq_right hl]
    rfl)

include hK in
lemma std_join {i j l : Fin n} (hi : i ∈ K) (hj : j ∈ K) (hl : l ∈ K)
    (t : ℝ) (g u : Vec (d+n)) :
    F.regSample i j t ((F.remProj K hK).join g u) l = F.regSample i j t g l := by
  let v := F.stdDirection i j t l
  have he : (F.remProj K hK).op v = 0 := F.remMap_std K hK hi hj hl t
  change BL.score v ((F.remProj K hK).join g u) = BL.score v g
  rw [BL.Projector.score_join,he,
    show BL.score v (g-(F.remProj K hK).op g) = BL.score v g -
      BL.score v ((F.remProj K hK).op g) by rw [BL.score,dotProduct_sub]; rfl,
    ← BL.Projector.symm,he]
  simp [BL.score]

end Frame
end C1
