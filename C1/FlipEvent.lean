import C1.FlipCover
import C1.RadiusJoin

/-! A discrepancy between the selected index and the centered disk test
can be charged to a single competing member of the sampled basis. -/
noncomputable section
open Matrix Real Finset MeasureTheory
open scoped ComplexConjugate
namespace C1.Frame
open ErrorIntegral
variable {d n : ℕ} (F : Frame d n)

def coord (i j : Fin n) (g : Vec d) := star (F.compressedDirection i j) ⬝ᵥ g

lemma coord_pin (i j : Fin n) (z : ℂ) (g : Vec d) :
    star (F.v j) ⬝ᵥ pin (F.v i) z g = (star (F.v j) ⬝ᵥ F.v i) * z +
      (√(1-(F.corr i j)^2) : ℂ)*F.coord i j g := by
  let v := Volume.projected F.v {i} j
  have he : 1-(F.corr i j)^2 = Volume.len v ^ 2 := by
    rw [F.corr_sq,show v = Volume.projected F.v {i} j from rfl,Volume.singleton_projected F.v F.unit,
      Volume.residual_len F.v F.unit]; rfl
  have hl : 0 ≤ Volume.len v := sqrt_nonneg _
  rw [he,Real.sqrt_sq hl]
  have hr : (Volume.len v : ℂ) * F.coord i j g = star v ⬝ᵥ g := by
    conv_rhs => rw [← Volume.reconstruct v]
    rw [star_smul,smul_dotProduct,Complex.star_def,Complex.conj_ofReal]; rfl
  rw [hr,show v = Volume.projected F.v {i} j from rfl, Volume.singleton_projected F.v F.unit]
  simp only [Volume.residual,pin,star_sub,star_smul,dotProduct_add,sub_dotProduct,
    dotProduct_smul,smul_dotProduct,smul_eq_mul,Complex.star_def]
  rw [← reverse_inner (F.v j) (F.v i)]
  ring

def hit (i j : Fin n) (z : ℂ) : Set (Vec d) :=
  {g | ‖F.coord i j g‖^2 ∈ bandSet d (‖z‖^2) (F.corr i j)}

lemma hit_meas (i j : Fin n) (z : ℂ) : MeasurableSet (F.hit i j z) :=
  (show Measurable (fun g => ‖F.coord i j g‖^2) by unfold coord dotProduct; fun_prop)
    (bandSet_meas _ _ _)

lemma hit_of_flip (hd : 2 ≤ d) (i j : Fin n) (z : ℂ) (hz : 0 < ‖z‖^2) (g : Vec d)
    (h : (‖z‖^2 ≤ ‖F.coord i j g‖^2 ∧ F.X (pin (F.v i) z g) j ≤ ‖z‖^2) ∨
      (‖F.coord i j g‖^2 ≤ ‖z‖^2 ∧ ‖z‖^2 ≤ F.X (pin (F.v i) z g) j)) :
    g ∈ F.hit i j z := by
  have he : ‖(star (F.v j) ⬝ᵥ F.v i) * z‖ = F.corr i j * √(‖z‖^2) := by
    rw [norm_mul,F.corr_eq,Real.sqrt_sq (norm_nonneg _),reverse_inner (F.v j) (F.v i),Complex.norm_conj]
  simp only [X,F.coord_pin i j] at h
  exact band_cover hd hz (sqrt_nonneg _) (F.corr_le_one i j) he h

variable [NeZero n]
def winSet (i : Fin n) (z : ℂ) (S : Sets n) : Set (Vec d) :=
  {g | F.winner S (pin (F.v i) z g) = i}

def survive (i : Fin n) (z : ℂ) (S : Sets n) :=
  F.winSet i z S ∪ F.cleanSet i (‖z‖^2) S

lemma winSet_meas (i : Fin n) (z : ℂ) (S : Sets n) : MeasurableSet (F.winSet i z S) :=
  measurableSet_eq_fun ((F.winner_measurable S).comp (F.pin_cont i z).measurable) measurable_const

lemma survive_meas (i : Fin n) (z : ℂ) (S : Sets n) : MeasurableSet (F.survive i z S) :=
  (F.winSet_meas i z S).union (F.clean_meas i _ S)

theorem exists_hit (hd : 2 ≤ d) (i : Fin n) (z : ℂ) (hz : 0 < ‖z‖^2)
    (S : Sets n) (hs : S.Nonempty) (g : Vec d)
    (h : ¬(g ∈ F.winSet i z S ↔ g ∈ F.cleanSet i (‖z‖^2) S)) :
    i ∈ S ∧ g ∈ F.survive i z S ∧ ∃ j ∈ S.erase i, g ∈ F.hit i j z := by
  let u := pin (F.v i) z g
  obtain ⟨hm,hx⟩ := F.wins hs u
  by_cases he : F.winner S u = i
  · rw [he] at hm hx
    have ht : g ∈ F.winSet i z S := he
    refine ⟨hm,Or.inl ht,?_⟩
    by_contra! hbad
    refine h (iff_of_true ht ⟨hm,?_⟩)
    intro j hj
    by_contra! hj'
    have hb := hx j (mem_of_mem_erase hj)
    rw [show u = pin _ _ _ from rfl,F.X_pin] at hb
    exact hbad j hj (F.hit_of_flip hd i j z hz g (Or.inl ⟨hj'.le,hb⟩))
  · have ht : g ∈ F.cleanSet i (‖z‖^2) S := by
      by_contra h'
      exact h (iff_of_false he h')
    have hj := mem_erase.mpr ⟨he,hm⟩
    refine ⟨ht.1,Or.inr ht,F.winner S u,hj,F.hit_of_flip hd i _ z hz g (Or.inr
      ⟨ht.2 _ hj,?_⟩)⟩
    exact (F.X_pin i z g).symm.le.trans (hx i ht.1)

end C1.Frame
