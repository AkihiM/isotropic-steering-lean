import C1.WinnerCentered
import C1.PairTie

/-! §3 conditional fourth moment, retaining the cancellation in β.
The proof works separately for every Hermitian perturbation. -/
noncomputable section
open MeasureTheory Real Matrix Filter
namespace C1.Fourth
variable {d : ℕ}

lemma add_fourth (x y : ℝ) : (x+y)^4 ≤ 8*(x^4+y^4) := by
  have h1 : (x+y)^2 ≤ 2*(x^2+y^2) := by nlinarith [sq_nonneg (x-y)]
  have h2 : (x^2+y^2)^2 ≤ 2*(x^4+y^4) := by nlinarith [sq_nonneg (x^2-y^2)]
  linarith only [pow_le_pow_left₀ (sq_nonneg _) h1 2,h2]

lemma three_fourth (b y l : ℝ) :
    (b+y+2*l)^4 ≤ 64*b^4 + 64*y^4 + 128*l^4 := by
  linarith only [add_fourth b y,add_fourth (b+y) (2*l)]

def coeff := 64 + 64 * (16*line^2) + 128 * line

lemma coeff_nonneg : 0 ≤ coeff := by
  have := line_nonneg
  unfold coeff
  positivity

theorem shifted (M : Mat d) (hM : M.IsHermitian) (v : Vec d) (b N : ℝ)
    (hb : |b| ≤ N) (hm : hs M ≤ N) (hv : √(mass v) ≤ N) :
    let f (g) := b + (quad M g - tr M) + 2*Tie.lin v g
    Integrable (fun g => f g ^4) (gaussian d) ∧ (∫ g, f g ^4 ∂gaussian d) ≤ coeff*N^4 := by
  let f (g) := b + (quad M g - tr M) + 2*Tie.lin v g
  let F (g) := 64*b^4 + 64*(quad M g - tr M)^4 + 128*Tie.lin v g ^4
  have hfg (g) : f g ^4 ≤ F g := three_fourth _ _ _
  obtain ⟨hi,hq⟩ := centered M hM
  obtain ⟨hi',hl⟩ := lin v
  have hI : Integrable (fun g => 64*b^4 + 64*(quad M g - tr M)^4) (gaussian d) :=
    (integrable_const _).add (hi.const_mul _)
  have hF : Integrable F (gaussian d) := hI.add (hi'.const_mul _)
  have hf : Integrable (fun g => f g ^4) (gaussian d) := by
    have hi'' : Integrable f (gaussian d) := ((integrable_const _).add
      ((integrable_quad M).sub (integrable_const _))).add ((Tie.lin_int v).const_mul _)
    refine hF.mono' (hi''.aemeasurable.pow_const 4).aestronglyMeasurable (ae_of_all _ fun g => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact hfg _
  refine ⟨hf,(integral_mono hf hF hfg).trans ?_⟩
  unfold F
  rw [integral_add hI (hi'.const_mul _),integral_add (integrable_const _) (hi.const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul,integral_const_mul,coeff]
  have h1 : b^4 ≤ N^4 := by
    rw [← Even.pow_abs (by decide : Even (4:ℕ))]
    exact pow_le_pow_left₀ (abs_nonneg _) hb _
  have h2 := hq.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (hs_nn _) hm 4) (by positivity))
  have h3 : mass v ^2 ≤ N^4 := by
    have h := pow_le_pow_left₀ (sqrt_nonneg _) hv 4
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq_sqrt (mass_nonneg _)] at h
    exact h
  linarith only [h1,h2,hl.trans (mul_le_mul_of_nonneg_right h3 line_nonneg)]

end C1.Fourth

namespace C1.Frame
variable {d n : ℕ} (F : Frame d n) (B : Fin n → Mat d)

lemma pinned_mean_size (i : Fin n) (x : ℝ) :
    |tr (B i) + (x-1) * quad (B i) (F.v i)| ≤ (1+|x-log d|) * F.size B i := by
  have h1 : |F.beta B i| ≤ F.size B i :=
    (le_add_of_nonneg_right (hs_nn _)).trans (le_add_of_nonneg_right (by positivity))
  have h2 : |quad (B i) (F.v i)| ≤ F.size B i := by
    rw [← tr_mul_proj]
    refine (tr_mul_hs _ _).trans ?_
    rw [hs_proj _ (F.norm_one i),mul_one]
    exact F.hs_le_size B i
  rw [show tr (B i) + (x-1) * quad (B i) (F.v i) =
    F.beta B i + (x-log d) * quad (B i) (F.v i) by unfold beta; ring,add_mul,one_mul]
  exact (abs_add_le _ _).trans (add_le_add h1 (by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)))

lemma pinned_linear_size (hL : 1 ≤ log d) (i : Fin n) (z : ℂ) :
    √(mass (z • F.off B i)) ≤ (1+|‖z‖^2-log d|) * F.size B i := by
  have h1 : √(log d)*√(mass (F.off B i)) ≤ F.size B i :=
    le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (hs_nn _))
  have hL' : 0 ≤ log d := by linarith
  have hz : ‖z‖ ≤ (1+|‖z‖^2-log d|) * √(log d) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt hL']
    have h := le_abs_self (‖z‖^2-log d)
    nlinarith only [h, abs_nonneg (‖z‖^2-log d),sq_nonneg |‖z‖^2-log d|,
      mul_le_mul_of_nonneg_left hL (abs_nonneg (‖z‖^2-log d)),
      mul_nonneg (sq_nonneg |‖z‖^2-log d|) hL']
  have he : √(mass (z • F.off B i)) = ‖z‖ * √(mass (F.off B i)) := by
    simp only [mass,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,← Finset.mul_sum,
      sqrt_mul (sq_nonneg _),sqrt_sq (norm_nonneg _)]
  rw [he]
  refine (mul_le_mul_of_nonneg_right hz (sqrt_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

theorem pinned_fourth (hL : 1 ≤ log d) (hB : ∀ i, (B i).IsHermitian) :
    F.PinnedFourth B Fourth.coeff := by
  intro i
  refine ⟨Fourth.quad_sq_int _ (hB i),fun z => ?_⟩
  let Q := 1 - proj (F.v i)
  let M := Q * B i * Q
  let b := tr (B i) + (‖z‖^2-1) * quad (B i) (F.v i)
  let v := z • F.off B i
  let N := (1+|‖z‖^2-log d|) * F.size B i
  have hQ : Qᴴ = Q := compl_star _
  have hI : Q * Q = Q := comp_idem _ (proj_idem _ (F.norm_one i))
  have hm : M.IsHermitian := by
    change (Q*B i*Q)ᴴ = _
    rw [conjTranspose_mul,conjTranspose_mul,hQ,(hB i).eq,← Matrix.mul_assoc]
  have hM : hs M ≤ N :=
    (hs_project_right _ hQ hI _).trans ((hs_project_left _ hQ hI _).trans
      ((F.hs_le_size B i).trans (le_mul_of_one_le_left (F.size_nonneg B i) (by simp))))
  have hh := Fourth.shifted M hm v b N (F.pinned_mean_size B i _) hM
    (F.pinned_linear_size B hL i z)
  have he (g) : quad (B i) (pin (F.v i) z g) =
      b + (quad M g - tr M) + 2*Tie.lin v g := by
    have ht : tr M = tr (B i) - quad (B i) (F.v i) := pin_tr _ _ (F.norm_one i)
    rw [pin_expand _ (hB i),ht]
    unfold b M v off Q
    ring
  simp_rw [he]
  refine ⟨Fourth.sq_int ?_ hh.1,hh⟩
  simp_rw [← he]
  unfold quad mulVec dotProduct pin
  fun_prop

end C1.Frame

namespace C1

theorem uniform_fourth : UniformFourth := by
  refine ⟨Fourth.coeff,Fourth.coeff_nonneg,?_⟩
  have hL := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hL.eventually (eventually_ge_atTop 1)] with d hd n hn F B hB
  exact F.pinned_fourth B hd hB

theorem uniform_winners_of_small (h : UniformSmall) : UniformWinners :=
  uniform_winners_of_small_fourth h uniform_fourth

end C1
