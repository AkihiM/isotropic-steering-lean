import C1.ResidualIntegral
import C1.Successor
import C1.FlipResult

/-! Transferring the two centered estimates from dimension N to N+1. -/
noncomputable section
open Real MeasureTheory Matrix
namespace C1.Frame
open ErrorIntegral
variable {d n : ℕ}

/-- The centered disk moment of §7 in a space with no prescribed columns. -/
def MomentEstimate (G : Frame d n) (c C : ℝ) : Prop :=
  ∀ x, 0 < x → ∀ T : Mat d, T.IsHermitian →
    |G.diskMoment x T + x*exp (-x)*(1-exp (-x))^(d-1)*tr T| ≤
      C * hs T * √G.D * core c d x

variable (F : Frame (d+1) n)

lemma lower_D (hd : 2 ≤ d) (i : Fin n) (V : Slice (F.v i)) :
    (F.lower i V).D ≤ F.compressedD (log (d+1:ℕ)) i := by
  have : NeZero d := ⟨by omega⟩
  rw [← F.lower_defect i V]
  exact (F.lower i V).defect_mono (log_step hd).1

theorem restore_scalar (hd : 2 ≤ d) {c C b : ℝ} (hb : 0 ≤ b)
    (hbc : 2*b ≤ c) (hC : 0 ≤ C)
    (h : ∀ (m : ℕ) [NeZero m] (G : Frame d m), G.ScalarEstimate c C) :
    F.RestoredScalar b (4*C) := by
  intro i x hx
  have : NeZero d := ⟨by omega⟩
  have : NeZero (F.remaining i) := F.remaining_ne i
  obtain ⟨V⟩ := slice_exists _ (F.norm_one i)
  let G := F.lower i V
  have he := h _ G x hx
  rw [F.lower_clean i V,Nat.add_sub_cancel]
  rw [show 1-G.tail x-(1-exp (-x))^d = -(G.tail x-(1-(1-exp (-x))^d)) by ring,abs_neg]
  have h1 := mul_le_mul_of_nonneg_left (F.lower_D hd i V) hC
  refine he.trans ((mul_le_mul h1 ((to_core hd c hx.le).trans (core_step hd hx.le hb hbc))
    (integrand_nonneg _ _ _ hd hx.le) ((mul_nonneg hC G.D_nonneg).trans h1)).trans_eq ?_)
  ring

theorem restore_moment (hd : 2 ≤ d) {c C b : ℝ} (hb : 0 ≤ b)
    (hbc : 2*b ≤ c) (hC : 0 ≤ C)
    (h : ∀ (m : ℕ) [NeZero m] (G : Frame d m), G.MomentEstimate c C) :
    F.RestoredMoment b (4*C) := by
  intro i x hx T ht he
  have : NeZero d := ⟨by omega⟩
  have : NeZero (F.remaining i) := F.remaining_ne i
  obtain ⟨V⟩ := slice_exists _ (F.norm_one i)
  have hm := h _ (F.lower i V) x hx (V.form T) (V.form_hermitian _ ht)
  rw [V.tr_form T he,V.hs_form T he] at hm
  rw [F.lower_moment i V x T he,show d+1-2=d-1 by omega]
  have hn := hs_nn T
  refine hm.trans ((mul_le_mul (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (F.lower_D hd i V)) (by positivity)) (core_step hd hx.le hb hbc)
      (core_nonneg hd c hx.le) (by positivity)).trans_eq ?_)
  ring

end C1.Frame
