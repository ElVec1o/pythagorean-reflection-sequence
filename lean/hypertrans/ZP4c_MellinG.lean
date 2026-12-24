import ZP4a_Dseries
import ZP8a
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet

/-!
# ZP4c: the Mellin transform of `G(t) = ∑ d(n) e^{-2πnt}`

`∫₀^∞ t^{s-1} G(t) dt = Γ(s) (2π)^{-s} ∑ d(n) n^{-s} = Γ(s) (2π)^{-s} ζ(s)²` for `Re s > 1`
(`hasSum_mellin`).  Also `G` is Mellin-convergent at every real `σ > 1`.
-/

namespace HT.R.ZP4

open Complex Real MeasureTheory Set LSeries

noncomputable section

/-- `G` on the positive reals. -/
def Gr (t : ℝ) : ℂ := HT.R.ZP8.Gfun (t : ℂ)

theorem dseq_zero : dseq 0 = 0 := by simp [dseq]

theorem hasSum_Gr {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => dseq n * ((Real.exp (-(2 * π * n) * t) : ℝ) : ℂ)) (Gr t) := by
  have hs : Summable (fun n => HT.R.ZP8.Gterm n (t : ℂ)) :=
    (HT.R.ZP8.summable_norm_Gterm (x := (t : ℂ)) (by simpa using ht)).of_norm
  convert hs.hasSum using 1
  funext n
  rw [HT.R.ZP8.Gterm, dseq, ofReal_exp]
  push_cast; ring_nf

theorem summable_norm_dseq_div {s : ℂ} (hs : 1 < s.re) :
    Summable fun n : ℕ => ‖dseq n‖ / (2 * π * n) ^ s.re := by
  have h := (LSeriesSummable_dseq hs).norm
  have h2 := h.mul_left (((2 * π) ^ s.re)⁻¹)
  refine h2.congr (fun n => ?_)
  rw [norm_term_eq]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [dseq_zero]
  · rw [if_neg hn, Real.mul_rpow (by positivity) (Nat.cast_nonneg _)]
    have : 0 < (n : ℝ) ^ s.re := Real.rpow_pos_of_pos (by positivity) _
    have : 0 < (2 * π) ^ s.re := Real.rpow_pos_of_pos (by positivity) _
    field_simp

/-- **Mellin transform of `G`.** -/
theorem mellin_Gr {s : ℂ} (hs : 1 < s.re) :
    mellin Gr s = Gamma s * (2 * π : ℂ) ^ (-s) * LSeries dseq s := by
  have hp : ∀ n : ℕ, dseq n = 0 ∨ 0 < 2 * π * n := by
    intro n; rcases eq_or_ne n 0 with rfl | hn
    · left; exact dseq_zero
    · right; have : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      positivity
  have h := hasSum_mellin (a := dseq) (p := fun n : ℕ => 2 * π * n) (F := Gr) hp (by linarith)
    (fun t ht => hasSum_Gr ht) (summable_norm_dseq_div hs)
  rw [← h.tsum_eq, LSeries, ← tsum_mul_left]
  congr 1
  funext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [dseq_zero]
  · rw [term_of_ne_zero hn, ofReal_mul, mul_cpow_ofReal_nonneg (by positivity) (Nat.cast_nonneg _),
      cpow_neg]
    have h1 : (((2 * π : ℝ)) : ℂ) ^ s ≠ 0 := by
      rw [Ne, cpow_eq_zero_iff, not_and_or]; left
      exact ofReal_ne_zero.mpr (by positivity)
    have h2 : ((n : ℝ) : ℂ) ^ s ≠ 0 := by
      rw [Ne, cpow_eq_zero_iff, not_and_or]; left
      exact_mod_cast hn
    push_cast at h1 h2 ⊢
    field_simp

theorem mellin_Gr_zeta {s : ℂ} (hs : 1 < s.re) :
    mellin Gr s = Gamma s * (2 * π : ℂ) ^ (-s) * riemannZeta s ^ 2 := by
  rw [mellin_Gr hs, LSeries_dseq hs]

/-- `G` is Mellin-convergent at real `σ > 1` (its Mellin integral is non-zero). -/
theorem mellinConvergent_Gr {σ : ℝ} (hσ : 1 < σ) : MellinConvergent Gr σ := by
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  have hne : mellin Gr σ ≠ 0 := by
    rw [mellin_Gr_zeta hs]
    refine mul_ne_zero (mul_ne_zero (Gamma_ne_zero_of_re_pos (by linarith)) ?_)
      (pow_ne_zero 2 (riemannZeta_ne_zero_of_one_lt_re hs))
    rw [Ne, cpow_eq_zero_iff, not_and_or]; left
    exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
  exact Integrable.of_integral_ne_zero hne

end

end HT.R.ZP4

#print axioms HT.R.ZP4.mellin_Gr_zeta
#print axioms HT.R.ZP4.mellinConvergent_Gr
