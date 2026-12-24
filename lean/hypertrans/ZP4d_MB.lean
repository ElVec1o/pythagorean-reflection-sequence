import ZP4b_GammaV
import ZP4c_MellinG
import Mathlib.Analysis.MellinInversion

/-!
# ZP4d: the Mellin–Barnes representation of `G`

For `c > 1` and `x > 0`:
`G(x) = (1/2πi) ∫_{(c)} Γ(s) ζ(s)² (2πx)^{-s} ds = (1/2π) ∫_ℝ Γ(c+iy) ζ(c+iy)² (2πx)^{-(c+iy)} dy`.
Mellin inversion (`mellinInv_mellin_eq`) applied to ZP4c; vertical integrability from ZP4b.
-/

namespace HT.R.ZP4

open Complex Real MeasureTheory Set LSeries

noncomputable section

/-- The Mellin–Barnes integrand `Γ(s) (2π)^{-s} ζ(s)²`. -/
def MBint (s : ℂ) : ℂ := Complex.Gamma s * (2 * π : ℂ) ^ (-s) * riemannZeta s ^ 2

theorem Gamma_differentiableAt_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ Complex.Gamma s := by
  refine differentiableAt_Gamma s (fun m h => ?_)
  have h1 := congrArg Complex.re h
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  simp at h1; linarith

theorem zeta_differentiableAt_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    DifferentiableAt ℂ riemannZeta s :=
  differentiableAt_riemannZeta (by intro h; rw [h] at hs; simp at hs)

theorem MBint_differentiableAt {s : ℂ} (hs : 1 < s.re) : DifferentiableAt ℂ MBint s := by
  have hp : DifferentiableAt ℂ (fun s : ℂ => (2 * π : ℂ) ^ (-s)) s :=
    DifferentiableAt.const_cpow (differentiableAt_id.neg) (Or.inl (by
      exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)))
  exact ((Gamma_differentiableAt_of_re_pos (by linarith)).mul hp).mul
    ((zeta_differentiableAt_of_one_lt_re hs).pow 2)

theorem continuous_line {f : ℂ → ℂ} {c : ℝ} (hf : ∀ y : ℝ, DifferentiableAt ℂ f (c + y * I)) :
    Continuous fun y : ℝ => f (c + y * I) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  have hl : ContinuousAt (fun y : ℝ => (c : ℂ) + y * I) y := by fun_prop
  exact ContinuousAt.comp (f := fun y : ℝ => (c : ℂ) + y * I) (hf y).continuousAt hl

theorem norm_MBint_le {c : ℝ} (hc : 1 < c) (y : ℝ) :
    ‖MBint (c + y * I)‖ ≤
      ((2 * π) ^ (-c) * (∑' n, ‖term dseq c n‖)) * ‖Complex.Gamma (c + y * I)‖ := by
  set s : ℂ := c + y * I
  have hsre : s.re = c := by simp [s]
  have hs : 1 < s.re := by rw [hsre]; exact hc
  rw [MBint, ← LSeries_dseq hs, norm_mul, norm_mul]
  have h2pi : ‖(2 * π : ℂ) ^ (-s)‖ = (2 * π) ^ (-c) := by
    rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
      norm_cpow_eq_rpow_re_of_pos (by positivity)]
    simp [hsre]
  have hL : ‖LSeries dseq s‖ ≤ ∑' n, ‖term dseq c n‖ := by
    have hsum : Summable fun n => ‖term dseq s n‖ := (LSeriesSummable_dseq hs).norm
    have heq : (fun n => ‖term dseq s n‖) = fun n => ‖term dseq c n‖ := by
      funext n; rw [norm_term_eq, norm_term_eq, hsre]; simp
    rw [LSeries]
    refine (norm_tsum_le_tsum_norm hsum).trans (le_of_eq ?_)
    rw [heq]
  rw [h2pi]
  calc ‖Complex.Gamma s‖ * (2 * π) ^ (-c) * ‖LSeries dseq s‖
      ≤ ‖Complex.Gamma s‖ * (2 * π) ^ (-c) * ∑' n, ‖term dseq c n‖ :=
        mul_le_mul_of_nonneg_left hL (by positivity)
    _ = _ := by ring

theorem verticalIntegrable_mellin_Gr {c : ℝ} (hc : 1 < c) : VerticalIntegrable (mellin Gr) c := by
  have heq : (fun y : ℝ => mellin Gr (c + y * I)) = fun y : ℝ => MBint (c + y * I) := by
    funext y; rw [MBint, mellin_Gr_zeta (by simpa using hc)]
  unfold VerticalIntegrable
  rw [heq]
  have hcont : Continuous fun y : ℝ => MBint (c + y * I) :=
    continuous_line (fun y => MBint_differentiableAt (by simpa using hc))
  exact integrable_of_le_Gamma_vert (by linarith) hcont.aestronglyMeasurable (norm_MBint_le hc)

/-- **MB1** (Mellin-inversion form). -/
theorem Gfun_eq_mellinInv {c x : ℝ} (hc : 1 < c) (hx : 0 < x) :
    HT.R.ZP8.Gfun x = mellinInv c (mellin Gr) x := by
  have hcont : ContinuousAt Gr x :=
    (HT.R.ZP8.Gfun_differentiableAt (x := (x : ℂ)) (by simpa using hx)).continuousAt.comp
      Complex.continuous_ofReal.continuousAt
  exact (mellinInv_mellin_eq c Gr hx (mellinConvergent_Gr hc) (verticalIntegrable_mellin_Gr hc)
    hcont).symm

/-- The MB integrand at height `y`. -/
def MBline (c x y : ℝ) : ℂ :=
  Complex.Gamma (c + y * I) * riemannZeta (c + y * I) ^ 2 * ((2 * π * x : ℝ) : ℂ) ^ (-(c + y * I))

theorem MBline_eq {c x : ℝ} (hx : 0 < x) (y : ℝ) :
    MBline c x y = (x : ℂ) ^ (-((c : ℂ) + y * I)) * MBint (c + y * I) := by
  rw [MBline, MBint, show ((2 * π * x : ℝ) : ℂ) = ((2 * π : ℝ) : ℂ) * (x : ℂ) by push_cast; ring,
    mul_cpow_ofReal_nonneg (by positivity) hx.le]
  push_cast
  ring

/-- **MB1**: `G(x) = (1/2π) ∫ Γ(c+iy) ζ(c+iy)² (2πx)^{-(c+iy)} dy` for `c > 1`, `x > 0`. -/
theorem Gfun_eq_MB {c x : ℝ} (hc : 1 < c) (hx : 0 < x) :
    HT.R.ZP8.Gfun x = (1 / (2 * π)) * ∫ y : ℝ,
      Complex.Gamma (c + y * I) * riemannZeta (c + y * I) ^ 2 *
        ((2 * π * x : ℝ) : ℂ) ^ (-(c + y * I)) := by
  rw [Gfun_eq_mellinInv hc hx, mellinInv, real_smul]
  push_cast
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have := MBline_eq (c := c) hx y
  simp only [MBline] at this
  simp only [smul_eq_mul]
  rw [mellin_Gr_zeta (by simp; linarith)]
  push_cast at this ⊢
  rw [this, MBint]

/-- The integrand of MB1 is integrable on the line `Re s = c`. -/
theorem integrable_MBline {c x : ℝ} (hc : 1 < c) (hx : 0 < x) : Integrable (MBline c x) := by
  have hcont : Continuous (MBline c x) := by
    have : MBline c x = fun y : ℝ => (x : ℂ) ^ (-((c : ℂ) + y * I)) * MBint (c + y * I) := by
      funext y; exact MBline_eq hx y
    rw [this]
    refine continuous_line (f := fun s => (x : ℂ) ^ (-s) * MBint s) (fun y => ?_)
    exact (DifferentiableAt.const_cpow differentiableAt_id.neg
      (Or.inl (ofReal_ne_zero.mpr hx.ne'))).mul (MBint_differentiableAt (by simp; linarith))
  refine integrable_of_le_Gamma_vert (c := c) (by linarith) hcont.aestronglyMeasurable
    (K := x ^ (-c) * ((2 * π) ^ (-c) * (∑' n, ‖term dseq c n‖))) (fun y => ?_)
  rw [MBline_eq hx y, norm_mul, norm_cpow_eq_rpow_re_of_pos hx]
  simp only [neg_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_MBint_le hc y) (by positivity)

end

end HT.R.ZP4

#print axioms HT.R.ZP4.Gfun_eq_MB
#print axioms HT.R.ZP4.integrable_MBline
