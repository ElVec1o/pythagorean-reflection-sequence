import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# ZP4b: `Γ` decays like `1/(1+y²)` on vertical lines

`‖Γ s‖ ≤ Γ(Re s)` for `Re s > 0`, and `Γ(s) = Γ(s+2)/(s(s+1))` give
`‖Γ(c+iy)‖ ≤ Γ(c+2) / (min(c²,1) (1+y²))` for `c > 0`.  Hence `Γ` is integrable on vertical lines.
-/

namespace HT.R.ZP4

open Complex Real MeasureTheory Set

noncomputable section

theorem norm_Gamma_le_Gamma_re' {s : ℂ} (hs : 0 < s.re) : ‖Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, GammaIntegral, Real.Gamma_eq_integral hs]
  refine norm_integral_le_of_norm_le (Real.GammaIntegral_convergent hs) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx : (0 : ℝ) < x := hx
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    norm_cpow_eq_rpow_re_of_pos hx]
  simp

theorem norm_Gamma_vert_le {c : ℝ} (hc : 0 < c) (y : ℝ) :
    ‖Gamma (c + y * I)‖ ≤ Real.Gamma (c + 2) / (min (c ^ 2) 1 * (1 + y ^ 2)) := by
  set s : ℂ := c + y * I with hsdef
  have hsre : s.re = c := by simp [hsdef]
  have hsim : s.im = y := by simp [hsdef]
  have hs0 : s ≠ 0 := by intro h; rw [h] at hsre; simp at hsre; linarith
  have hs1 : s + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [hsre] at this; linarith
  have h2 : Gamma (s + 2) = (s + 1) * s * Gamma s := by
    rw [show s + 2 = (s + 1) + 1 by ring, Complex.Gamma_add_one _ hs1, Complex.Gamma_add_one _ hs0]; ring
  have hb : ‖Gamma (s + 2)‖ ≤ Real.Gamma (c + 2) := by
    have := norm_Gamma_le_Gamma_re' (s := s + 2) (by simp [hsre]; linarith)
    simpa [hsre] using this
  rw [h2, norm_mul, norm_mul] at hb
  have hn1 : ‖s‖ ^ 2 = c ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hsre, hsim]; ring
  have hn2 : ‖s + 1‖ ^ 2 = (c + 1) ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [hsre, hsim]; ring
  have hns : 0 < ‖s‖ := norm_pos_iff.2 hs0
  have hle : ‖s‖ ≤ ‖s + 1‖ := by nlinarith [norm_nonneg (s + 1)]
  have hm : min (c ^ 2) 1 * (1 + y ^ 2) ≤ ‖s + 1‖ * ‖s‖ := by
    have a : min (c ^ 2) 1 * (1 + y ^ 2) ≤ c ^ 2 + y ^ 2 := by
      have := min_le_left (c ^ 2) 1; have := min_le_right (c ^ 2) 1
      nlinarith [sq_nonneg y]
    nlinarith
  have hmpos : 0 < min (c ^ 2) 1 * (1 + y ^ 2) := by
    have : 0 < min (c ^ 2) 1 := lt_min (by positivity) one_pos
    positivity
  rw [le_div_iff₀ hmpos]
  calc ‖Gamma s‖ * (min (c ^ 2) 1 * (1 + y ^ 2)) ≤ ‖Gamma s‖ * (‖s + 1‖ * ‖s‖) :=
        mul_le_mul_of_nonneg_left hm (norm_nonneg _)
    _ = ‖s + 1‖ * ‖s‖ * ‖Gamma s‖ := by ring
    _ ≤ _ := hb

/-- A function dominated by `K ‖Γ(c+iy)‖` on the line, and a.e.-strongly measurable, is integrable. -/
theorem integrable_of_le_Gamma_vert {c : ℝ} (hc : 0 < c) {f : ℝ → ℂ} (hf : AEStronglyMeasurable f)
    {K : ℝ} (hK : ∀ y, ‖f y‖ ≤ K * ‖Gamma (c + y * I)‖) : Integrable f := by
  set C := max K 0 * (Real.Gamma (c + 2) / min (c ^ 2) 1)
  refine (integrable_inv_one_add_sq.const_mul C).mono' hf (Filter.Eventually.of_forall fun y => ?_)
  have hm : 0 < min (c ^ 2) 1 := lt_min (by positivity) one_pos
  have hG := norm_Gamma_vert_le hc y
  have hy : 0 < 1 + y ^ 2 := by positivity
  calc ‖f y‖ ≤ K * ‖Gamma (c + y * I)‖ := hK y
    _ ≤ max K 0 * ‖Gamma (c + y * I)‖ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    _ ≤ max K 0 * (Real.Gamma (c + 2) / (min (c ^ 2) 1 * (1 + y ^ 2))) :=
        mul_le_mul_of_nonneg_left hG (le_max_right _ _)
    _ = C * (1 + y ^ 2)⁻¹ := by simp only [C]; field_simp

end

end HT.R.ZP4

#print axioms HT.R.ZP4.integrable_of_le_Gamma_vert
