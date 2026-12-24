import ZP7a_Beta

/-! # ZP7b: the Mellin pair of `1/(1+t²)`

`∫₀^∞ t^{1-w}/(1+t²) dt = π / (2 sin(π w / 2))` for `0 < Re w < 2`, by `u = t²` and ZP7a. -/

namespace HT.R.ZP7

open Complex Real MeasureTheory Set

noncomputable section

theorem ofReal_sq_cpow {t : ℝ} (ht : 0 < t) (z : ℂ) :
    (((t ^ (2 : ℝ) : ℝ)) : ℂ) ^ z = (t : ℂ) ^ (2 * z) := by
  have h2 : (0 : ℝ) < t ^ (2 : ℝ) := Real.rpow_pos_of_pos ht _
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr h2.ne'),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr ht.ne'), ← ofReal_log h2.le,
    Real.log_rpow ht, ← ofReal_log ht.le]
  push_cast; ring_nf

/-- **ZP7 kernel.** -/
theorem integral_cpow_div_one_add_sq {w : ℂ} (h0 : 0 < w.re) (h2 : w.re < 2) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (1 - w) / (1 + (t : ℂ) ^ 2) =
      π / (2 * Complex.sin (π * w / 2)) := by
  set a : ℂ := 1 - w / 2 with ha
  have ha0 : 0 < a.re := by simp [ha]; linarith
  have ha1 : a.re < 1 := by simp [ha]; linarith
  have hB := integral_cpow_div_one_add_eq_pi ha0 ha1
  have hsub := integral_comp_rpow_Ioi_of_pos (p := 2) (by norm_num)
    (g := fun u : ℝ => (1 / 2 : ℂ) * ((u : ℂ) ^ (a - 1) / (1 + u)))
  rw [MeasureTheory.integral_const_mul, hB] at hsub
  have hsin : Complex.sin (π * a) = Complex.sin (π * w / 2) := by
    rw [ha, show (π : ℂ) * (1 - w / 2) = π - π * w / 2 by ring, Complex.sin_pi_sub]
  rw [hsin] at hsub
  rw [show (π : ℂ) / (2 * Complex.sin (π * w / 2)) = 1 / 2 * (π / Complex.sin (π * w / 2)) by
    ring, ← hsub]
  refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  have ht : (0 : ℝ) < t := ht
  simp only [real_smul]
  rw [ofReal_sq_cpow ht, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
    show 2 * (a - 1) = -w by rw [ha]; ring]
  have hsq : ((t ^ (2 : ℝ) : ℝ) : ℂ) = (t : ℂ) ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; push_cast; ring
  rw [hsq]
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have e : (t : ℂ) ^ (1 - w) = (t : ℂ) * (t : ℂ) ^ (-w) := by
    rw [sub_eq_add_neg, cpow_add _ _ ht0, cpow_one]
  rw [e]; push_cast; ring

end

end HT.R.ZP7

#print axioms HT.R.ZP7.integral_cpow_div_one_add_sq
