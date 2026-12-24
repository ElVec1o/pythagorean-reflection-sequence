import ZP6d_Fubini
import ZP8f
import ZP0_Link

/-!
# ZP6e: the period relation on the positive imaginary axis

For `y > 0`, `τ = iy`:  `g(τ) = Nexp(τ) + τ⁻¹ g(-1/τ)`, where `g(τ) = ev (eT τ) divSeries`.
Assembly of ZP0 (`g(τ) = G(-iτ)`), ZP6a (`G_split`), ZP6d (`Rterm_eq`) and the definition of `Nexp` (ZP8f),
using `Log(iy) = log y + iπ/2`.  The extension to all of `H` (identity theorem) is ZP9.
-/

namespace HT.R.ZP6

open Complex Real HT.W HT.R

noncomputable section

/-- **ZP6 (period relation on the imaginary axis)**. -/
theorem period_imag {y : ℝ} (hy : 0 < y) :
    ev (eT ((y : ℂ) * I)) divSeries =
      HT.R.ZP8.Nexp ((y : ℂ) * I) + ((y : ℂ) * I)⁻¹ * ev (eT (-1 / ((y : ℂ) * I))) divSeries := by
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  have e1 : -I * ((y : ℂ) * I) = ((y : ℝ) : ℂ) := by ring_nf; rw [I_sq]; ring
  have e2 : -I * (-1 / ((y : ℂ) * I)) = ((1 / y : ℝ) : ℂ) := by
    push_cast; field_simp
  rw [HT.R.ZP0.ev_eT_divSeries_eq_Gfun, HT.R.ZP0.ev_eT_divSeries_eq_Gfun, e1, e2, G_split hy,
    Rterm_eq hy, HT.R.ZP8.Nexp_eq]
  simp only [HT.R.ZP8.Lnum]
  rw [log_z hy, Real.log_mul (by positivity) hy.ne']
  push_cast
  have h3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  field_simp
  ring_nf
  simp only [I_sq, h3]
  ring

end

end HT.R.ZP6

#print axioms HT.R.ZP6.period_imag
