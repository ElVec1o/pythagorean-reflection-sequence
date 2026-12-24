import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# ZP4a: `∑ d(n) n^{-s} = ζ(s)²` for `Re s > 1`

`d = 1 ⍟ 1` (Dirichlet convolution, via `σ 0 = ζ * pow 0 = ζ * ζ`), then `LSeries_convolution'`.
-/

namespace HT.R.ZP4

open Complex LSeries ArithmeticFunction
open scoped LSeries.notation ArithmeticFunction.zeta ArithmeticFunction.sigma

noncomputable section

/-- The divisor-count sequence `d(n)` (with `d(0) = 0`). -/
def dseq : ℕ → ℂ := fun n => ((n.divisors.card : ℕ) : ℂ)

theorem dseq_eq_convolution : dseq = ((1 : ℕ → ℂ) ⍟ (1 : ℕ → ℂ)) := by
  have h1 : toArithmeticFunction (1 : ℕ → ℂ) = ((ζ : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) := by
    ext n
    simp only [toArithmeticFunction, natCoe_apply, zeta_apply]
    split_ifs <;> simp_all
  funext n
  rw [LSeries.convolution, h1, ← natCoe_mul]
  have h2 : (ζ * ζ : ArithmeticFunction ℕ) = σ 0 := by
    rw [← zeta_mul_pow_eq_sigma, pow_zero_eq_zeta]
  rw [h2, natCoe_apply, sigma_zero_apply, dseq]

theorem LSeriesSummable_dseq {s : ℂ} (hs : 1 < s.re) : LSeriesSummable dseq s := by
  rw [dseq_eq_convolution]
  exact (LSeriesSummable_one_iff.2 hs).convolution (LSeriesSummable_one_iff.2 hs)

/-- **`∑ d(n) n^{-s} = ζ(s)²`.** -/
theorem LSeries_dseq {s : ℂ} (hs : 1 < s.re) : LSeries dseq s = riemannZeta s ^ 2 := by
  rw [dseq_eq_convolution, LSeries_convolution' (LSeriesSummable_one_iff.2 hs)
    (LSeriesSummable_one_iff.2 hs), LSeries_one_eq_riemannZeta hs, sq]

end

end HT.R.ZP4

#print axioms HT.R.ZP4.LSeries_dseq
