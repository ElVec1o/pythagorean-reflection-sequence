import HTProd
import HTCriterion

/-!
# The product at `a = 0`

`∏_{n≥1}(1 - 0·q^n) = 1`, so the series is algebraic (it is a constant) and in particular satisfies an
algebraic differential equation of order `0`: it is not hypertranscendental.  This is the case `a = 0` of
the statement that `∏(1-aq^n)` is differentially algebraic exactly for `a ∈ {0, 1, -1}`.
-/

open Polynomial

namespace HT

variable {R : Type*} [CommRing R]

/-- `prodS 0 = 1`. -/
theorem prodS_zero : prodS (0 : R) = 1 := by
  ext n
  simp [prodS, PowerSeries.coeff_one]

/-- The constant series `1` satisfies the differential equation `Y₀ - 1 = 0`. -/
theorem one_not_hypertranscendental [Nontrivial R] :
    ¬ Hypertranscendental (1 : PowerSeries R) := by
  intro h
  have hP : (MvPolynomial.X 0 - 1 : MvPolynomial ℕ R[X]) ≠ 0 := by
    intro h0
    have := congrArg (MvPolynomial.eval fun _ => (0 : R[X])) h0
    simp at this
  apply h _ hP
  simp [evalADE]

/-- For `a = 0` the product is not hypertranscendental. -/
theorem prodS_zero_not_hypertranscendental [Nontrivial R] :
    ¬ Hypertranscendental (prodS (0 : R)) := by
  rw [prodS_zero]; exact one_not_hypertranscendental

end HT

#print axioms HT.prodS_zero
#print axioms HT.prodS_zero_not_hypertranscendental
