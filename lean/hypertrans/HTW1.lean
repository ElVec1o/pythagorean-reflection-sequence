import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Analysis.Complex.Basic

/-!
# HTW1: Theorem W, definitions and statement

For a complex number `a` and `κ : ℕ` (`D = κ + 1` in the unpublished hand write-up) the series

  `serW κ a = ∑_{k ≥ 1} a^k q^k / (1 - q^k)^(κ+1) = ∑_{n ≥ 1} (∑_{d ∣ n} C(n/d - 1 + κ, κ) a^d) q^n`.

`κ = 0` is the Lambert series `∑ a^k q^k/(1-q^k)` (coefficients `∑_{d ∣ n} a^d`, the series `HT.lambert a`),
`κ = 1` is `∑ a^k q^k/(1-q^k)^2` (coefficients `∑_{d ∣ n} (n/d) a^d`).

**Theorem W** (`StatementW κ`): for `0 < ‖a‖ < 1` the series `serW κ a` satisfies no algebraic differential
equation: no nonzero polynomial in `f, f', f'', …` with coefficients in `ℂ[q]` vanishes (`HyperT`).

Vocabulary.  `evalD` and `HyperT` are word-for-word copies of the project's `HT.evalADE` (`HTCore.lean`) and
`HT.Hypertranscendental` (`HTCriterion.lean`).  They are restated here because a Lean process that imports both
`HTCore` and the Mathlib analysis files needed for the proof exceeds the 3000 MB cap of `build_par.sh` at import
time (measured: 3024 MB).  `HyperT f ↔ HT.Hypertranscendental f` is `Iff.rfl`.

This file only states the theorem (as a `Prop`).
-/

namespace HT.W

open Polynomial

noncomputable section

/-- `P(f, f', f'', …)` for a differential polynomial with coefficients in `R[q]`.  Same body as `HT.evalADE`. -/
def evalD {R : Type*} [CommRing R] (f : PowerSeries R) (P : MvPolynomial ℕ R[X]) : PowerSeries R :=
  MvPolynomial.eval₂ (Polynomial.coeToPowerSeries.ringHom) (fun j => (PowerSeries.derivative R)^[j] f) P

/-- `f` satisfies no algebraic differential equation.  Same body as `HT.Hypertranscendental`. -/
def HyperT {R : Type*} [CommRing R] (f : PowerSeries R) : Prop :=
  ∀ P : MvPolynomial ℕ R[X], P ≠ 0 → evalD f P ≠ 0

/-- The coefficient of `q^n` in `∑_{k≥1} a^k q^k/(1-q^k)^(κ+1)`. -/
def coefW (κ : ℕ) (a : ℂ) (n : ℕ) : ℂ :=
  ∑ d ∈ n.divisors, (((n / d - 1 + κ).choose κ : ℕ) : ℂ) * a ^ d

/-- `∑_{k≥1} a^k q^k/(1-q^k)^(κ+1)` as a formal power series. -/
def serW (κ : ℕ) (a : ℂ) : PowerSeries ℂ := PowerSeries.mk (coefW κ a)

/-- The statement of Theorem W for the exponent `D = κ + 1`. -/
def StatementW (κ : ℕ) : Prop :=
  ∀ a : ℂ, a ≠ 0 → ‖a‖ < 1 → HyperT (serW κ a)

/-- `D = 1`: the coefficients are `∑_{d ∣ n} a^d`. -/
theorem coefW_zero (a : ℂ) (n : ℕ) : coefW 0 a n = ∑ d ∈ n.divisors, a ^ d := by
  simp [coefW]

/-- `D = 2`: the coefficients are `∑_{d ∣ n} (n/d) a^d`. -/
theorem coefW_one (a : ℂ) (n : ℕ) :
    coefW 1 a n = ∑ d ∈ n.divisors, ((n / d : ℕ) : ℂ) * a ^ d := by
  unfold coefW
  refine Finset.sum_congr rfl fun d hd => ?_
  have h1 : 1 ≤ n / d := by
    obtain ⟨hdn, hn⟩ := Nat.mem_divisors.1 hd
    exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdn)
      (Nat.pos_of_dvd_of_pos hdn (Nat.pos_of_ne_zero hn))
  rw [Nat.choose_one_right, Nat.sub_add_cancel h1]

end

end HT.W

#print axioms HT.W.coefW_one
