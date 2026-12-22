import HTPairX
import Mathlib.RingTheory.LaurentSeries

/-!
# Coefficients in the field `K(x)`

Differential independence of power series, defined by polynomials with coefficients in `K[x]`, is algebraic
independence of all derivatives over the field `K(x)`, inside the field `K((x))`.
-/

namespace HT

open Polynomial LaurentSeries
open scoped RatFunc

noncomputable section

variable {K : Type} [Field K] [CharZero K]

theorem DiffIndep.ratFunc {ι : Type*} {f : ι → PowerSeries K} (h : DiffIndep f) :
    AlgebraicIndependent (RatFunc K) fun p : ι × ℕ => ((HT.dq^[p.2] (f p.1) : PowerSeries K) : K⸨X⸩) := by
  have h1 := (diffIndep_iff f).1 h
  have h2 : AlgebraicIndependent K[X] fun p : ι × ℕ => ((HT.dq^[p.2] (f p.1) : PowerSeries K) : K⸨X⸩) := by
    refine h1.ringHom_of_comp_eq (RingHom.id K[X]) (HahnSeries.ofPowerSeries ℤ K)
      Function.surjective_id HahnSeries.ofPowerSeries_injective ?_
    refine RingHom.ext fun p => ?_
    have e : algebraMap K[X] (PowerSeries K) p = (p : PowerSeries K) := by
      rw [PowerSeries.algebraMap_apply', Algebra.algebraMap_self, PowerSeries.map_id]; rfl
    change algebraMap K[X] K⸨X⸩ p = HahnSeries.ofPowerSeries ℤ K (algebraMap K[X] (PowerSeries K) p)
    rw [e]
    rfl
  have : Algebra.IsAlgebraic K[X] (RatFunc K) := IsLocalization.isAlgebraic _ (nonZeroDivisors K[X])
  exact h2.extendScalars (RatFunc K)

/-- The series `H(x^k)`, `H(-x^k)`, `k` odd and positive, and all their derivatives are algebraically independent
over `K(x)`, inside `K((x))`.  Index: sign, exponent, order of the derivative. -/
def PowIndep (H : PowerSeries K) : Prop :=
  AlgebraicIndependent (RatFunc K) fun p : (Bool × {k : ℕ // Odd k}) × ℕ =>
    (((PowerSeries.derivative K)^[p.2] (PowerSeries.expand p.1.2.1 p.1.2.2.pos.ne'
      (if p.1.1 then PowerSeries.rescale (-1 : K) H else H)) : PowerSeries K) : K⸨X⸩)

lemma PowIndep.of_diffIndep {H : PowerSeries K} (h : DiffIndep fun p : Bool × Od => xpow p.2 (sgn H p.1)) :
    PowIndep H := by
  have h1 := h.ratFunc
  unfold PowIndep
  convert h1 using 2 with p
  obtain ⟨⟨b, k⟩, j⟩ := p
  cases b <;> rfl

/-- **Theorem M2 for `U`**, coefficients in `K(x)`. -/
theorem U_powIndep {U : PowerSeries K} (h : IsClosedU U) : PowIndep U := .of_diffIndep (U_pow_indep h)

/-- **Theorem M2 for `V`**, coefficients in `K(x)`. -/
theorem V_powIndep {V : PowerSeries K} (h : IsClosedV V) : PowIndep V := .of_diffIndep (V_pow_indep h)

end

end HT
#print axioms HT.DiffIndep.ratFunc
#print axioms HT.U_powIndep
#print axioms HT.V_powIndep
