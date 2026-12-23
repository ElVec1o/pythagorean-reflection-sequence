import HTQuasimod
import HTQuasimodField

/-!
# HTQuasimodQ: the field `𝔔 ⊂ K((x))` of Theorem `thm:quasimod`

`fieldQ K` is the subfield of `K((x))` generated over `K(x)` by `E2(x^m)`, `E4(x^m)`, `E6(x^m)`, `m ≥ 1`.
Claim 2: a power series algebraic over `fieldQ K` is differentially algebraic over `K[x]` (`DA_of_isAlgebraic_fieldQ`);
for a Laurent series `z` algebraic over `fieldQ K`, some `x^n z` is such a power series
(`DA_of_isAlgebraic_fieldQ_laurent`).  Claim 3 in general form: a hypertranscendental series is not algebraic over
`fieldQ K` (`not_isAlgebraic_fieldQ`).
-/

namespace HT.UN

open PowerSeries
open scoped RatFunc

noncomputable section

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [CharZero K]

variable (K) in
/-- **The field `𝔔`**: generated over `K(x)`, inside `K((x))`, by `E2(x^m)`, `E4(x^m)`, `E6(x^m)`, `m ≥ 1`. -/
def fieldQ : IntermediateField (RatFunc K) (LaurentSeries K) := genField (SQ K)

theorem E2m_mem_fieldQ (m : ℕ) (hm : m ≠ 0) :
    ((PowerSeries.expand m hm (E2 K) : PowerSeries K) : LaurentSeries K) ∈ fieldQ K :=
  mem_genField_of_mem (E2m_mem m hm)

theorem E4m_mem_fieldQ (m : ℕ) (hm : m ≠ 0) :
    ((PowerSeries.expand m hm (E4 K) : PowerSeries K) : LaurentSeries K) ∈ fieldQ K :=
  mem_genField_of_mem (E4m_mem m hm)

theorem E6m_mem_fieldQ (m : ℕ) (hm : m ≠ 0) :
    ((PowerSeries.expand m hm (E6 K) : PowerSeries K) : LaurentSeries K) ∈ fieldQ K :=
  mem_genField_of_mem (E6m_mem m hm)

/-- algebraic over the field `𝔔` = algebraic over the ring `K[x][E_i(x^m)]` -/
theorem isAlgebraic_fieldQ_iff (y : PowerSeries K) :
    IsAlgebraic (fieldQ K) (y : LaurentSeries K) ↔ HT.Cl (SQ K) y :=
  isAlgebraic_genField_iff (SQ K) y

/-- **Claim 2 of `thm:quasimod`.**  A power series that is algebraic over `𝔔` is differentially algebraic. -/
theorem DA_of_isAlgebraic_fieldQ {y : PowerSeries K} (h : IsAlgebraic (fieldQ K) (y : LaurentSeries K)) :
    DA y :=
  DA_of_cl_SQ ((isAlgebraic_fieldQ_iff y).1 h)

/-- **Claim 2 for Laurent series.**  If `z ∈ K((x))` is algebraic over `𝔔`, then `x^n z` is a differentially algebraic
power series for some `n`. -/
theorem DA_of_isAlgebraic_fieldQ_laurent {z : LaurentSeries K} (h : IsAlgebraic (fieldQ K) z) :
    ∃ (n : ℕ) (y : PowerSeries K),
      (y : LaurentSeries K) = (algebraMap (RatFunc K) (LaurentSeries K) RatFunc.X) ^ n * z ∧ DA y := by
  obtain ⟨n, y, hy, hc⟩ := exists_powerSeries_of_isAlgebraic_genField h
  exact ⟨n, y, hy, DA_of_cl_SQ hc⟩

/-- **Claim 3 of `thm:quasimod`, general form.**  A hypertranscendental power series is not algebraic over `𝔔`. -/
theorem not_isAlgebraic_fieldQ {U : PowerSeries K} (hU : HT.Hypertranscendental U) :
    ¬ IsAlgebraic (fieldQ K) (U : LaurentSeries K) :=
  fun h => DA_of_isAlgebraic_fieldQ h hU

/-- **General form.**  For ANY set `S` of differentially algebraic power series, a hypertranscendental power series is not
algebraic over the subfield of `K((x))` generated over `K(x)` by `S`. -/
theorem not_isAlgebraic_genField_of_DA {S : Set (PowerSeries K)} (hS : ∀ f ∈ S, DA f) {U : PowerSeries K}
    (hU : HT.Hypertranscendental U) : ¬ IsAlgebraic (genField S) (U : LaurentSeries K) :=
  fun h => DA.of_cl hS (isAlgebraic_adjoin_of_genField h) hU

end

end HT.UN
#print axioms HT.UN.isAlgebraic_fieldQ_iff
#print axioms HT.UN.DA_of_isAlgebraic_fieldQ
#print axioms HT.UN.DA_of_isAlgebraic_fieldQ_laurent
#print axioms HT.UN.not_isAlgebraic_fieldQ
#print axioms HT.UN.not_isAlgebraic_genField_of_DA
