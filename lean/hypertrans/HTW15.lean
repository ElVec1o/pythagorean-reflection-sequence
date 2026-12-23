import HTCriterion
import HTW1

/-!
# HTW15: `HT.W.HyperT` is `HT.Hypertranscendental`

The files `HTW1`–`HTW14` do not import `HTCriterion`: together with the analysis part of Mathlib the import alone
exceeds the 3000 MB memory cap of this project (measured: 3009 MB).  They use the copies `HT.W.evalD`, `HT.W.HyperT`
of `HT.evalADE`, `HT.Hypertranscendental`.  This file checks that the copies are the same definitions (`Iff.rfl`),
so `HT.W.theoremW` (file `HTW14`) says `HT.Hypertranscendental (serW κ a)`.  The combined statement is not built
as one Lean theorem, for the memory reason above.
-/

namespace HT.W

theorem evalD_eq {R : Type*} [CommRing R] (f : PowerSeries R) (P : MvPolynomial ℕ (Polynomial R)) :
    evalD f P = HT.evalADE f P := rfl

theorem hyperT_iff {R : Type*} [CommRing R] (f : PowerSeries R) :
    HyperT f ↔ HT.Hypertranscendental f := Iff.rfl

end HT.W

#print axioms HT.W.hyperT_iff
#print axioms HT.W.evalD_eq
