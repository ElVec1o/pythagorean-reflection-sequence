import SF10
import HTRecField

/-!
# SF13a: Theorem R′ for the series `W(x, x²)` and `W(x, 1)` of M3's array
-/

namespace HT

/-- Integer coefficients, written as integers. -/
lemma noRec_intCast {K : Type} [Field K] {f : PowerSeries ℤ}
    (h : NoRec fun n => PowerSeries.coeff n (PowerSeries.map (Int.castRingHom K) f)) :
    NoRec fun n => ((PowerSeries.coeff n f : ℤ) : K) := by
  simpa only [PowerSeries.coeff_map, eq_intCast] using h

theorem U_arr_noRec (L : Type) [Field L] [CharZero L] : NoRec fun n => PowerSeries.coeff n (diagφ L Warr) :=
  U_noRec (isClosedU_arr L)

theorem V_arr_noRec (L : Type) [Field L] [CharZero L] (hW : ∀ n m, n + 2 ≤ m → Warr n m = 0) :
    NoRec fun n => PowerSeries.coeff n (Vser L) := V_noRec (closedV_arr L hW)

end HT
#print axioms HT.U_arr_noRec
#print axioms HT.V_arr_noRec
