import SF10
import HTRatFunc

/-!
# SF12a: Theorem M2 for the series `W(x, x²)` and `W(x, 1)` of M3's array
-/

namespace HT

theorem U_arr_powIndep (L : Type) [Field L] [CharZero L] : PowIndep (diagφ L Warr) :=
  U_powIndep (isClosedU_arr L)

theorem V_arr_powIndep (L : Type) [Field L] [CharZero L]
    (hW : ∀ n m, n + 2 ≤ m → Warr n m = 0) : PowIndep (Vser L) :=
  V_powIndep (closedV_arr L hW)

end HT
#print axioms HT.U_arr_powIndep
#print axioms HT.V_arr_powIndep
