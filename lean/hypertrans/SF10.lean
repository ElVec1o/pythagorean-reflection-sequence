import SF9
import HTUV

/-!
# SF10: the series `W(x, x²)` and `W(x, 1)` of M3's array satisfy no algebraic differential equation
-/

namespace HT

theorem isClosedU_arr (L : Type) [Field L] [CharZero L] : IsClosedU (diagφ L Warr) := closedU_arr L

theorem U_arr_hypertranscendental (L : Type) [Field L] [CharZero L] :
    Hypertranscendental (diagφ L Warr) := U_hypertranscendental (isClosedU_arr L)

theorem V_arr_hypertranscendental (L : Type) [Field L] [CharZero L]
    (hW : ∀ n m, n + 2 ≤ m → Warr n m = 0) : Hypertranscendental (Vser L) :=
  V_hypertranscendental (closedV_arr L hW)

end HT
#print axioms HT.U_arr_hypertranscendental
#print axioms HT.V_arr_hypertranscendental
