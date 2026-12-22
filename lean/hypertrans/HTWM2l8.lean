import HTWM2

/-! HTWM2l8: lower bounds for k = 0 (L13), lemmas zero_lb_mmmp, zero_lb_mmmm -/
namespace M3

set_option maxHeartbeats 8000000 in
theorem zero_lb_mmmp (R Lf : Int) (wr wl : Nat) (hR : R % 2 = 0) (hL : Lf % 2 = 0)
    (hr : (R ≠ 0 ∧ wr = R.natAbs) ∨ (R = 0 ∧ (wr = 0 ∨ wr = 2)))
    (hl : (Lf ≠ 0 ∧ wl = Lf.natAbs) ∨ (Lf = 0 ∧ (wl = 0 ∨ wl = 2)))
    (hne : ¬ (wr = 0 ∧ wl = 0)) (i1 im : Int) (p1 : i1 = 1 ∨ i1 = -1) (p2 : im = 1 ∨ im = -1)
    (h3 : 0 < (if (-1 : Int) = 1 then wr else wl)) (h4 : 0 < (if (1 : Int) = -1 then wr else wl))
    (h5 : ¬ ((-1 : Int) = -(1) ∧ (if (-1 : Int) = 1 then wr else wl) = 2 ∧ 0 < (if (-1 : Int) = 1 then wl else wr)))
    (h6 : InkOK (if (-1 : Int) = 1 then R else Lf) i1) (h7 : InkOK (if (1 : Int) = -1 then R else Lf) im)
    (h8 : (-1 : Int) = -(1) → (if (-1 : Int) = 1 then R else Lf) = 0 → im = -i1) :
    kZero (-1) (-1) R wr Lf wl ≤ tt wr wl (-(-1) + (1)) + Ps (-1) i1 + Pe (-1) (-1) (1) im := by
  unfold InkOK pm at h6 h7
  unfold kZero tt Ps Pe isNeg sgEq
  rcases p1 with rfl | rfl <;> rcases p2 with rfl | rfl <;> arith3

set_option maxHeartbeats 8000000 in
theorem zero_lb_mmmm (R Lf : Int) (wr wl : Nat) (hR : R % 2 = 0) (hL : Lf % 2 = 0)
    (hr : (R ≠ 0 ∧ wr = R.natAbs) ∨ (R = 0 ∧ (wr = 0 ∨ wr = 2)))
    (hl : (Lf ≠ 0 ∧ wl = Lf.natAbs) ∨ (Lf = 0 ∧ (wl = 0 ∨ wl = 2)))
    (hne : ¬ (wr = 0 ∧ wl = 0)) (i1 im : Int) (p1 : i1 = 1 ∨ i1 = -1) (p2 : im = 1 ∨ im = -1)
    (h3 : 0 < (if (-1 : Int) = 1 then wr else wl)) (h4 : 0 < (if (-1 : Int) = -1 then wr else wl))
    (h5 : ¬ ((-1 : Int) = -(-1) ∧ (if (-1 : Int) = 1 then wr else wl) = 2 ∧ 0 < (if (-1 : Int) = 1 then wl else wr)))
    (h6 : InkOK (if (-1 : Int) = 1 then R else Lf) i1) (h7 : InkOK (if (-1 : Int) = -1 then R else Lf) im)
    (h8 : (-1 : Int) = -(-1) → (if (-1 : Int) = 1 then R else Lf) = 0 → im = -i1) :
    kZero (-1) (-1) R wr Lf wl ≤ tt wr wl (-(-1) + (-1)) + Ps (-1) i1 + Pe (-1) (-1) (-1) im := by
  unfold InkOK pm at h6 h7
  unfold kZero tt Ps Pe isNeg sgEq
  rcases p1 with rfl | rfl <;> rcases p2 with rfl | rfl <;> arith3

end M3
