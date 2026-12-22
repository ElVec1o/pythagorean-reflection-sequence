import HTWM2

/-! HTWM2c: the minimum is attained in the case k = 0, d = -1 (L13, part 2) -/
namespace M3

set_option maxHeartbeats 8000000 in
theorem zero_mem_m_p (R Lf : Int) (wr wl : Nat) (hR : R % 2 = 0) (hL : Lf % 2 = 0)
    (hr : (R ≠ 0 ∧ wr = R.natAbs) ∨ (R = 0 ∧ (wr = 0 ∨ wr = 2)))
    (hl : (Lf ≠ 0 ∧ wl = Lf.natAbs) ∨ (Lf = 0 ∧ (wl = 0 ∨ wl = 2)))
    (hne : ¬ (wr = 0 ∧ wl = 0)) :
    kZero (-1) (1) R wr Lf wl ∈ cost0 (-1) (1) R Lf wr wl := by
  rcases Nat.lt_trichotomy (wr / 2) (wl / 2) with c1 | c1 | c1
  · rcases (show R < 0 ∨ R = 0 ∨ 0 < R by omega) with c2 | c2 | c2 <;>
    rcases (show Lf < 0 ∨ Lf = 0 ∨ 0 < Lf by omega) with c3 | c3 | c3 <;>
    first
    | (refine ⟨-1, 1, 1, 1, ?_⟩; unfold kZero tt Ps Pe InkOK pm isNeg sgEq; arith2)
    | (refine ⟨-1, 1, 1, -1, ?_⟩; unfold kZero tt Ps Pe InkOK pm isNeg sgEq; arith2)
    | (refine ⟨-1, 1, -1, 1, ?_⟩; unfold kZero tt Ps Pe InkOK pm isNeg sgEq; arith2)
    | (refine ⟨-1, 1, -1, -1, ?_⟩; unfold kZero tt Ps Pe InkOK pm isNeg sgEq; arith2)
  · rcases (show R < 0 ∨ R = 0 ∨ 0 < R by omega) with c2 | c2 | c2 <;>
    rcases (show Lf < 0 ∨ Lf = 0 ∨ 0 < Lf by omega) with c3 | c3 | c3 <;>
    first
    | (refine ⟨-1, -1, 1, 1, ?_⟩; unfold kZero tt Ps Pe InkOK pm isNeg sgEq; arith2)
    | (refine ⟨-1, -1, 1, -1, ?_⟩; unfold kZero tt Ps Pe InkOK pm isNeg sgEq; arith2)
    | (refine ⟨-1, -1, -1, 1, ?_⟩; unfold kZero tt Ps Pe InkOK pm isNeg sgEq; arith2)
    | (refine ⟨-1, -1, -1, -1, ?_⟩; unfold kZero tt Ps Pe InkOK pm isNeg sgEq; arith2)
    | (refine ⟨1, 1, 1, 1, ?_⟩; unfold kZero tt Ps Pe InkOK pm isNeg sgEq; arith2)
    | (refine ⟨1, 1, 1, -1, ?_⟩; unfold kZero tt Ps Pe InkOK pm isNeg sgEq; arith2)
    | (refine ⟨1, 1, -1, 1, ?_⟩; unfold kZero tt Ps Pe InkOK pm isNeg sgEq; arith2)
    | (refine ⟨1, 1, -1, -1, ?_⟩; unfold kZero tt Ps Pe InkOK pm isNeg sgEq; arith2)
  · rcases (show R < 0 ∨ R = 0 ∨ 0 < R by omega) with c2 | c2 | c2 <;>
    rcases (show Lf < 0 ∨ Lf = 0 ∨ 0 < Lf by omega) with c3 | c3 | c3 <;>
    first
    | (refine ⟨1, -1, 1, 1, ?_⟩; unfold kZero tt Ps Pe InkOK pm isNeg sgEq; arith2)
    | (refine ⟨1, -1, 1, -1, ?_⟩; unfold kZero tt Ps Pe InkOK pm isNeg sgEq; arith2)
    | (refine ⟨1, -1, -1, 1, ?_⟩; unfold kZero tt Ps Pe InkOK pm isNeg sgEq; arith2)
    | (refine ⟨1, -1, -1, -1, ?_⟩; unfold kZero tt Ps Pe InkOK pm isNeg sgEq; arith2)

set_option maxHeartbeats 8000000 in
theorem zero_mem_m_m (R Lf : Int) (wr wl : Nat) (hR : R % 2 = 0) (hL : Lf % 2 = 0)
    (hr : (R ≠ 0 ∧ wr = R.natAbs) ∨ (R = 0 ∧ (wr = 0 ∨ wr = 2)))
    (hl : (Lf ≠ 0 ∧ wl = Lf.natAbs) ∨ (Lf = 0 ∧ (wl = 0 ∨ wl = 2)))
    (hne : ¬ (wr = 0 ∧ wl = 0)) :
    kZero (-1) (-1) R wr Lf wl ∈ cost0 (-1) (-1) R Lf wr wl := by
  rcases Nat.lt_trichotomy (wr / 2) (wl / 2) with c1 | c1 | c1
  · rcases (show R < 0 ∨ R = 0 ∨ 0 < R by omega) with c2 | c2 | c2 <;>
    rcases (show Lf < 0 ∨ Lf = 0 ∨ 0 < Lf by omega) with c3 | c3 | c3 <;>
    first
    | (refine ⟨-1, 1, 1, 1, ?_⟩; unfold kZero tt Ps Pe InkOK pm isNeg sgEq; arith2)
    | (refine ⟨-1, 1, 1, -1, ?_⟩; unfold kZero tt Ps Pe InkOK pm isNeg sgEq; arith2)
    | (refine ⟨-1, 1, -1, 1, ?_⟩; unfold kZero tt Ps Pe InkOK pm isNeg sgEq; arith2)
    | (refine ⟨-1, 1, -1, -1, ?_⟩; unfold kZero tt Ps Pe InkOK pm isNeg sgEq; arith2)
  · rcases (show R < 0 ∨ R = 0 ∨ 0 < R by omega) with c2 | c2 | c2 <;>
    rcases (show Lf < 0 ∨ Lf = 0 ∨ 0 < Lf by omega) with c3 | c3 | c3 <;>
    first
    | (refine ⟨-1, -1, 1, 1, ?_⟩; unfold kZero tt Ps Pe InkOK pm isNeg sgEq; arith2)
    | (refine ⟨-1, -1, 1, -1, ?_⟩; unfold kZero tt Ps Pe InkOK pm isNeg sgEq; arith2)
    | (refine ⟨-1, -1, -1, 1, ?_⟩; unfold kZero tt Ps Pe InkOK pm isNeg sgEq; arith2)
    | (refine ⟨-1, -1, -1, -1, ?_⟩; unfold kZero tt Ps Pe InkOK pm isNeg sgEq; arith2)
    | (refine ⟨1, 1, 1, 1, ?_⟩; unfold kZero tt Ps Pe InkOK pm isNeg sgEq; arith2)
    | (refine ⟨1, 1, 1, -1, ?_⟩; unfold kZero tt Ps Pe InkOK pm isNeg sgEq; arith2)
    | (refine ⟨1, 1, -1, 1, ?_⟩; unfold kZero tt Ps Pe InkOK pm isNeg sgEq; arith2)
    | (refine ⟨1, 1, -1, -1, ?_⟩; unfold kZero tt Ps Pe InkOK pm isNeg sgEq; arith2)
  · rcases (show R < 0 ∨ R = 0 ∨ 0 < R by omega) with c2 | c2 | c2 <;>
    rcases (show Lf < 0 ∨ Lf = 0 ∨ 0 < Lf by omega) with c3 | c3 | c3 <;>
    first
    | (refine ⟨1, -1, 1, 1, ?_⟩; unfold kZero tt Ps Pe InkOK pm isNeg sgEq; arith2)
    | (refine ⟨1, -1, 1, -1, ?_⟩; unfold kZero tt Ps Pe InkOK pm isNeg sgEq; arith2)
    | (refine ⟨1, -1, -1, 1, ?_⟩; unfold kZero tt Ps Pe InkOK pm isNeg sgEq; arith2)
    | (refine ⟨1, -1, -1, -1, ?_⟩; unfold kZero tt Ps Pe InkOK pm isNeg sgEq; arith2)

end M3
