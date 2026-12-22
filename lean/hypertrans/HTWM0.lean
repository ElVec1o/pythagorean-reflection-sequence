import M3Defs

/-!
# HTWM0: the table kappa and the local arithmetic lemmas L5-L9 of the blueprint
Core Lean only.
-/
namespace M3

macro "arith" : tactic => `(tactic| ((repeat' split) <;> omega))

def half (a b : Nat) : Nat := (a - b) / 2
def sgEq (a e : Int) : Nat := if (0 < a ∧ e = 1) ∨ (a < 0 ∧ e = -1) then 1 else 0
def isNeg (a : Int) : Nat := if a < 0 then 1 else 0
/-- `w` is the hull weight of an edge with integer `y` -/
def Wt (y : Int) (w : Nat) : Prop := (y ≠ 0 ∧ w = y.natAbs) ∨ (y = 0 ∧ (w = 0 ∨ w = 2))

def ksPos (R : Int) (wl : Nat) : Nat :=
  ((R.natAbs - 1)/2 - wl/2) + (if R < 0 ∧ wl/2 ≤ (R.natAbs - 1)/2 then 1 else 0)
def kePos (d e R : Int) (wr : Nat) (Lf : Int) : Nat :=
  if d = 1 then (if wr/2 ≤ (Lf.natAbs-1)/2 then 0 else wr/2 - (Lf.natAbs-1)/2 - 1 + sgEq R e)
  else (if wr/2 ≤ (Lf.natAbs-1)/2 then sgEq Lf e else wr/2 - (Lf.natAbs-1)/2)
def ksNeg (R : Int) (wr : Nat) (Lf : Int) : Nat :=
  if wr/2 ≤ (Lf.natAbs-1)/2 then 0 else wr/2 - (Lf.natAbs-1)/2 - 1 + isNeg R
def keNeg (d e R Lf : Int) (wl : Nat) : Nat :=
  if d = 1 then ((R.natAbs-1)/2 - wl/2) + (if wl/2 ≤ (R.natAbs-1)/2 then sgEq R e else 0)
  else (if wl/2 ≤ (R.natAbs-1)/2 then (R.natAbs-1)/2 - wl/2 + 1 else sgEq Lf e)
def kZero (d e R : Int) (wr : Nat) (Lf : Int) (wl : Nat) : Nat :=
  if d = 1 then
    if wr/2 < wl/2 then 0
    else if wr/2 = wl/2 then (if R < 0 ∧ e = -1 then 1 else 0)
    else if R ≠ 0 then wr/2 - wl/2 - 1 + isNeg R + sgEq R e
    else (if e = -1 then 1 else 0)
  else
    if wr/2 < wl/2 then sgEq Lf e
    else if wr/2 = wl/2 then min 1 (isNeg R + sgEq Lf e)
    else wr/2 - wl/2 + isNeg R

theorem loc_s_pos (R Lf : Int) (wl : Nat) (hR : R % 2 = 1) (hL : Lf % 2 = 0) (hl : Wt Lf wl) :
    max (R-1).natAbs Lf.natAbs + 2 * (if R = 1 ∧ Lf = 0 ∧ wl = 2 then 1 else 0)
      = wl + 2 * ksPos R wl := by
  unfold ksPos Wt at *
  rcases hl with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩ <;> subst h2 <;> arith

theorem loc_e_pos (R Lf d e : Int) (wr : Nat) (hR : R % 2 = 0) (hL : Lf % 2 = 1) (hr : Wt R wr)
    (hd : d = 1 ∨ d = -1) (he : e = 1 ∨ e = -1) :
    max (R + if d = 1 then e else 0).natAbs (Lf + if d = 1 then 0 else e).natAbs
      + 2 * (if d = -1 ∧ R = 0 ∧ Lf + e = 0 ∧ wr = 2 then 1 else 0) + (if d = -1 then 1 else 0)
    = Lf.natAbs + 2 * kePos d e R wr Lf := by
  unfold kePos sgEq Wt at *
  rcases hr with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩ <;> subst h2 <;> rcases hd with hd | hd <;>
    rcases he with he | he <;> subst hd <;> subst he <;> arith

theorem loc_s_neg (R Lf : Int) (wr : Nat) (hR : R % 2 = 0) (hL : Lf % 2 = 1) (hr : Wt R wr) :
    max (R-1).natAbs Lf.natAbs = Lf.natAbs + 2 * ksNeg R wr Lf := by
  unfold ksNeg isNeg Wt at *
  rcases hr with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩ <;> subst h2 <;> arith

theorem loc_e_neg (R Lf d e : Int) (wl : Nat) (hR : R % 2 = 1) (hL : Lf % 2 = 0) (hl : Wt Lf wl)
    (hd : d = 1 ∨ d = -1) (he : e = 1 ∨ e = -1) :
    max (R + if d = 1 then e else 0).natAbs (Lf + if d = 1 then 0 else e).natAbs
      + 2 * (if d = 1 ∧ R + e = 0 ∧ Lf = 0 ∧ wl = 2 then 1 else 0) + (if d = -1 then 1 else 0)
    = wl + 2 * keNeg d e R Lf wl := by
  unfold keNeg sgEq Wt at *
  rcases hl with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩ <;> subst h2 <;> rcases hd with hd | hd <;>
    rcases he with he | he <;> subst hd <;> subst he <;> arith

set_option maxHeartbeats 1600000 in
theorem loc_zero (R Lf d e : Int) (wr wl : Nat) (hR : R % 2 = 0) (hL : Lf % 2 = 0)
    (hr : Wt R wr) (hl : Wt Lf wl) (hd : d = 1 ∨ d = -1) (he : e = 1 ∨ e = -1)
    (hne : ¬ (wr = 0 ∧ wl = 0)) :
    max (R - 1 + if d = 1 then e else 0).natAbs (Lf + if d = 1 then 0 else e).natAbs
      + 2 * (if d = 1 ∧ R - 1 + e = 0 ∧ Lf = 0 ∧ wl = 2 then 1 else 0) + (if d = -1 then 1 else 0)
    = wl + 2 * kZero d e R wr Lf wl := by
  unfold kZero sgEq isNeg Wt at *
  rcases hr with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩ <;> rcases hl with ⟨h3, h4⟩ | ⟨h3, h4 | h4⟩ <;>
    subst h2 <;> subst h4 <;> (try subst h1) <;> (try subst h3) <;> rcases hd with hd | hd <;>
    rcases he with he | he <;> subst hd <;> subst he <;> simp only [Int.reduceEq, Int.reduceNeg, and_false, false_and, and_true, true_and, or_false, false_or, ↓reduceIte] <;> arith

end M3
