import HTWM1
import Mathlib.Order.Bounds.Basic

/-!
# HTWM2: the table is the minimum (L11-L13)
-/
namespace M3

macro "arith2" : tactic => `(tactic| ((try simp only [Int.reduceEq, Int.reduceNeg, Int.reduceNeg, and_true, true_and, and_false, false_and, or_false, false_or, imp_false, implies_true, true_imp_iff, false_imp_iff, not_false_eq_true, not_true_eq_false, ↓reduceIte, Int.neg_neg]); (repeat' split) <;> omega))

macro "arith3" : tactic => `(tactic| ((try simp only [Int.reduceEq, Int.reduceNeg, Int.reduceNeg, and_true, true_and, and_false, false_and, or_false, false_or, imp_false, implies_true, true_imp_iff, false_imp_iff, not_false_eq_true, not_true_eq_false, ↓reduceIte, Int.neg_neg] at *); (repeat' split) <;> omega))

def tt (wr wl : Nat) (x : Int) : Nat := (((wr : Int) - wl + x) / 2).toNat
def Ps (d1 i1 : Int) : Nat := if d1 = 1 ∧ i1 = -1 then 1 else 0
def Pe (d e dm im : Int) : Nat :=
  if d = 1 then (if dm = -1 ∧ im = e then 1 else 0)
  else (if dm = -1 then 1 else 0) + (if dm = 1 ∧ im = e then 1 else 0)
def pm (x : Int) : Prop := x = 1 ∨ x = -1
def InkOK (y i : Int) : Prop := pm i ∧ (0 < y → i = 1) ∧ (y < 0 → i = -1)
def okE (we wo : Nat) : Prop := 0 < we ∧ ¬ (we = 1 ∧ 0 < wo)

/-- costs at the vertex 0, k ≠ 0 -/
def costS (R Lf : Int) (wr wl : Nat) : Set ℕ := {n | ∃ d1 i1, pm d1 ∧
  ((d1 = 1 ∧ okE wr wl ∧ InkOK R i1) ∨ (d1 = -1 ∧ okE wl wr ∧ InkOK Lf i1)) ∧
  n = tt wr wl (-d1) + Ps d1 i1}
/-- costs at the vertex k ≠ 0 -/
def costE (d e R Lf : Int) (wr wl : Nat) : Set ℕ := {n | ∃ dm im, pm dm ∧
  ((dm = -1 ∧ okE wr wl ∧ InkOK R im) ∨ (dm = 1 ∧ okE wl wr ∧ InkOK Lf im)) ∧
  n = tt wr wl dm + Pe d e dm im}
/-- costs for k = 0 -/
def cost0 (d e R Lf : Int) (wr wl : Nat) : Set ℕ := {n | ∃ d1 dm i1 im, pm d1 ∧ pm dm ∧
  0 < (if d1 = 1 then wr else wl) ∧ 0 < (if dm = -1 then wr else wl) ∧
  ¬ (d1 = -dm ∧ (if d1 = 1 then wr else wl) = 2 ∧ 0 < (if d1 = 1 then wl else wr)) ∧
  InkOK (if d1 = 1 then R else Lf) i1 ∧ InkOK (if dm = -1 then R else Lf) im ∧
  (d1 = -dm → (if d1 = 1 then R else Lf) = 0 → im = -i1) ∧
  n = tt wr wl (-d1 + dm) + Ps d1 i1 + Pe d e dm im}

def inkOf (y : Int) : Int := if y < 0 then -1 else 1
theorem inkOf_ok (y : Int) : InkOK y (inkOf y) := by
  unfold InkOK pm inkOf; split <;> omega

theorem least_s_pos (R Lf : Int) (wr wl : Nat) (hR : R % 2 = 1) (hL : Lf % 2 = 0)
    (hr : Wt R wr) (hl : Wt Lf wl) : IsLeast (costS R Lf wr wl) (ksPos R wl) := by
  unfold Wt at hr hl
  have hwr : (wr : Int) = R.natAbs := by omega
  constructor
  · by_cases hsb : wl / 2 ≤ (R.natAbs - 1) / 2
    · refine ⟨1, inkOf R, Or.inl rfl, Or.inl ⟨rfl, ?_, inkOf_ok R⟩, ?_⟩
      · unfold okE; omega
      · unfold ksPos tt Ps inkOf; arith2
    · refine ⟨-1, inkOf Lf, Or.inr rfl, Or.inr ⟨rfl, ?_, inkOf_ok Lf⟩, ?_⟩
      · unfold okE; omega
      · unfold ksPos tt Ps; arith2
  · rintro n ⟨d1, i1, hd, hc, rfl⟩
    unfold okE InkOK pm at hc
    unfold ksPos tt Ps
    rcases hd with rfl | rfl <;> arith2


def inkFree (y e : Int) : Int := if y = 0 then -e else inkOf y
theorem inkFree_ok (y e : Int) (he : pm e) : InkOK y (inkFree y e) := by
  unfold InkOK pm inkFree inkOf at *; split <;> (try split) <;> omega

theorem least_s_neg (R Lf : Int) (wr wl : Nat) (hR : R % 2 = 0) (hL : Lf % 2 = 1)
    (hr : Wt R wr) (hl : Wt Lf wl) : IsLeast (costS R Lf wr wl) (ksNeg R wr Lf) := by
  unfold Wt at hr hl
  have hwl : (wl : Int) = Lf.natAbs := by omega
  constructor
  · by_cases hsb : wr / 2 ≤ (Lf.natAbs - 1) / 2
    · refine ⟨-1, inkOf Lf, Or.inr rfl, Or.inr ⟨rfl, ?_, inkOf_ok Lf⟩, ?_⟩
      · unfold okE; omega
      · unfold ksNeg tt Ps isNeg; arith2
    · refine ⟨1, inkOf R, Or.inl rfl, Or.inl ⟨rfl, ?_, inkOf_ok R⟩, ?_⟩
      · unfold okE; omega
      · unfold ksNeg tt Ps isNeg inkOf; arith2
  · rintro n ⟨d1, i1, hd, hc, rfl⟩
    unfold okE InkOK pm at hc
    unfold ksNeg tt Ps isNeg
    rcases hd with rfl | rfl <;> arith2

theorem least_e_pos (d e R Lf : Int) (wr wl : Nat) (hR : R % 2 = 0) (hL : Lf % 2 = 1)
    (hr : Wt R wr) (hl : Wt Lf wl) (hd : d = 1 ∨ d = -1) (he : e = 1 ∨ e = -1) :
    IsLeast (costE d e R Lf wr wl) (kePos d e R wr Lf) := by
  unfold Wt at hr hl
  have hwl : (wl : Int) = Lf.natAbs := by omega
  have hep : pm e := he
  constructor
  · by_cases hsb : wr / 2 ≤ (Lf.natAbs - 1) / 2
    · refine ⟨1, inkOf Lf, Or.inl rfl, Or.inr ⟨rfl, ?_, inkOf_ok Lf⟩, ?_⟩
      · unfold okE; omega
      · unfold kePos tt Pe sgEq inkOf; rcases hd with rfl | rfl <;> rcases he with rfl | rfl <;> arith2
    · refine ⟨-1, inkFree R e, Or.inr rfl, Or.inl ⟨rfl, ?_, inkFree_ok R e hep⟩, ?_⟩
      · unfold okE; omega
      · unfold kePos tt Pe sgEq inkFree inkOf; rcases hd with rfl | rfl <;> rcases he with rfl | rfl <;> arith2
  · rintro n ⟨dm, im, hdm, hc, rfl⟩
    unfold okE InkOK pm at hc
    unfold kePos tt Pe sgEq
    rcases hd with rfl | rfl <;> rcases he with rfl | rfl <;> rcases hdm with rfl | rfl <;> arith2

theorem least_e_neg (d e R Lf : Int) (wr wl : Nat) (hR : R % 2 = 1) (hL : Lf % 2 = 0)
    (hr : Wt R wr) (hl : Wt Lf wl) (hd : d = 1 ∨ d = -1) (he : e = 1 ∨ e = -1) :
    IsLeast (costE d e R Lf wr wl) (keNeg d e R Lf wl) := by
  unfold Wt at hr hl
  have hwr : (wr : Int) = R.natAbs := by omega
  have hep : pm e := he
  constructor
  · by_cases hsb : wl / 2 ≤ (R.natAbs - 1) / 2
    · refine ⟨-1, inkOf R, Or.inr rfl, Or.inl ⟨rfl, ?_, inkOf_ok R⟩, ?_⟩
      · unfold okE; omega
      · unfold keNeg tt Pe sgEq inkOf; rcases hd with rfl | rfl <;> rcases he with rfl | rfl <;> arith2
    · refine ⟨1, inkFree Lf e, Or.inl rfl, Or.inr ⟨rfl, ?_, inkFree_ok Lf e hep⟩, ?_⟩
      · unfold okE; omega
      · unfold keNeg tt Pe sgEq inkFree inkOf; rcases hd with rfl | rfl <;> rcases he with rfl | rfl <;> arith2
  · rintro n ⟨dm, im, hdm, hc, rfl⟩
    unfold okE InkOK pm at hc
    unfold keNeg tt Pe sgEq
    rcases hd with rfl | rfl <;> rcases he with rfl | rfl <;> rcases hdm with rfl | rfl <;> arith2





end M3
