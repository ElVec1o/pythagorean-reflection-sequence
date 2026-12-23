import HTWR1
import HTGM8
import Mathlib.Data.Int.Interval
import Mathlib.Order.Lattice

/-!
# HTWR2: the word length of `Λ ≀ ℤ` in terms of two half sequences

The lamps are cut at the origin into the half sequences `l_i = λ_{-1-i}` and `u_i = λ_i`, for both signs of the marker
(`E : Wr Λ ≃ ℤ × (Hs Λ × Hs Λ)`).  For a half sequence `u`, `ln u` is the number of sites up to the last nontrivial
one, `sm N u` the sum of the lengths of its entries, `B N u = sm N u + 2 ln u` and
`R N k u = sm N u + (2 max (k, ln u - 1) - k)`.

* `isLen_L`: the word length of `w` for `GY Y` is `B l + R k u` if the marker is `k ≥ 0`, and `R k l + 1 + R 0 u` if it
  is `-(k + 1)`.
* `B_cons`, `R0_cons`, `Rs_cons`: the recursions of `B` and `R` when one entry is put in front.
-/

namespace HTWR

open LL (Wr)
open HTGM1 (fsum SuppNat)
open Classical

variable {Λ : Type*} [Group Λ]

/-! ### Half sequences -/

/-- finitely supported half sequences -/
abbrev Hs (Λ : Type*) [Group Λ] := {u : ℕ → Λ // ∃ M : ℕ, ∀ i, M ≤ i → u i = 1}

def triv : Hs Λ := ⟨fun _ => 1, ⟨0, fun _ _ => rfl⟩⟩

/-- put the entry `x` in front of `u` -/
def hcons (x : Λ) (u : Hs Λ) : Hs Λ := ⟨fun i => match i with | 0 => x | i + 1 => u.1 i, by
  obtain ⟨N, hN⟩ := u.2
  refine ⟨N + 1, fun i hi => ?_⟩
  cases i with
  | zero => omega
  | succ i => exact hN i (by omega)⟩

def htail (u : Hs Λ) : Hs Λ := ⟨fun i => u.1 (i + 1), by
  obtain ⟨N, hN⟩ := u.2
  exact ⟨N, fun i hi => hN (i + 1) (by omega)⟩⟩

def consE : Λ × Hs Λ ≃ Hs Λ where
  toFun p := hcons p.1 p.2
  invFun u := (u.1 0, htail u)
  left_inv _ := rfl
  right_inv u := Subtype.ext (funext fun i => by cases i <;> rfl)

theorem hcons_triv : hcons (1 : Λ) triv = triv :=
  Subtype.ext (funext fun i => by cases i <;> rfl)

/-- the number of sites up to the last nontrivial one -/
noncomputable def ln (u : Hs Λ) : ℕ := Nat.find u.2

/-- the sum of the lengths of the entries -/
noncomputable def sm (N : Λ → ℕ) (u : Hs Λ) : ℕ := ∑ᶠ i, N (u.1 i)

noncomputable def B (N : Λ → ℕ) (u : Hs Λ) : ℕ := sm N u + 2 * ln u

noncomputable def R (N : Λ → ℕ) (k : ℕ) (u : Hs Λ) : ℕ := sm N u + (2 * max k (ln u - 1) - k)

theorem ln_le {u : Hs Λ} {M : ℕ} : ln u ≤ M ↔ ∀ i, M ≤ i → u.1 i = 1 :=
  ⟨fun h i hi => Nat.find_spec u.2 i (le_trans h hi), fun h => Nat.find_min' u.2 h⟩

theorem ln_triv : ln (triv : Hs Λ) = 0 := Nat.le_zero.1 (ln_le.2 fun _ _ => rfl)

theorem ln_cons_le {x : Λ} {u : Hs Λ} {M : ℕ} : ln (hcons x u) ≤ M + 1 ↔ ln u ≤ M := by
  rw [ln_le, ln_le]
  constructor
  · intro h i hi
    exact h (i + 1) (by omega)
  · intro h i hi
    cases i with
    | zero => omega
    | succ i => exact h i (by omega)

theorem ln_cons (x : Λ) (u : Hs Λ) : ln (hcons x u) - 1 = ln u := by
  have h1 := (ln_cons_le (x := x) (u := u) (M := ln u)).2 (le_refl _)
  have h2 := (ln_cons_le (x := x) (u := u) (M := ln (hcons x u) - 1)).1 (by omega)
  omega

theorem ln_cons_pos {x : Λ} {u : Hs Λ} (h : ¬ (x = 1 ∧ u = triv)) : 1 ≤ ln (hcons x u) := by
  by_contra hcon
  have h0 := ln_le.1 (show ln (hcons x u) ≤ 0 by omega)
  exact h ⟨h0 0 (le_refl _), Subtype.ext (funext fun i => h0 (i + 1) (Nat.zero_le _))⟩

theorem sm_triv {N : Λ → ℕ} (h1 : N 1 = 0) : sm N (triv : Hs Λ) = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun _ => h1

theorem sm_cons {N : Λ → ℕ} (h1 : N 1 = 0) (x : Λ) (u : Hs Λ) : sm N (hcons x u) = N x + sm N u := by
  obtain ⟨M, hM⟩ := (hcons x u).2
  exact HTGM8.nsum_succ (f := fun i => N ((hcons x u).1 i)) (N := M) (fun i hi => by
    show N ((hcons x u).1 i) = 0
    rw [hM i hi, h1])

/-! ### The recursions -/

section rec

variable {N : Λ → ℕ} (h1 : N 1 = 0)
include h1

theorem B_triv : B N (triv : Hs Λ) = 0 := by
  unfold B
  rw [sm_triv h1, ln_triv]

theorem B_cons {x : Λ} {u : Hs Λ} (h : ¬ (x = 1 ∧ u = triv)) : B N (hcons x u) = 2 + (N x + B N u) := by
  have e1 := ln_cons x u
  have e2 := ln_cons_pos h
  unfold B
  rw [sm_cons h1]
  omega

theorem R0_cons (x : Λ) (u : Hs Λ) : R N 0 (hcons x u) = N x + B N u := by
  unfold B R
  rw [sm_cons h1, ln_cons]
  omega

theorem Rs_cons (k : ℕ) (x : Λ) (u : Hs Λ) : R N (k + 1) (hcons x u) = N x + R N k u + 1 := by
  unfold R
  rw [sm_cons h1, ln_cons]
  omega

end rec

/-! ### The two halves of an element -/

theorem lamp_bdd (w : Wr Λ) : ∃ M : ℕ, ∀ i : ℤ, M ≤ i.natAbs → w.lamp i = 1 := by
  obtain ⟨a, ha⟩ := w.fin.bddAbove
  obtain ⟨b, hb⟩ := w.fin.bddBelow
  refine ⟨a.natAbs + b.natAbs + 1, fun j hj => ?_⟩
  by_contra hne
  have h1 := ha (show j ∈ Function.mulSupport w.lamp from hne)
  have h2 := hb (show j ∈ Function.mulSupport w.lamp from hne)
  omega

/-- the lamps at `-1, -2, …` -/
def lh (w : Wr Λ) : Hs Λ := ⟨fun i => w.lamp (Int.negSucc i), by
  obtain ⟨M, hM⟩ := lamp_bdd w
  exact ⟨M, fun i hi => hM _ (by omega)⟩⟩

/-- the lamps at `0, 1, …` -/
def rh (w : Wr Λ) : Hs Λ := ⟨fun i => w.lamp (Int.ofNat i), by
  obtain ⟨M, hM⟩ := lamp_bdd w
  exact ⟨M, fun i hi => hM _ hi⟩⟩

/-- the lamps with given halves -/
def glue (l u : ℕ → Λ) : ℤ → Λ
  | Int.ofNat i => u i
  | Int.negSucc i => l i

/-- an element is its marker with the two halves of its lamps -/
def E : Wr Λ ≃ ℤ × (Hs Λ × Hs Λ) where
  toFun w := (w.pos, lh w, rh w)
  invFun x := ⟨glue x.2.1.1 x.2.2.1, x.1, by
    obtain ⟨k, ⟨l, M, hM⟩, ⟨u, M', hM'⟩⟩ := x
    refine (Finset.Icc (-((M + M' + 1 : ℕ) : ℤ)) ((M + M' + 1 : ℕ) : ℤ)).finite_toSet.subset (fun j hj => ?_)
    by_contra hcon
    simp only [Finset.coe_Icc, Set.mem_Icc, not_and_or, not_le] at hcon
    apply hj
    cases j with
    | ofNat i => exact hM' i (by have : Int.ofNat i = (i : ℤ) := rfl; omega)
    | negSucc i => exact hM i (by omega)⟩
  left_inv w := Wr.ext (funext fun j => by cases j <;> rfl) rfl
  right_inv _ := rfl

/-- the length in terms of the marker and the two halves -/
noncomputable def L (N : Λ → ℕ) : ℤ × (Hs Λ × Hs Λ) → ℕ
  | (Int.ofNat k, l, u) => B N l + R N k u
  | (Int.negSucc k, l, u) => R N k l + 1 + R N 0 u

theorem Sw_split {N : Λ → ℕ} (h1 : N 1 = 0) (w : Wr Λ) : Sw N w = sm N (lh w) + sm N (rh w) := by
  obtain ⟨M, hM⟩ := supp_nat h1 w
  have h := HTGM8.two_sided hM (g := fun _ => 0) (M := 0) (fun _ _ => rfl)
  rw [HTGM1.fsum_zero (fun _ => rfl)] at h
  have e : (fun i : ℕ => N (w.lamp (-1 - (i : ℤ))) + 0) = fun i => N ((lh w).1 i) := funext fun i => by
    show N (w.lamp (-1 - (i : ℤ))) = N (w.lamp (Int.negSucc i))
    rw [show -1 - (i : ℤ) = Int.negSucc i by omega]
  have h' : Sw N w + 0 = 0 + sm N (rh w) + ∑ᶠ i : ℕ, (N (w.lamp (-1 - (i : ℤ))) + 0) := h
  rw [e] at h'
  have h'' : Sw N w + 0 = 0 + sm N (rh w) + sm N (lh w) := h'
  omega

theorem hull_iff {w : Wr Λ} {a c : ℤ} : Hull w a c ↔
    (a ≤ 0 ∧ a ≤ w.pos ∧ 0 ≤ c ∧ w.pos ≤ c) ∧ (ln (lh w) : ℤ) ≤ -a ∧ (ln (rh w) : ℤ) ≤ c + 1 := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨⟨h1, h2, h3, h4⟩, ?_, ?_⟩
    · have : ln (lh w) ≤ (-a).toNat := ln_le.2 fun i hi => by
        by_contra hne
        have := h5 (Int.negSucc i) hne
        omega
      omega
    · have : ln (rh w) ≤ (c + 1).toNat := ln_le.2 fun i hi => by
        by_contra hne
        have := (h5 (i : ℤ) hne).2
        omega
      omega
  · rintro ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩
    refine ⟨h1, h2, h3, h4, fun i hi => ?_⟩
    by_contra hcon
    apply hi
    rcases lt_or_ge i 0 with h | h
    · have := ln_le.1 (le_refl (ln (lh w))) (-1 - i).toNat (by omega)
      have e : Int.negSucc (-1 - i).toNat = i := by omega
      rw [← e]
      exact this
    · have := ln_le.1 (le_refl (ln (rh w))) i.toNat (by omega)
      have e : ((i.toNat : ℕ) : ℤ) = i := by omega
      rw [← e]
      exact this

/-! ### The length formula -/

variable {Y : Set Λ} {N : Λ → ℕ}

/-- `L` is the least cost of a hull -/
theorem L_min (h1 : N 1 = 0) (w : Wr Λ) : (∃ a c, Hull w a c ∧ cost N w a c = L N (E w)) ∧
    ∀ a c, Hull w a c → (L N (E w) : ℤ) ≤ cost N w a c := by
  have hs := Sw_split h1 w
  have hL : L N (E w) = L N (w.pos, lh w, rh w) := rfl
  rw [hL]
  simp only [hull_iff]
  unfold cost
  rw [hs]
  generalize lh w = l
  generalize rh w = u
  generalize w.pos = p
  cases p with
  | ofNat k =>
    have e : L N (Int.ofNat k, l, u) = sm N l + 2 * ln l + (sm N u + (2 * max k (ln u - 1) - k)) := rfl
    have e' : Int.ofNat k = (k : ℤ) := rfl
    rw [e, e']
    refine ⟨⟨-(ln l : ℤ), ((max k (ln u - 1) : ℕ) : ℤ), by omega, by omega⟩, fun a c h => by omega⟩
  | negSucc k =>
    have e : L N (Int.negSucc k, l, u) =
        sm N l + (2 * max k (ln l - 1) - k) + 1 + (sm N u + (2 * max 0 (ln u - 1) - 0)) := rfl
    rw [e]
    refine ⟨⟨-((max k (ln l - 1) : ℕ) : ℤ) - 1, ((ln u - 1 : ℕ) : ℤ), by omega, by omega⟩, fun a c h => by omega⟩

/-- the word length of `w` for `GY Y` is `L N (E w)`; in particular `GY Y` generates -/
theorem isLen_L (hN : Nrm Y N) (w : Wr Λ) : IsLen (GY Y) w (L N (E w)) := by
  obtain ⟨⟨a, c, h1, h2⟩, h3⟩ := L_min hN.one w
  refine ⟨upper hN _ w a c h1 h2, ?_⟩
  rintro m ⟨xs, hx, rfl, rfl⟩
  obtain ⟨a', c', h4, h5⟩ := lower hN xs hx
  have := h3 a' c' h4
  omega

theorem isLen_iff (hN : Nrm Y N) (w : Wr Λ) (n : ℕ) : IsLen (GY Y) w n ↔ L N (E w) = n := by
  have h := isLen_L hN w
  constructor
  · intro h'
    exact le_antisymm (h.2 n h'.1) (h'.2 _ h.1)
  · rintro rfl
    exact h

end HTWR

#print axioms HTWR.isLen_L
#print axioms HTWR.isLen_iff
#print axioms HTWR.B_cons
#print axioms HTWR.Rs_cons
