/-
M3Sums.lean  --  Mathlib-free (Lean core v4.13.0).  Imports M3Defs.

Bookkeeping for finite sums used by the M3* files:
  * `nsum f a n = Σ_{i<n} f (a+i)` (from M3Defs): append, peel-left, congruence;
  * `csum h l = Σ_{i=1}^{l} h i` (chain-indexed sums) and the two reindexings
      nsum F a l       = Σ_{i=1}^{l} F (a - 1 + i)      (right chain, read outward)
      nsum F (a - l) l = Σ_{i=1}^{l} F (a - i)          (left chain, read outward);
  * the shift identity Σ_{i=1}^{l} h(i, i+1) = Σ_{i=2}^{l+1} h(i-1, i).
-/
import M3Defs

namespace M3

theorem nsum_append (f : Int → Nat) (a : Int) (m : Nat) : ∀ n,
    nsum f a (m + n) = nsum f a m + nsum f (a + m) n
  | 0 => by simp [nsum]
  | n + 1 => by
    rw [← Nat.add_assoc, nsum_succ, nsum_append f a m n, nsum_succ]
    have : a + ((m + n : Nat) : Int) = a + (m : Int) + (n : Int) := by push_cast; omega
    rw [this]; omega

theorem nsum_succ_left (f : Int → Nat) (a : Int) : ∀ n,
    nsum f a (n + 1) = f a + nsum f (a + 1) n
  | 0 => by simp [nsum]
  | n + 1 => by
    rw [nsum_succ, nsum_succ_left f a n, nsum_succ]
    have : a + ((n + 1 : Nat) : Int) = a + 1 + (n : Int) := by push_cast; omega
    rw [this]; omega

theorem nsum_congr {f g : Int → Nat} {a : Int} : ∀ {n : Nat},
    (∀ i : Nat, i < n → f (a + i) = g (a + i)) → nsum f a n = nsum g a n
  | 0, _ => rfl
  | n + 1, h => by
    rw [nsum_succ, nsum_succ, nsum_congr (fun i hi => h i (by omega)), h n (by omega)]

theorem nsum_eq_zero {f : Int → Nat} {a : Int} {n : Nat}
    (h : ∀ i : Nat, i < n → f (a + i) = 0) : nsum f a n = 0 := by
  have : nsum f a n = nsum (fun _ => 0) a n := nsum_congr h
  rw [this]
  clear h this
  induction n with
  | zero => rfl
  | succ n ih => rw [nsum_succ, ih]

/-- `csum h l = h 1 + … + h l` -/
def csum (h : Nat → Nat) : Nat → Nat
  | 0 => 0
  | l + 1 => csum h l + h (l + 1)

theorem csum_succ (h : Nat → Nat) (l : Nat) : csum h (l + 1) = csum h l + h (l + 1) := rfl

theorem csum_congr {h h' : Nat → Nat} : ∀ {l : Nat},
    (∀ i, 1 ≤ i → i ≤ l → h i = h' i) → csum h l = csum h' l
  | 0, _ => rfl
  | l + 1, H => by
    rw [csum_succ, csum_succ, csum_congr (fun i h1 h2 => H i h1 (by omega)), H (l + 1) (by omega) (by omega)]

theorem csum_add (h h' : Nat → Nat) : ∀ l, csum (fun i => h i + h' i) l = csum h l + csum h' l
  | 0 => rfl
  | l + 1 => by rw [csum_succ, csum_succ, csum_succ, csum_add h h' l]; omega

/-- right chain reindexing: edge/site `a - 1 + i` is chain position `i` -/
theorem nsum_right (F : Int → Nat) (a : Int) : ∀ l,
    nsum F a l = csum (fun i => F (a - 1 + i)) l
  | 0 => rfl
  | l + 1 => by
    rw [nsum_succ, csum_succ, nsum_right F a l]
    have : a - 1 + ((l + 1 : Nat) : Int) = a + (l : Int) := by push_cast; omega
    rw [this]

/-- left chain reindexing: edge/site `a - i` is chain position `i` -/
theorem nsum_left (F : Int → Nat) (a : Int) : ∀ l : Nat,
    nsum F (a - (l : Int)) l = csum (fun i => F (a - (i : Int))) l
  | 0 => rfl
  | l + 1 => by
    rw [nsum_succ_left, csum_succ, ← nsum_left F a l]
    have h1 : a - ((l + 1 : Nat) : Int) + 1 = a - (l : Int) := by push_cast; omega
    rw [h1]; omega

/-- Σ_{i=1}^{l} h(i, i+1) = Σ_{i=1}^{l+1} [i ≥ 2] h(i-1, i) -/
theorem csum_shift (h : Nat → Nat → Nat) : ∀ l,
    csum (fun i => h i (i + 1)) l = csum (fun i => if 2 ≤ i then h (i - 1) i else 0) (l + 1)
  | 0 => by simp [csum]
  | l + 1 => by
    rw [csum_succ, csum_shift h l, csum_succ (fun i => if 2 ≤ i then h (i - 1) i else 0) (l + 1)]
    simp only [show 2 ≤ l + 1 + 1 from by omega, if_true, show l + 1 + 1 - 1 = l + 1 from by omega]

end M3
