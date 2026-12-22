import HKSLSeq
import Mathlib.Data.Finset.Card

/-!
# Half lengths of the solutions

The solutions of the equation of the gadget are indexed by `t : ℕ`: `t = 2 k` is `g_k` and `t = 2 k + 1` is `g_(-k-1)`.
-/

namespace HS

open Finset

/-- Half the length of the solution `t`. -/
def ell (t : ℕ) : ℕ := if t % 2 = 0 then 2 * p (t / 2) - 1 else 2 * p (t / 2) + 2

lemma ell_even (k : ℕ) : ell (2 * k) = 2 * p k - 1 := by
  rw [ell, if_pos (by omega), show 2 * k / 2 = k by omega]
lemma ell_odd (k : ℕ) : ell (2 * k + 1) = 2 * p k + 2 := by
  rw [ell, if_neg (by omega), show (2 * k + 1) / 2 = k by omega]

lemma p_gap (k : ℕ) : p k + 3 ≤ p (k + 1) := by
  have h1 := p_eq k
  have h2 := p_eq (k + 1)
  have h3 := w_step k
  have h4 := (wx_bd k).1
  push_cast at h2
  omega

lemma ell_strictMono : StrictMono ell := by
  refine strictMono_nat_of_lt_succ fun t => ?_
  rcases Nat.even_or_odd' t with ⟨k, rfl | rfl⟩
  · rw [ell_even, ell_odd]; omega
  · rw [ell_odd, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, ell_even]
    have := p_gap k
    omega

lemma le_ell (t : ℕ) : t ≤ ell t := ell_strictMono.le_apply

/-- The number of solutions with `ell t ≤ j`. -/
def cnt (j : ℕ) : ℕ := ((range (j + 1)).filter fun t => ell t ≤ j).card

open Classical in
lemma cnt_succ (j : ℕ) : cnt (j + 1) = cnt j + if ∃ t, ell t = j + 1 then 1 else 0 := by
  have h1 : (range (j + 1 + 1)).filter (fun t => ell t ≤ j + 1) =
      (range (j + 1)).filter (fun t => ell t ≤ j) ∪ (range (j + 1 + 1)).filter (fun t => ell t = j + 1) := by
    ext t
    have := le_ell t
    simp only [mem_union, mem_filter, mem_range]
    omega
  rw [cnt, h1, card_union_of_disjoint, cnt]
  · congr 1
    split_ifs with h
    · obtain ⟨t, ht⟩ := h
      rw [card_eq_one]
      refine ⟨t, ?_⟩
      ext s
      rw [mem_filter, mem_range, mem_singleton]
      constructor
      · rintro ⟨_, hs⟩; exact ell_strictMono.injective (hs.trans ht.symm)
      · rintro rfl; have := le_ell s; exact ⟨by omega, ht⟩
    · rw [card_eq_zero, filter_eq_empty_iff]
      exact fun t _ ht => h ⟨t, ht⟩
  · rw [disjoint_left]
    intro t ht ht'
    simp only [mem_filter] at ht ht'
    omega

lemma ell_zero : ell 0 = 0 := by have := ell_even 0; rw [p_zero] at this; simpa using this

lemma cnt_zero : cnt 0 = 1 := by
  rw [cnt, card_eq_one]
  refine ⟨0, ?_⟩
  ext t
  rw [mem_filter, mem_range, mem_singleton]
  constructor
  · rintro ⟨h, _⟩; omega
  · rintro rfl; exact ⟨by omega, ell_zero.le⟩

/-- The odd values of `ell`. -/
lemma ell_eq_odd (n : ℕ) : (∃ t, ell t = 2 * n + 1) ↔ ∃ k, 1 ≤ k ∧ n + 1 = p k := by
  constructor
  · rintro ⟨t, ht⟩
    rcases Nat.even_or_odd' t with ⟨k, rfl | rfl⟩
    · rw [ell_even] at ht
      refine ⟨k, ?_, by omega⟩
      rcases k with _ | k
      · rw [p_zero] at ht; omega
      · omega
    · rw [ell_odd] at ht; omega
  · rintro ⟨k, _, hk⟩
    exact ⟨2 * k, by rw [ell_even]; omega⟩

end HS
