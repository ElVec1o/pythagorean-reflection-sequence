import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# HTUN1: two finite identities between rational functions (Ramanujan 1916)

`R` is a commutative ring and `u : ℕ → R` any sequence with `u m * u n = u (m+n) * (1 + u m + u n)`.
No power series here.  `Par R` packs `a`, `b = a⁻¹`, `c0 = (1+a)/(2(1-a))`, `c1 = a/(1-a)^2` by their
defining equations; no division and no hypothesis `a ≠ 1` is needed, and `R` need not be a domain.
-/

namespace HT.UN

open Finset

noncomputable section

variable {R : Type*} [CommRing R]

/-- parameters: `b = a⁻¹`, `c0 = (1+a)/(2(1-a))`, `c1 = a/(1-a)²`. -/
structure Par (R : Type*) [CommRing R] where
  (a b c0 c1 : R)
  hab : a * b = 1
  h0 : 2 * c0 * (1 - a) = 1 + a
  h1 : c1 * (1 - a) ^ 2 = a

variable (p : Par R)

def Par.e (k : ℕ) : R := p.a ^ k + p.b ^ k
def Par.o (k : ℕ) : R := p.a ^ k - p.b ^ k

def Rel (u : ℕ → R) : Prop := ∀ m n, 1 ≤ m → 1 ≤ n → u m * u n = u (m + n) * (1 + u m + u n)

/-- the corner: pairs `m, n ≤ M` with `m + n > M` -/
def corner (w : ℕ → ℕ → R) (M : ℕ) : R :=
  ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M, if M < m + n then w m n else 0

/-! ### L1. The corner when `M` grows -/

theorem corner_succ (w : ℕ → ℕ → R) (N : ℕ) : corner w (N + 1) = corner w N
    - ∑ m ∈ Icc 1 N, w m (N + 1 - m) + ∑ m ∈ Icc 1 N, (w m (N + 1) + w (N + 1) m)
    + w (N + 1) (N + 1) := by
  unfold corner
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
  simp only [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
  have h1 : ∀ m ∈ Icc 1 N, (∑ n ∈ Icc 1 N, if N + 1 < m + n then w m n else 0)
      = (∑ n ∈ Icc 1 N, if N < m + n then w m n else 0) - w m (N + 1 - m) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have : ∀ n ∈ Icc 1 N, (if N + 1 < m + n then w m n else 0)
        = (if N < m + n then w m n else 0) - (if n = N + 1 - m then w m n else 0) := by
      intro n _
      by_cases h : N + 1 < m + n
      · rw [if_pos h, if_pos (by omega), if_neg (by omega)]; ring
      · by_cases h' : N < m + n
        · rw [if_neg h, if_pos h', if_pos (by omega)]; ring
        · rw [if_neg h, if_neg h', if_neg (by omega)]; ring
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    rw [if_pos (by rw [Finset.mem_Icc]; omega)]
  have h2 : ∀ m ∈ Icc 1 N, (if N + 1 < m + (N + 1) then w m (N + 1) else 0) = w m (N + 1) := by
    intro m hm; rw [Finset.mem_Icc] at hm; rw [if_pos (by omega)]
  have h3 : ∀ n ∈ Icc 1 N, (if N + 1 < N + 1 + n then w (N + 1) n else 0) = w (N + 1) n := by
    intro n hn; rw [Finset.mem_Icc] at hn; rw [if_pos (by omega)]
  rw [Finset.sum_add_distrib, Finset.sum_congr rfl h1, Finset.sum_congr rfl h2,
    Finset.sum_congr rfl h3, if_pos (by omega), Finset.sum_sub_distrib]
  have h4 : ∑ m ∈ Icc 1 N, (w m (N + 1) + w (N + 1) m) = ∑ m ∈ Icc 1 N, w m (N + 1)
      + ∑ m ∈ Icc 1 N, w (N + 1) m := Finset.sum_add_distrib
  rw [h4]; ring

/-- reflection `m ↦ M+1-m` -/
theorem sum_reflect (f : ℕ → ℕ → R) (M : ℕ) :
    ∑ m ∈ Icc 1 M, f m (M + 1 - m) = ∑ m ∈ Icc 1 M, f (M + 1 - m) m := by
  refine Finset.sum_nbij' (fun m => M + 1 - m) (fun m => M + 1 - m) ?_ ?_ ?_ ?_ ?_
  · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
  · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
  · intro m hm; rw [Finset.mem_Icc] at hm; dsimp only; omega
  · intro m hm; rw [Finset.mem_Icc] at hm; dsimp only; omega
  · intro m hm; rw [Finset.mem_Icc] at hm
    have : M + 1 - (M + 1 - m) = m := by omega
    dsimp only
    rw [this]

/-! ### L2. Laurent identities -/

theorem Par.ab_pow (k : ℕ) : p.a ^ k * p.b ^ k = 1 := by
  rw [← mul_pow, p.hab, one_pow]

theorem e_mul_e {m n : ℕ} (h : m ≤ n) : p.e m * p.e n = p.e (n + m) + p.e (n - m) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have h1 := p.ab_pow m
  have : m + d - m = d := by omega
  rw [this]
  unfold Par.e
  linear_combination (p.b ^ d + p.a ^ d) * h1

theorem o_mul_o {m n : ℕ} (h : m ≤ n) : p.o m * p.o n = p.e (n + m) - p.e (n - m) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have h1 := p.ab_pow m
  have : m + d - m = d := by omega
  rw [this]
  unfold Par.o Par.e
  linear_combination (-(p.b ^ d + p.a ^ d)) * h1

theorem o_sq (n : ℕ) : p.o n * p.o n = p.e (n + n) - 2 := by
  have h1 := p.ab_pow n
  unfold Par.o Par.e
  linear_combination (-2) * h1

theorem e_zero : p.e 0 = 2 := by simp [Par.e]; norm_num

theorem Par.hb : 2 * p.c0 * (p.b - 1) = p.b + 1 := by
  linear_combination p.b * p.h0 + (2 * p.c0 + 1) * p.hab

theorem Par.hc : 2 * p.c0 * (p.a - 1) = -(1 + p.a) := by linear_combination (-1) * p.h0

theorem Par.hq : p.c1 * (p.a + p.b - 2) = 1 := by
  linear_combination p.b * p.h1 + (-p.c1 * p.a + 2 * p.c1 + 1) * p.hab

theorem c0_o (M : ℕ) :
    2 * p.c0 * p.o (M + 1) = -(p.e (M + 1) + 2 + 2 * ∑ j ∈ Icc 1 M, p.e j) := by
  induction M with
  | zero =>
    simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty, Par.o, Par.e]
    linear_combination (-(p.a * (1 + p.b))) * p.hb + (2 * p.c0 * p.b - p.b - 2) * p.hab
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ M + 1)]
    unfold Par.o Par.e at ih ⊢
    linear_combination ih + p.a ^ (M + 1) * p.hc - p.b ^ (M + 1) * p.hb

theorem c1_Y (N : ℕ) : p.c1 * (p.e (N + 1) - p.e N) = 1 + ∑ j ∈ Icc 1 N, p.e j := by
  induction N with
  | zero =>
    simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty, Par.e]
    linear_combination p.hq
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
    unfold Par.e at ih ⊢
    linear_combination ih + (p.a ^ (N + 1) + p.b ^ (N + 1)) * p.hq + (-p.c1 * (p.a ^ N + p.b ^ N)) * p.hab

theorem c1_e (M : ℕ) : p.c1 * p.e (M + 1) = 2 * p.c1 + ((M + 1 : ℕ) : R)
    + ∑ j ∈ Icc 1 M, (((M + 1 : ℕ) : R) - j) * p.e j := by
  induction M with
  | zero =>
    simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty, Par.e]
    push_cast
    linear_combination p.hq
  | succ M ih =>
    have hY := c1_Y p (M + 1)
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ M + 1)] at hY ⊢
    have hs : ∑ j ∈ Icc 1 M, (((M + 1 + 1 : ℕ) : R) - j) * p.e j
        = ∑ j ∈ Icc 1 M, (((M + 1 : ℕ) : R) - j) * p.e j + ∑ j ∈ Icc 1 M, p.e j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast; ring
    rw [hs]
    push_cast at ih ⊢
    linear_combination ih + hY

/-! ### L3. F1 -/

theorem F1 {u : ℕ → R} (hu : Rel u) (M : ℕ) :
    (p.c0 + ∑ m ∈ Icc 1 M, u m * p.o m) ^ 2 = p.c0 ^ 2 + ∑ k ∈ Icc 1 M, (k : R) * u k * p.e k
      - 2 * ∑ k ∈ Icc 1 M, (u k + u k ^ 2) * p.e k - 2 * ∑ k ∈ Icc 1 M, (u k + u k ^ 2)
      + corner (fun m n => u m * u n * (p.e (m + n) + 2 * p.e m)) M := by
  induction M with
  | zero => simp [corner]
  | succ M ih =>
    have hA4' : ∑ m ∈ Icc 1 M, u (M + 1 - m) * p.e m = ∑ m ∈ Icc 1 M, u m * p.e (M + 1 - m) :=
      sum_reflect (fun x y => u y * p.e x) M
    have hA2' : ∑ m ∈ Icc 1 M, u (M + 1 - m) = ∑ m ∈ Icc 1 M, u m :=
      sum_reflect (fun _ y => u y) M
    have hf4 : p.o (M + 1) * ∑ m ∈ Icc 1 M, u m * p.o m
        = ∑ m ∈ Icc 1 M, u m * p.e (M + 1 + m) - ∑ m ∈ Icc 1 M, u m * p.e (M + 1 - m) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mem_Icc] at hm
      have := o_mul_o p (show m ≤ M + 1 by omega)
      linear_combination u m * this
    have hc1 : ∑ m ∈ Icc 1 M, u m * u (M + 1 - m) * (p.e (m + (M + 1 - m)) + 2 * p.e m)
        = u (M + 1) * (M * p.e (M + 1) + 2 * ∑ m ∈ Icc 1 M, p.e m
          + 2 * p.e (M + 1) * ∑ m ∈ Icc 1 M, u m + 2 * ∑ m ∈ Icc 1 M, u m * p.e m
          + 2 * ∑ m ∈ Icc 1 M, u m * p.e (M + 1 - m)) := by
      have : ∀ m ∈ Icc 1 M, u m * u (M + 1 - m) * (p.e (m + (M + 1 - m)) + 2 * p.e m) =
          u (M + 1) * p.e (M + 1) + (2 * u (M + 1)) * p.e m + (u (M + 1) * p.e (M + 1)) * u m
          + (2 * u (M + 1)) * (u m * p.e m) + (u (M + 1) * p.e (M + 1)) * u (M + 1 - m)
          + (2 * u (M + 1)) * (u (M + 1 - m) * p.e m) := by
        intro m hm
        rw [Finset.mem_Icc] at hm
        have h1 := hu m (M + 1 - m) (by omega) (by omega)
        rw [show m + (M + 1 - m) = M + 1 by omega] at h1 ⊢
        rw [h1]; ring
      rw [Finset.sum_congr rfl this]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
        Nat.add_sub_cancel, nsmul_eq_mul]
      rw [hA4', hA2']; ring
    have hc23 : ∑ m ∈ Icc 1 M, (u m * u (M + 1) * (p.e (m + (M + 1)) + 2 * p.e m)
        + u (M + 1) * u m * (p.e (M + 1 + m) + 2 * p.e (M + 1)))
        = u (M + 1) * (2 * ∑ m ∈ Icc 1 M, u m * p.e (M + 1 + m) + 2 * ∑ m ∈ Icc 1 M, u m * p.e m
          + 2 * p.e (M + 1) * ∑ m ∈ Icc 1 M, u m) := by
      have : ∀ m ∈ Icc 1 M, (u m * u (M + 1) * (p.e (m + (M + 1)) + 2 * p.e m)
          + u (M + 1) * u m * (p.e (M + 1 + m) + 2 * p.e (M + 1))) =
          (2 * u (M + 1)) * (u m * p.e (M + 1 + m)) + (2 * u (M + 1)) * (u m * p.e m)
          + (2 * u (M + 1) * p.e (M + 1)) * u m := by
        intro m _
        rw [Nat.add_comm m (M + 1)]; ring
      rw [Finset.sum_congr rfl this]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    have hc0 := c0_o p M
    have hsq := o_sq p (M + 1)
    simp only [Finset.sum_Icc_succ_top (show 1 ≤ M + 1 by omega)]
    rw [corner_succ]
    push_cast
    linear_combination ih + u (M + 1) * hc0 + (2 * u (M + 1)) * hf4 + (u (M + 1) ^ 2) * hsq
      + hc1 - hc23

/-! ### L4. F2 -/

theorem sum_id_two (M : ℕ) : 2 * ∑ m ∈ Icc 1 M, (m : R) = (M : R) * (M + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    push_cast
    linear_combination ih

theorem sum_Q (M : ℕ) :
    6 * ∑ m ∈ Icc 1 M, (m : R) * ((M : R) + 1 - m) = (M : R) ^ 3 + 3 * M ^ 2 + 2 * M := by
  induction M with
  | zero => simp
  | succ M ih =>
    have h2 := sum_id_two (R := R) M
    rw [Finset.sum_Icc_succ_top (by omega)]
    have : ∑ m ∈ Icc 1 M, (m : R) * (((M + 1 : ℕ) : R) + 1 - m)
        = ∑ m ∈ Icc 1 M, (m : R) * ((M : R) + 1 - m) + ∑ m ∈ Icc 1 M, (m : R) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      push_cast; ring
    rw [this]
    push_cast
    linear_combination ih + 3 * h2

theorem F2 {u : ℕ → R} (hu : Rel u) (M : ℕ) :
    6 * (p.c1 + ∑ m ∈ Icc 1 M, (m : R) * u m * p.e m) ^ 2
      = 6 * p.c1 ^ 2 + 24 * p.c1 * ∑ m ∈ Icc 1 M, (m : R) * u m
        + 12 * ∑ m ∈ Icc 1 M, (m : R) ^ 2 * (u m + u m ^ 2)
        + ∑ k ∈ Icc 1 M, ((k : R) ^ 3 - k + 24 * k * ∑ m ∈ Icc 1 M, (m : R) * u m) * u k * p.e k
        + 6 * corner (fun m n => u m * u n * ((m : R) * n * p.e (m + n)
            - 2 * n * ((m : R) + n) * p.e m)) M := by
  induction M with
  | zero => simp [corner]
  | succ M ih =>
    have hcast : ∀ m ∈ Icc 1 M, ((M + 1 - m : ℕ) : R) = (M : R) + 1 - m := by
      intro m hm; rw [Finset.mem_Icc] at hm
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hr : ∑ m ∈ Icc 1 M, u (M + 1 - m) * ((m : R) * ((M + 1 - m : ℕ) : R) * p.e (M + 1)
          - 2 * ((M + 1 - m : ℕ) : R) * ((M : R) + 1) * p.e m)
        = ∑ m ∈ Icc 1 M, u m * (((M + 1 - m : ℕ) : R) * m * p.e (M + 1)
          - 2 * (m : R) * ((M : R) + 1) * p.e (M + 1 - m)) :=
      sum_reflect (fun x y => u y * ((x : R) * (y : R) * p.e (M + 1)
        - 2 * (y : R) * ((M : R) + 1) * p.e x)) M
    -- atoms
    have hXa : ∑ m ∈ Icc 1 M, ((m : R) * ((M + 1 - m : ℕ) : R) * p.e (M + 1)
          - 2 * ((M + 1 - m : ℕ) : R) * ((M : R) + 1) * p.e m)
        = p.e (M + 1) * ∑ m ∈ Icc 1 M, (m : R) * ((M : R) + 1 - m)
          - 2 * ((M : R) + 1) * ∑ m ∈ Icc 1 M, ((M : R) + 1 - m) * p.e m := by
      have : ∀ m ∈ Icc 1 M, ((m : R) * ((M + 1 - m : ℕ) : R) * p.e (M + 1)
          - 2 * ((M + 1 - m : ℕ) : R) * ((M : R) + 1) * p.e m)
          = p.e (M + 1) * ((m : R) * ((M : R) + 1 - m))
            + (-2 * ((M : R) + 1)) * (((M : R) + 1 - m) * p.e m) := by
        intro m hm; rw [hcast m hm]; ring
      rw [Finset.sum_congr rfl this]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    have hXb : ∑ m ∈ Icc 1 M, u m * ((m : R) * ((M + 1 - m : ℕ) : R) * p.e (M + 1)
          - 2 * ((M + 1 - m : ℕ) : R) * ((M : R) + 1) * p.e m)
        = p.e (M + 1) * (((M : R) + 1) * ∑ m ∈ Icc 1 M, (m : R) * u m
            - ∑ m ∈ Icc 1 M, (m : R) ^ 2 * u m)
          - 2 * ((M : R) + 1) * (((M : R) + 1) * ∑ m ∈ Icc 1 M, u m * p.e m
            - ∑ m ∈ Icc 1 M, (m : R) * u m * p.e m) := by
      have : ∀ m ∈ Icc 1 M, u m * ((m : R) * ((M + 1 - m : ℕ) : R) * p.e (M + 1)
          - 2 * ((M + 1 - m : ℕ) : R) * ((M : R) + 1) * p.e m)
          = (p.e (M + 1) * ((M : R) + 1)) * ((m : R) * u m) + (-p.e (M + 1)) * ((m : R) ^ 2 * u m)
            + (-2 * ((M : R) + 1) ^ 2) * (u m * p.e m)
            + (2 * ((M : R) + 1)) * ((m : R) * u m * p.e m) := by
        intro m hm; rw [hcast m hm]; ring
      rw [Finset.sum_congr rfl this]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    have hXc : ∑ m ∈ Icc 1 M, u m * (((M + 1 - m : ℕ) : R) * m * p.e (M + 1)
          - 2 * (m : R) * ((M : R) + 1) * p.e (M + 1 - m))
        = p.e (M + 1) * (((M : R) + 1) * ∑ m ∈ Icc 1 M, (m : R) * u m
            - ∑ m ∈ Icc 1 M, (m : R) ^ 2 * u m)
          - 2 * ((M : R) + 1) * ∑ m ∈ Icc 1 M, (m : R) * u m * p.e (M + 1 - m) := by
      have : ∀ m ∈ Icc 1 M, u m * (((M + 1 - m : ℕ) : R) * m * p.e (M + 1)
          - 2 * (m : R) * ((M : R) + 1) * p.e (M + 1 - m))
          = (p.e (M + 1) * ((M : R) + 1)) * ((m : R) * u m) + (-p.e (M + 1)) * ((m : R) ^ 2 * u m)
            + (-2 * ((M : R) + 1)) * ((m : R) * u m * p.e (M + 1 - m)) := by
        intro m hm; rw [hcast m hm]; ring
      rw [Finset.sum_congr rfl this]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    have hT1 : ∑ m ∈ Icc 1 M, u m * u (M + 1 - m) * ((m : R) * ((M + 1 - m : ℕ) : R)
          * p.e (m + (M + 1 - m))
          - 2 * ((M + 1 - m : ℕ) : R) * ((m : R) + ((M + 1 - m : ℕ) : R)) * p.e m)
        = u (M + 1) * (∑ m ∈ Icc 1 M, ((m : R) * ((M + 1 - m : ℕ) : R) * p.e (M + 1)
          - 2 * ((M + 1 - m : ℕ) : R) * ((M : R) + 1) * p.e m)
          + ∑ m ∈ Icc 1 M, u m * ((m : R) * ((M + 1 - m : ℕ) : R) * p.e (M + 1)
          - 2 * ((M + 1 - m : ℕ) : R) * ((M : R) + 1) * p.e m)
          + ∑ m ∈ Icc 1 M, u m * (((M + 1 - m : ℕ) : R) * m * p.e (M + 1)
          - 2 * (m : R) * ((M : R) + 1) * p.e (M + 1 - m))) := by
      have s1 : ∀ m ∈ Icc 1 M, u m * u (M + 1 - m) * ((m : R) * ((M + 1 - m : ℕ) : R)
          * p.e (m + (M + 1 - m))
          - 2 * ((M + 1 - m : ℕ) : R) * ((m : R) + ((M + 1 - m : ℕ) : R)) * p.e m)
          = u (M + 1) * ((m : R) * ((M + 1 - m : ℕ) : R) * p.e (M + 1)
          - 2 * ((M + 1 - m : ℕ) : R) * ((M : R) + 1) * p.e m)
          + u (M + 1) * (u m * ((m : R) * ((M + 1 - m : ℕ) : R) * p.e (M + 1)
          - 2 * ((M + 1 - m : ℕ) : R) * ((M : R) + 1) * p.e m))
          + u (M + 1) * (u (M + 1 - m) * ((m : R) * ((M + 1 - m : ℕ) : R) * p.e (M + 1)
          - 2 * ((M + 1 - m : ℕ) : R) * ((M : R) + 1) * p.e m)) := by
        intro m hm
        have hm' := hm
        rw [Finset.mem_Icc] at hm'
        have h1 := hu m (M + 1 - m) (by omega) (by omega)
        rw [show m + (M + 1 - m) = M + 1 by omega] at h1 ⊢
        rw [hcast m hm]
        linear_combination ((m : R) * ((M : R) + 1 - m) * p.e (M + 1)
          - 2 * ((M : R) + 1 - m) * ((M : R) + 1) * p.e m) * h1
      rw [Finset.sum_congr rfl s1]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hr]; ring
    have hT23 : ∑ m ∈ Icc 1 M, (u m * u (M + 1) * ((m : R) * ((M : R) + 1) * p.e (m + (M + 1))
          - 2 * ((M : R) + 1) * ((m : R) + ((M : R) + 1)) * p.e m)
          + u (M + 1) * u m * (((M : R) + 1) * m * p.e (M + 1 + m)
          - 2 * (m : R) * (((M : R) + 1) + m) * p.e (M + 1)))
        = u (M + 1) * (2 * ((M : R) + 1) * ∑ m ∈ Icc 1 M, (m : R) * u m * p.e (M + 1 + m)
          - 2 * ((M : R) + 1) * ∑ m ∈ Icc 1 M, (m : R) * u m * p.e m
          - 2 * ((M : R) + 1) ^ 2 * ∑ m ∈ Icc 1 M, u m * p.e m
          - 2 * p.e (M + 1) * (((M : R) + 1) * ∑ m ∈ Icc 1 M, (m : R) * u m
            + ∑ m ∈ Icc 1 M, (m : R) ^ 2 * u m)) := by
      have : ∀ m ∈ Icc 1 M, (u m * u (M + 1) * ((m : R) * ((M : R) + 1) * p.e (m + (M + 1))
          - 2 * ((M : R) + 1) * ((m : R) + ((M : R) + 1)) * p.e m)
          + u (M + 1) * u m * (((M : R) + 1) * m * p.e (M + 1 + m)
          - 2 * (m : R) * (((M : R) + 1) + m) * p.e (M + 1)))
          = (2 * u (M + 1) * ((M : R) + 1)) * ((m : R) * u m * p.e (M + 1 + m))
            + (-2 * u (M + 1) * ((M : R) + 1)) * ((m : R) * u m * p.e m)
            + (-2 * u (M + 1) * ((M : R) + 1) ^ 2) * (u m * p.e m)
            + (-2 * u (M + 1) * p.e (M + 1) * ((M : R) + 1)) * ((m : R) * u m)
            + (-2 * u (M + 1) * p.e (M + 1)) * ((m : R) ^ 2 * u m) := by
        intro m _
        rw [Nat.add_comm m (M + 1)]; ring
      rw [Finset.sum_congr rfl this]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    have hPe : p.e (M + 1) * ∑ m ∈ Icc 1 M, (m : R) * u m * p.e m
        = ∑ m ∈ Icc 1 M, (m : R) * u m * p.e (M + 1 + m)
          + ∑ m ∈ Icc 1 M, (m : R) * u m * p.e (M + 1 - m) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mem_Icc] at hm
      have := e_mul_e p (show m ≤ M + 1 by omega)
      linear_combination ((m : R) * u m) * this
    have hesq : p.e (M + 1) * p.e (M + 1) = p.e (M + 1 + (M + 1)) + 2 := by
      have := e_mul_e p (le_refl (M + 1))
      rw [Nat.sub_self, e_zero] at this
      exact this
    have hc1e := c1_e p M
    push_cast at hc1e
    have hQ := sum_Q (R := R) M
    have hK : ∑ k ∈ Icc 1 M, ((k : R) ^ 3 - k + 24 * k * (∑ m ∈ Icc 1 M, (m : R) * u m
          + ((M : R) + 1) * u (M + 1))) * u k * p.e k
        = ∑ k ∈ Icc 1 M, ((k : R) ^ 3 - k + 24 * k * ∑ m ∈ Icc 1 M, (m : R) * u m) * u k * p.e k
          + 24 * ((M : R) + 1) * u (M + 1) * ∑ k ∈ Icc 1 M, (k : R) * u k * p.e k := by
      have hmul : (24 * ((M : R) + 1) * u (M + 1)) * ∑ k ∈ Icc 1 M, (k : R) * u k * p.e k
          = ∑ k ∈ Icc 1 M, (24 * ((M : R) + 1) * u (M + 1)) * ((k : R) * u k * p.e k) :=
        Finset.mul_sum _ _ _
      rw [hmul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    simp only [Finset.sum_Icc_succ_top (show 1 ≤ M + 1 by omega)]
    rw [corner_succ]
    push_cast
    rw [hK]
    linear_combination ih + (12 * ((M : R) + 1) * u (M + 1)) * hc1e
      + (12 * ((M : R) + 1) * u (M + 1)) * hPe + (6 * ((M : R) + 1) ^ 2 * u (M + 1) ^ 2) * hesq
      + 6 * hT1 - 6 * hT23 + (u (M + 1) * p.e (M + 1)) * hQ
      + (6 * u (M + 1)) * hXa + (6 * u (M + 1)) * hXb + (6 * u (M + 1)) * hXc

end

end HT.UN

#print axioms HT.UN.F1
#print axioms HT.UN.F2
