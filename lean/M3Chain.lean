/-
M3Chain.lean  --  Mathlib-free (Lean core v4.13.0).  Imports M3Span, M3Sums.

paper2b app:M3prime, \S app:chains: the weight of a chain.  A chain is c : ℕ → ℤ read at
indices i ≥ 1, of length N (`IsChainLen c N`).  Its weight is x^{ℓ(c)} y^{γ(c)} with,
literally as printed,
  ℓ(c) = Σ_{i=1}^{N} (|c_i| + 2[c_i = 0]) + Σ_{i=2}^{N} max(|c_{i-1}|, |c_i|) + |c_N|·[N ≥ 1]
  γ(c) = #{2 ≤ i ≤ N : c_{i-1} = c_i = 0}                          (`omegaL`, `gammaC`).
Proved (`block_eq`): for a chain of length N these equal the uniform "edge + following site"
sums
  Σ_{i=1}^{N} (|c_i| + 2[c_i = 0] + max(|c_i|, |c_{i+1}|)),   Σ_{i=1}^{N} [c_i = c_{i+1} = 0],
which is the form in which the chains appear inside lRTrue and cTrue (M3Split).
-/
import M3Span
import M3Sums

namespace M3

/-- edge weight off the travel range: |c| + 2[c = 0] -/
def eW (x : Int) : Nat := if x = 0 then 2 else x.natAbs

/-- ℓ(c), as printed in app:chains -/
def omegaL (c : Nat → Int) (N : Nat) : Nat :=
  csum (fun i => eW (c i)) N
    + csum (fun i => if 2 ≤ i then max (c (i - 1)).natAbs (c i).natAbs else 0) N
    + (if N = 0 then 0 else (c N).natAbs)

/-- γ(c), as printed in app:chains -/
def gammaC (c : Nat → Int) (N : Nat) : Nat :=
  csum (fun i => if 2 ≤ i ∧ c (i - 1) = 0 ∧ c i = 0 then 1 else 0) N

/-- uniform edge+site form of ℓ -/
def blockW (c : Nat → Int) (N : Nat) : Nat :=
  csum (fun i => eW (c i) + max (c i).natAbs (c (i + 1)).natAbs) N

/-- uniform form of γ -/
def blockC (c : Nat → Int) (N : Nat) : Nat :=
  csum (fun i => if c i = 0 ∧ c (i + 1) = 0 then 1 else 0) N

theorem block_eq {c : Nat → Int} {N : Nat} (h : IsChainLen c N) :
    blockW c N = omegaL c N ∧ blockC c N = gammaC c N := by
  have hz : c (N + 1) = 0 := h.1 (N + 1) (by omega)
  constructor
  · unfold blockW omegaL
    rw [csum_add]
    have hs := csum_shift (fun a b => max (c a).natAbs (c b).natAbs) N
    simp only at hs
    rw [hs, csum_succ]
    simp only [show N + 1 - 1 = N from by omega, hz]
    by_cases hN : N = 0
    · subst hN; simp
    · simp only [show 2 ≤ N + 1 from by omega, if_true, hN, if_false]
      simp
      omega
  · unfold blockC gammaC
    have hs := csum_shift (fun a b => if c a = 0 ∧ c b = 0 then 1 else 0) N
    simp only at hs
    rw [hs, csum_succ]
    have hlast : (if 2 ≤ N + 1 then (if c (N + 1 - 1) = 0 ∧ c (N + 1) = 0 then 1 else 0) else 0) = 0 := by
      by_cases hN : N = 0
      · subst hN; simp
      · rcases h.2 with h2 | h2
        · omega
        · simp only [show N + 1 - 1 = N from by omega]
          simp [h2]
    rw [hlast, Nat.add_zero]
    apply csum_congr
    intro i _ _
    by_cases h2 : 2 ≤ i <;> simp [h2]

end M3
