/-
M3ChainRec.lean  --  Mathlib-free (Lean core v4.13.0).  Imports M3Chain.
[M3Port copy, v4.30.0 core: proof repairs only; statements unchanged.]

paper2b app:M3prime, Lemma M3:lem:bulk: the combinatorial (per-chain) content of the
first-step decomposition behind eq:app-bulk, and the sign symmetry.

For a chain c (indices ≥ 1) write c^{(m)}_i = c_{i+m} for the chain with its first m entries
removed.  With ℓ = `omegaL`, γ = `gammaC` (the printed chain weights):

  `step`     length N+1:  ℓ(c) = (|c_1| + 2[c_1=0]) + max(|c_1|,|c_2|) + ℓ(c^{(1)}),
                          γ(c) = [c_1 = c_2 = 0] + γ(c^{(1)}),  and c^{(1)} has length N;
  `single`   length 1, |c_1| = 2b:            ℓ = 4b,  γ = 0           (weight q^{2b});
  `next_dep` |c_1| = 2b, c_2 = ±2a ≠ 0:       ℓ = 2b + 2max(a,b) + ℓ(c^{(1)}), γ = γ(c^{(1)});
  `gap_run`  c_1..c_L = 0 (L ≥ 1), |c_{L+1}| = 2a ≠ 0:
                                          ℓ = 2L + 2a + ℓ(c^{(L)}),  γ = (L-1) + γ(c^{(L)});
  `neg`      ℓ(-c) = ℓ(c), γ(-c) = γ(c).

Summed over chains, `single` + `next_dep` + (`step` then `gap_run`) are the three bullets of the
proof of lem:bulk (the q^{2b}, q^{max(a,b)}, and q^b·g·q^a terms of eq:app-bulk), and
`gap_run` with c_1 = 0 is the kind-Z sum g·S.  The passage from these per-chain identities to
the series identity Σ ω(c) = P_b (summation over chains + uniqueness of the fixed point,
lem:conv(b)) is NOT formalised here.
-/
import M3Chain

namespace M3

/-- c^{(m)}: drop the first m entries -/
def shiftC (c : Nat → Int) (m : Nat) : Nat → Int := fun i => c (i + m)

theorem csum_peel (h : Nat → Nat) : ∀ N, csum h (N + 1) = h 1 + csum (fun i => h (i + 1)) N
  | 0 => by simp [csum]
  | N + 1 => by
    rw [csum_succ, csum_peel h N, csum_succ]; omega

theorem chainLen_shift {c : Nat → Int} {N : Nat} (h : IsChainLen c (N + 1)) :
    IsChainLen (shiftC c 1) N := by
  refine ⟨fun i hi => h.1 (i + 1) (by omega), ?_⟩
  by_cases hN : N = 0
  · exact Or.inl hN
  · right; have := h.2; simp only [shiftC]
    rcases this with h0 | h0
    · omega
    · exact h0

theorem step {c : Nat → Int} {N : Nat} (h : IsChainLen c (N + 1)) :
    omegaL c (N + 1) = eW (c 1) + max (c 1).natAbs (c 2).natAbs + omegaL (shiftC c 1) N ∧
    gammaC c (N + 1) = (if c 1 = 0 ∧ c 2 = 0 then 1 else 0) + gammaC (shiftC c 1) N := by
  have hs := chainLen_shift h
  rw [← (block_eq h).1, ← (block_eq h).2, ← (block_eq hs).1, ← (block_eq hs).2]
  unfold blockW blockC
  rw [csum_peel, csum_peel]
  simp [shiftC]
  all_goals rfl

theorem single {c : Nat → Int} {b : Nat} (h : IsChainLen c 1) (hb : (c 1).natAbs = 2 * b)
    (hb0 : 0 < b) : omegaL c 1 = 4 * b ∧ gammaC c 1 = 0 := by
  have h2 : c 2 = 0 := h.1 2 (by omega)
  have hc1 : c 1 ≠ 0 := by intro h'; rw [h'] at hb; simp at hb; omega
  simp [omegaL, gammaC, csum, eW, hc1, h2, hb]
  omega

theorem next_dep {c : Nat → Int} {N a b : Nat} (h : IsChainLen c (N + 1))
    (hb : (c 1).natAbs = 2 * b) (hb0 : 0 < b) (ha : (c 2).natAbs = 2 * a) (ha0 : 0 < a) :
    omegaL c (N + 1) = 2 * b + 2 * max a b + omegaL (shiftC c 1) N ∧
    gammaC c (N + 1) = gammaC (shiftC c 1) N := by
  have hs := step h
  have hc1 : c 1 ≠ 0 := by intro h'; rw [h'] at hb; simp at hb; omega
  have hc2 : c 2 ≠ 0 := by intro h'; rw [h'] at ha; simp at ha; omega
  rw [hs.1, hs.2]
  simp only [eW, hc1, if_false, hb, ha, hc2, false_and]
  constructor
  · rw [Nat.max_comm]; omega
  · omega

/-- a run of L ≥ 1 empty edges followed by a deposit ±2a -/
theorem gap_run {c : Nat → Int} {a : Nat} : ∀ {L M : Nat}, 1 ≤ L →
    IsChainLen c (L + M) → (∀ i, 1 ≤ i → i ≤ L → c i = 0) →
    (c (L + 1)).natAbs = 2 * a → 0 < a →
    omegaL c (L + M) = 2 * L + 2 * a + omegaL (shiftC c L) M ∧
    gammaC c (L + M) = (L - 1) + gammaC (shiftC c L) M
  | 0, _, h1, _, _, _, _ => absurd h1 (by omega)
  | L + 1, M, _, h, hz, ha, ha0 => by
    have hca : c (L + 2) ≠ 0 := by intro h'; rw [h'] at ha; simp at ha; omega
    have h' : IsChainLen c ((L + M) + 1) := by rwa [show L + 1 + M = L + M + 1 by omega] at h
    have hs := step h'
    rw [show L + 1 + M = L + M + 1 by omega, hs.1, hs.2]
    have hc1 : c 1 = 0 := hz 1 (by omega) (by omega)
    simp only [eW, hc1, if_true, true_and]
    by_cases hL : L = 0
    · subst hL
      have hc2 : c 2 ≠ 0 := hca
      simp only [hc2, if_false, show (0 : Int).natAbs = 0 from rfl, Nat.zero_max]
      simp only [Nat.zero_add] at ha ⊢
      have e : shiftC c 1 = shiftC c (0 + 1) := rfl
      rw [ha]; constructor <;> omega
    · have hc2 : c 2 = 0 := hz 2 (by omega) (by omega)
      have hsh : IsChainLen (shiftC c 1) (L + M) := chainLen_shift h'
      have ih := @gap_run (shiftC c 1) a L M (by omega) hsh
        (fun i h1 h2 => by simp only [shiftC]; exact hz (i + 1) (by omega) (by omega))
        (by simp only [shiftC]; rw [show L + 1 + 1 = L + 2 by omega]; exact ha) ha0
      have e : shiftC (shiftC c 1) L = shiftC c (L + 1) := by
        funext i; simp only [shiftC]; congr 1
      rw [e] at ih
      rw [ih.1, ih.2, hc2]
      simp
      omega

theorem neg (c : Nat → Int) (N : Nat) :
    omegaL (fun i => -c i) N = omegaL c N ∧ gammaC (fun i => -c i) N = gammaC c N := by
  have e1 : ∀ x : Int, (-x).natAbs = x.natAbs := fun x => by omega
  have e2 : ∀ x : Int, eW (-x) = eW x := fun x => by
    simp only [eW]; by_cases hx : x = 0 <;> simp [hx] <;> omega
  constructor
  · unfold omegaL
    simp only [e1, e2]
  · unfold gammaC
    apply csum_congr
    intro i _ _
    dsimp only
    by_cases h : 2 ≤ i ∧ c (i - 1) = 0 ∧ c i = 0
    · rw [if_pos ⟨h.1, by omega, by omega⟩, if_pos h]
    · rw [if_neg (fun h' => h ⟨h'.1, by omega, by omega⟩), if_neg h]

end M3
