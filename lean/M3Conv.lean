/-
M3Conv.lean  --  Mathlib-free (Lean core v4.13.0).  Imports M3Span, M3Sums.

paper2b app:M3prime, Lemma M3:lem:conv(a): for each n only finitely many g ∈ G have
lRTrue g = n, and for these cTrue g ≤ n + 1.  Proved as explicit bounds (`conv_a`): with
n = lRTrue g,
  * the span has at most n edges:            B - A + 1 ≤ n,
  * every deposit is bounded:                |d_j| ≤ n,
  * every deposit lies in the span:          d_j ≠ 0 → A ≤ j ≤ B, hence -n ≤ j ≤ n,
  * the marker is bounded:                   |k| ≤ n,
  * the cut count is bounded:                cTrue ≤ n + 1.
So (k, ε, δ, d) ranges over a finite box, and the left side of thm:M3prime is a well-defined
element of Z_{≥0}[y][[x]].
-/
import M3Span
import M3Sums

namespace M3

theorem nsum_ge_term (f : Int → Nat) (a : Int) : ∀ (n i : Nat), i < n → f (a + i) ≤ nsum f a n
  | 0, _, h => absurd h (by omega)
  | n + 1, i, h => by
    rw [nsum_succ]
    by_cases hi : i = n
    · subst hi; omega
    · have := nsum_ge_term f a n i (by omega); omega

theorem nsum_ge_len (f : Int → Nat) (a : Int) (hf : ∀ x, 1 ≤ f x) : ∀ n, n ≤ nsum f a n
  | 0 => by simp [nsum]
  | n + 1 => by rw [nsum_succ]; have := nsum_ge_len f a hf n; have := hf (a + n); omega

theorem nsum_le_len (f : Int → Nat) (a : Int) (hf : ∀ x, f x ≤ 1) : ∀ n, nsum f a n ≤ n
  | 0 => by simp [nsum]
  | n + 1 => by rw [nsum_succ]; have := nsum_le_len f a hf n; have := hf (a + n); omega

namespace Elt
variable (g : Elt)

theorem mu_pos (j : Int) : 1 ≤ g.mu j := by
  simp only [mu]; split
  · omega
  · rename_i h
    have : g.d j ≠ 0 ∨ g.f j ≠ 0 := by
      by_cases hd : g.d j = 0
      · exact Or.inr (fun hf => h ⟨hd, hf⟩)
      · exact Or.inl hd
    omega

theorem mu_ge_d (j : Int) : (g.d j).natAbs ≤ g.mu j := by
  simp only [mu]; split
  · rename_i h; rw [h.1]; omega
  · omega

theorem edgeSum_le : nsum g.mu g.A (g.B - g.A + 1).toNat ≤ g.lRTrue := by
  unfold lRTrue; omega

theorem conv_a :
    (g.B - g.A + 1) ≤ (g.lRTrue : Int) ∧
    (∀ j, (g.d j).natAbs ≤ g.lRTrue) ∧
    (∀ j, g.d j ≠ 0 → g.A ≤ j ∧ j ≤ g.B ∧ -(g.lRTrue : Int) ≤ j ∧ j ≤ g.lRTrue) ∧
    g.k.natAbs ≤ g.lRTrue ∧
    g.cTrue ≤ g.lRTrue + 1 := by
  have hA := g.A_spec; have hB := g.B_spec
  have hA0 := hA.1; have hB0 := hB.1
  have hlen := nsum_ge_len g.mu g.A g.mu_pos (g.B - g.A + 1).toNat
  have hE := g.edgeSum_le
  have h1 : (g.B - g.A + 1) ≤ (g.lRTrue : Int) := by omega
  have hin : ∀ j, g.d j ≠ 0 → g.A ≤ j ∧ j ≤ g.B := fun j h =>
    ⟨hA.2.1 j (Or.inl h), hB.2.1 j (Or.inl h)⟩
  refine ⟨h1, fun j => ?_, fun j h => ?_, ?_, ?_⟩
  · by_cases h : g.d j = 0
    · rw [h]; simp
    · have := hin j h
      have := nsum_ge_term g.mu g.A (g.B - g.A + 1).toNat (j - g.A).toNat (by omega)
      rw [show g.A + ((j - g.A).toNat : Int) = j by omega] at this
      have := g.mu_ge_d j
      omega
  · have := hin j h; exact ⟨this.1, this.2, by omega, by omega⟩
  · have h2 := g.A_le_km; have h3 := g.kp_le_B
    simp only [km, kp] at h2 h3
    omega
  · unfold cTrue
    have := nsum_le_len (fun s => if g.cut s then 1 else 0) (g.A + 1)
      (fun x => by dsimp only; split <;> omega) (g.B - g.A).toNat
    have : (if g.SFb ∧ g.cut 0 then 1 else 0) ≤ 1 := by split <;> omega
    omega

end Elt
end M3
