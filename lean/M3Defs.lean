/-
M3Defs.lean  --  Mathlib-free (Lean core v4.13.0).  No imports.

Target T1 (2026-12-09): Lean for the block assembly (M3') of the transfer model (M),
paper2b Appendix app:M3prime, Theorem thm:M3prime.  This file holds only DEFINITIONS and
their specification lemmas: a line-by-line Mathlib-free transcription of the objects the
appendix is about.

Sources transcribed (all in lean/with_mathlib, which imports Mathlib and is NOT imported here):
  * `travel`                     MarkedSite.lean        (f^(k)_j, the travel indicator)
  * `vArr vD vL vR alphaAt betaAt PhiAt siteCost cut mu`   Realisation.lean (PathData)
  * `occTrue ATrue BTrue lRTrue ShieldFires cTrue`         CorrectedSpan.lean
  * the element type: `EltBridge.Elt` = (kstar, eps, delta, d) with parity and finite
    support; paper2b lem:classes identifies its SameElt-classes with the set G of tuples.

Differences of representation, none of content:
  * finite support is witnessed by a window bound `N` (|j| > N ⇒ d j = 0, |k| ≤ N) instead
    of a Finset `supp`; `lRTrue`, `cTrue` do not depend on it (they depend on A, B only, and
    A, B are characterised intrinsically by `A_spec`/`A_unique`, `B_spec`/`B_unique`).
  * `ATrue = min 0 (min occ)` (0 if occ = ∅) is computed by a scan of [-N, 0]; `A_spec` +
    `A_unique` say that the scan returns exactly min(0, min occ).  Same for
    `BTrue = max (-1) (max occ)` (-1 if occ = ∅).
  * Finset sums over Icc/Ioo are `nsum f a n = Σ_{i<n} f (a+i)`.
  * `cut`, `occ` are Props with decidability instances; `SF` (ShieldFires) is a Prop.

Sanity values (`decide`, kernel-checked): identity: lRTrue = 0, cTrue = 0; gBad (k = 0,
d 1 = 2): lRTrue = 8, cTrue = 1 -- the values proved for the with_mathlib definitions in
CorrectedSpan.lean (`lRTrue_one`, `cTrue_one`, `lRTrue_gBad`, `cTrue_gBad`).
-/
namespace M3

/-! ## finite sums over integer windows -/

/-- `nsum f a n = f a + f (a+1) + … + f (a+n-1)` -/
def nsum (f : Int → Nat) (a : Int) : Nat → Nat
  | 0 => 0
  | n + 1 => nsum f a n + f (a + n)

theorem nsum_zero (f : Int → Nat) (a : Int) : nsum f a 0 = 0 := rfl
theorem nsum_succ (f : Int → Nat) (a : Int) (n : Nat) :
    nsum f a (n + 1) = nsum f a n + f (a + n) := rfl

/-! ## the travel indicator (MarkedSite.travel) -/

/-- f^(k)_j : +1 on 0 ≤ j < k, -1 on k ≤ j < 0, 0 otherwise. -/
def trav (k j : Int) : Int :=
  if 0 ≤ j ∧ j < k then 1 else if k ≤ j ∧ j < 0 then -1 else 0

theorem trav_cases (k j : Int) :
    (0 ≤ j ∧ j < k ∧ trav k j = 1) ∨ (k ≤ j ∧ j < 0 ∧ trav k j = -1) ∨
    (¬ (0 ≤ j ∧ j < k) ∧ ¬ (k ≤ j ∧ j < 0) ∧ trav k j = 0) := by
  unfold trav
  by_cases h1 : 0 ≤ j ∧ j < k
  · exact Or.inl ⟨h1.1, h1.2, by simp [h1]⟩
  · by_cases h2 : k ≤ j ∧ j < 0
    · exact Or.inr (Or.inl ⟨h2.1, h2.2, by simp [h1, h2]⟩)
    · right; right; simp [h1, h2]

/-! ## elements (EltBridge.Elt, up to the Finset `supp`) -/

/-- An element of G: marker data (k, ε, δ) and a finitely supported deposit function d with
d_j ≡ f^(k)_j (mod 2).  `N` is a support window. -/
structure Elt where
  k : Int
  eps : Int
  delta : Bool
  d : Int → Int
  N : Nat
  heps : eps = 1 ∨ eps = -1
  hpar : ∀ j, (d j - trav k j) % 2 = 0
  hsupp : ∀ j, d j ≠ 0 → -(N : Int) ≤ j ∧ j ≤ N
  hk : -(N : Int) ≤ k ∧ k ≤ N

namespace Elt
variable (g : Elt)

/-- travel indicator of `g` (`PathData.f`) -/
def f (j : Int) : Int := trav g.k j

/-- virtual arrival at site 0 (`vArr`) -/
def vArr (s : Int) : Int := if s = 0 then 1 else 0
/-- virtual departure at site k (`PathData.vD`) -/
def vD (s : Int) : Int := if s = g.k then 1 else 0
def vL (s : Int) : Int := if g.delta then 0 else g.vD s
def vR (s : Int) : Int := if g.delta then g.vD s else 0

/-- `PathData.alphaAt` -/
def alpha (s : Int) : Int := g.d (s - 1) - vArr s + g.eps * g.vL s
/-- `PathData.betaAt` -/
def beta (s : Int) : Int := g.d s - g.eps * g.vR s
/-- `PathData.PhiAt` -/
def Phi (s : Int) : Int := g.f (s - 1) + vArr s - g.vL s

/-- `PathData.siteCost` = max(|α_s|, |β_s|) -/
def site (s : Int) : Nat := max (g.alpha s).natAbs (g.beta s).natAbs

/-- `PathData.cut` -/
def cut (s : Int) : Prop := g.alpha s = 0 ∧ g.beta s = 0 ∧ g.Phi s = 0

instance (s : Int) : Decidable (g.cut s) := by unfold cut; infer_instance

/-- `PathData.mu`: edge cost, 2 on an empty edge, else max(|d_j|, |f_j|) -/
def mu (j : Int) : Nat :=
  if g.d j = 0 ∧ g.f j = 0 then 2 else max (g.d j).natAbs (g.f j).natAbs

/-- `occTrue` membership: edge j carries a deposit or a travel step -/
def occ (j : Int) : Prop := g.d j ≠ 0 ∨ g.f j ≠ 0

instance (j : Int) : Decidable (g.occ j) := by unfold occ; infer_instance

/-! ### scans (used to compute min(0, min occ) and max(-1, max occ)) -/

/-- first `j ∈ [a, a+n)` with `p j` -/
def scanUp (p : Int → Prop) [DecidablePred p] (a : Int) : Nat → Option Int
  | 0 => none
  | n + 1 => match scanUp p a n with
    | some j => some j
    | none => if p (a + n) then some (a + n) else none

/-- first `j` in `b, b-1, …, b-n+1` with `p j` -/
def scanDown (p : Int → Prop) [DecidablePred p] (b : Int) : Nat → Option Int
  | 0 => none
  | n + 1 => match scanDown p b n with
    | some j => some j
    | none => if p (b - n) then some (b - n) else none

theorem scanUp_some (p : Int → Prop) [DecidablePred p] (a : Int) (n : Nat) (j : Int)
    (hs : scanUp p a n = some j) : scanUp p a (n + 1) = some j := by
  simp only [scanUp, hs]
theorem scanUp_none_pos (p : Int → Prop) [DecidablePred p] (a : Int) (n : Nat)
    (hs : scanUp p a n = none) (hp : p (a + n)) : scanUp p a (n + 1) = some (a + n) := by
  simp only [scanUp, hs]; simp [hp]
theorem scanUp_none_neg (p : Int → Prop) [DecidablePred p] (a : Int) (n : Nat)
    (hs : scanUp p a n = none) (hp : ¬ p (a + n)) : scanUp p a (n + 1) = none := by
  simp only [scanUp, hs]; simp [hp]
theorem scanDown_some (p : Int → Prop) [DecidablePred p] (b : Int) (n : Nat) (j : Int)
    (hs : scanDown p b n = some j) : scanDown p b (n + 1) = some j := by
  simp only [scanDown, hs]
theorem scanDown_none_pos (p : Int → Prop) [DecidablePred p] (b : Int) (n : Nat)
    (hs : scanDown p b n = none) (hp : p (b - n)) : scanDown p b (n + 1) = some (b - n) := by
  simp only [scanDown, hs]; simp [hp]
theorem scanDown_none_neg (p : Int → Prop) [DecidablePred p] (b : Int) (n : Nat)
    (hs : scanDown p b n = none) (hp : ¬ p (b - n)) : scanDown p b (n + 1) = none := by
  simp only [scanDown, hs]; simp [hp]

theorem scanUp_spec (p : Int → Prop) [DecidablePred p] (a : Int) : ∀ n,
    (∀ j, scanUp p a n = some j → a ≤ j ∧ j < a + n ∧ p j ∧ ∀ i, a ≤ i → i < j → ¬ p i) ∧
    (scanUp p a n = none → ∀ i, a ≤ i → i < a + n → ¬ p i)
  | 0 => by
    refine ⟨fun j h => by simp [scanUp] at h, fun _ i h1 h2 => ?_⟩
    exfalso; simp at h2; omega
  | n + 1 => by
    have ih := scanUp_spec p a n
    cases hs : scanUp p a n with
    | some j0 =>
      have := ih.1 j0 hs
      rw [scanUp_some p a n j0 hs]
      refine ⟨fun j h => ?_, fun h => by simp at h⟩
      simp at h; subst h
      exact ⟨this.1, by omega, this.2.2.1, this.2.2.2⟩
    | none =>
      have hn := ih.2 hs
      by_cases hp : p (a + n)
      · rw [scanUp_none_pos p a n hs hp]
        refine ⟨fun j h => ?_, fun h => by simp at h⟩
        simp at h; subst h
        exact ⟨by omega, by omega, hp, fun i h1 h2 => hn i h1 (by omega)⟩
      · rw [scanUp_none_neg p a n hs hp]
        refine ⟨fun j h => by simp at h, fun _ i h1 h2 => ?_⟩
        by_cases hi : i = a + n
        · subst hi; exact hp
        · exact hn i h1 (by omega)

theorem scanDown_spec (p : Int → Prop) [DecidablePred p] (b : Int) : ∀ n,
    (∀ j, scanDown p b n = some j → j ≤ b ∧ b - n < j ∧ p j ∧ ∀ i, i ≤ b → j < i → ¬ p i) ∧
    (scanDown p b n = none → ∀ i, i ≤ b → b - n < i → ¬ p i)
  | 0 => by
    refine ⟨fun j h => by simp [scanDown] at h, fun _ i h1 h2 => ?_⟩
    exfalso; simp at h2; omega
  | n + 1 => by
    have ih := scanDown_spec p b n
    cases hs : scanDown p b n with
    | some j0 =>
      have := ih.1 j0 hs
      rw [scanDown_some p b n j0 hs]
      refine ⟨fun j h => ?_, fun h => by simp at h⟩
      simp at h; subst h
      exact ⟨this.1, by omega, this.2.2.1, this.2.2.2⟩
    | none =>
      have hn := ih.2 hs
      by_cases hp : p (b - n)
      · rw [scanDown_none_pos p b n hs hp]
        refine ⟨fun j h => ?_, fun h => by simp at h⟩
        simp at h; subst h
        exact ⟨by omega, by omega, hp, fun i h1 h2 => hn i h1 (by omega)⟩
      · rw [scanDown_none_neg p b n hs hp]
        refine ⟨fun j h => by simp at h, fun _ i h1 h2 => ?_⟩
        by_cases hi : i = b - n
        · subst hi; exact hp
        · exact hn i h1 (by omega)

/-- `ATrue` = min(0, min occ), 0 if occ = ∅ -/
def A : Int := (scanUp g.occ (-(g.N : Int)) (g.N + 1)).getD 0
/-- `BTrue` = max(-1, max occ), -1 if occ = ∅ -/
def B : Int := (scanDown g.occ (g.N : Int) (g.N + 2)).getD (-1)

/-- occupied edges lie in the window [-N, N] -/
theorem occ_window {j : Int} (h : g.occ j) : -(g.N : Int) ≤ j ∧ j ≤ g.N := by
  rcases h with h | h
  · exact g.hsupp j h
  · have := g.hk; have := trav_cases g.k j; simp only [f] at h; omega

/-- `A` is min(0, min occ): it is ≤ 0, below every occupied edge, and occupied if < 0. -/
theorem A_spec : g.A ≤ 0 ∧ (∀ j, g.occ j → g.A ≤ j) ∧ (g.A < 0 → g.occ g.A) := by
  have hs := scanUp_spec g.occ (-(g.N : Int)) (g.N + 1)
  unfold A
  cases h : scanUp g.occ (-(g.N : Int)) (g.N + 1) with
  | some j0 =>
    have := hs.1 j0 h
    simp only [Option.getD]
    refine ⟨by omega, fun j hj => ?_, fun _ => this.2.2.1⟩
    have hw := g.occ_window hj
    by_cases hlt : j < j0
    · exact absurd hj (this.2.2.2 j hw.1 hlt)
    · omega
  | none =>
    have hn := hs.2 h
    simp only [Option.getD]
    refine ⟨by omega, fun j hj => ?_, fun h => by omega⟩
    have hw := g.occ_window hj
    by_cases hj0 : j ≤ 0
    · exact absurd hj (hn j hw.1 (by push_cast; omega))
    · omega

/-- the specification of min(0, min occ) determines it -/
theorem A_unique (a : Int) (h1 : a ≤ 0) (h2 : ∀ j, g.occ j → a ≤ j) (h3 : a < 0 → g.occ a) :
    a = g.A := by
  have hA := g.A_spec
  by_cases hlt : a < g.A
  · have := h3 (by omega); have := hA.2.1 a this; omega
  · by_cases hgt : g.A < a
    · have := hA.2.2 (by omega); have := h2 _ this; omega
    · omega

/-- `B` is max(-1, max occ). -/
theorem B_spec : -1 ≤ g.B ∧ (∀ j, g.occ j → j ≤ g.B) ∧ (-1 < g.B → g.occ g.B) := by
  have hs := scanDown_spec g.occ (g.N : Int) (g.N + 2)
  unfold B
  cases h : scanDown g.occ (g.N : Int) (g.N + 2) with
  | some j0 =>
    have := hs.1 j0 h
    simp only [Option.getD]
    refine ⟨by push_cast at this; omega, fun j hj => ?_, fun _ => this.2.2.1⟩
    have hw := g.occ_window hj
    by_cases hlt : j0 < j
    · exact absurd hj (this.2.2.2 j hw.2 hlt)
    · omega
  | none =>
    have hn := hs.2 h
    simp only [Option.getD]
    refine ⟨by omega, fun j hj => ?_, fun h => by omega⟩
    have hw := g.occ_window hj
    by_cases hj0 : -1 ≤ j
    · exact absurd hj (hn j hw.2 (by push_cast; omega))
    · omega

theorem B_unique (b : Int) (h1 : -1 ≤ b) (h2 : ∀ j, g.occ j → j ≤ b) (h3 : -1 < b → g.occ b) :
    b = g.B := by
  have hB := g.B_spec
  by_cases hlt : b < g.B
  · have := hB.2.2 (by omega); have := h2 _ this; omega
  · by_cases hgt : g.B < b
    · have := h3 (by omega); have := hB.2.1 b this; omega
    · omega

/-- `lRTrue`: edge costs over [A, B] plus site costs over [A, B+1]. -/
def lRTrue : Nat :=
  nsum g.mu g.A (g.B - g.A + 1).toNat + nsum g.site g.A (g.B - g.A + 2).toNat

/-- `ShieldFires` -/
def SF : Prop :=
  g.k = 0 ∧ g.delta = false ∧ (∀ j, j < 0 → g.d j = 0) ∧ (∃ j, 0 ≤ j ∧ g.d j ≠ 0)

/-- decidable form of `SF`, using the support window -/
def SFb : Prop :=
  g.k = 0 ∧ g.delta = false ∧ scanUp (fun j => g.d j ≠ 0) (-(g.N : Int)) g.N = none ∧
    scanUp (fun j => g.d j ≠ 0) 0 (g.N + 1) ≠ none

instance : Decidable g.SFb := by unfold SFb; infer_instance

theorem SFb_iff : g.SFb ↔ g.SF := by
  have h1 := scanUp_spec (fun j => g.d j ≠ 0) (-(g.N : Int)) g.N
  have h2 := scanUp_spec (fun j => g.d j ≠ 0) 0 (g.N + 1)
  unfold SFb SF
  constructor
  · rintro ⟨hk, hd, hn, hp⟩
    refine ⟨hk, hd, fun j hj => ?_, ?_⟩
    · by_cases hz : g.d j = 0
      · exact hz
      · have hw := g.hsupp j hz
        exact absurd hz (h1.2 hn j hw.1 (by omega))
    · cases hs : scanUp (fun j => g.d j ≠ 0) 0 (g.N + 1) with
      | none => exact absurd hs hp
      | some j0 => have := h1; exact ⟨j0, (h2.1 j0 hs).1, (h2.1 j0 hs).2.2.1⟩
  · rintro ⟨hk, hd, hn, ⟨j, hj0, hj⟩⟩
    refine ⟨hk, hd, ?_, ?_⟩
    · cases hs : scanUp (fun j => g.d j ≠ 0) (-(g.N : Int)) g.N with
      | none => rfl
      | some j0 =>
        have := (h1.1 j0 hs)
        exact absurd (hn j0 (by omega)) this.2.2.1
    · intro hs
      have hw := g.hsupp j hj
      exact h2.2 hs j hj0 (by push_cast; omega) hj

/-- `cTrue`: cut sites in the open interval (A, B+1), plus the boundary shield at a cut
site 0. -/
def cTrue : Nat :=
  nsum (fun s => if g.cut s then 1 else 0) (g.A + 1) (g.B - g.A).toNat +
    (if g.SFb ∧ g.cut 0 then 1 else 0)

end Elt

/-! ## sanity values (kernel `decide`) -/

/-- the identity element (`EltBridge.Elt.one`) -/
def one : Elt where
  k := 0
  eps := 1
  delta := false
  d := fun _ => 0
  N := 0
  heps := Or.inl rfl
  hpar := by intro j; simp [trav]; omega
  hsupp := by intro j h; exact absurd rfl h
  hk := by omega

/-- `TrueLengthUpper.gBad`: k = 0, ε = 1, δ = 0, d 1 = 2 -/
def gBad : Elt where
  k := 0
  eps := 1
  delta := false
  d := fun j => if j = 1 then 2 else 0
  N := 1
  heps := Or.inl rfl
  hpar := by intro j; simp only [trav]; split <;> split <;> omega
  hsupp := by
    intro j h
    by_cases hj : j = 1
    · subst hj; omega
    · exact absurd (by simp [hj]) h
  hk := by omega

theorem lRTrue_one : one.lRTrue = 0 := by decide
theorem cTrue_one : one.cTrue = 0 := by decide
theorem lRTrue_gBad : gBad.lRTrue = 8 := by decide
theorem cTrue_gBad : gBad.cTrue = 1 := by decide

end M3
