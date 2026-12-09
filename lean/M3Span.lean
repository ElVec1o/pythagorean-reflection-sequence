/-
M3Span.lean  --  Mathlib-free (Lean core v4.13.0).  Imports M3Defs.

paper2b app:M3prime, Lemma M3:lem:span ("span; clamp analysis"), and the definition of the
left and right chains before Lemma M3:lem:bij.

  k_- = min(0, k),  k_+ = max(0, k),
  left chain   c^L_i = d_{k_- - i},   right chain  c^R_i = d_{k_+ - 1 + i}   (i ≥ 1),
  ℓ = N(c^L), r = N(c^R), where N(c) = max{i ≥ 1 : c_i ≠ 0} (0 for the zero chain).

Proved (`span`): A = k_- - ℓ and B = k_+ - 1 + r, for every element, with ℓ, r the chain
lengths (`IsChainLen`, which determines the length uniquely: `chainLen_unique`).

Item (iii) of the lemma, in its CORRECT form (`junction_open`):
  k_- ∈ (A, B+1)  ⟺  ℓ > 0 ∧ (k_- < k_+ ∨ r > 0),
  k_+ ∈ (A, B+1)  ⟺  r > 0 ∧ (k_- < k_+ ∨ ℓ > 0).
ERRATUM.  The printed (iii) says "k_- lies in (A,B+1) iff ℓ > 0 or k < 0, i.e. k_- < k_+".
That is false: for k < 0 and ℓ = 0 one has A = k_- (`span`), so site k_- = A is the left end
of the site range, not inside the open interval (`printed_iii_false` gives an explicit
element).  The appendix's sector computations use the correct condition ("site k lies in
(A,B+1) iff ℓ > 0" for k < 0; "iff r > 0" for the far site when k > 0), so the theorem is
unaffected.
-/
import M3Defs

namespace M3
namespace Elt
variable (g : Elt)

/-- k_- = min(0, k) -/
def km : Int := min 0 g.k
/-- k_+ = max(0, k) -/
def kp : Int := max 0 g.k

/-- left chain c^L_i = d_{k_- - i} -/
def cL (i : Nat) : Int := g.d (g.km - i)
/-- right chain c^R_i = d_{k_+ - 1 + i} -/
def cR (i : Nat) : Int := g.d (g.kp - 1 + i)

end Elt

/-- `N(c) = l`: the chain c (indices i ≥ 1) vanishes beyond l and, if l ≥ 1, c_l ≠ 0. -/
def IsChainLen (c : Nat → Int) (l : Nat) : Prop :=
  (∀ i, l < i → c i = 0) ∧ (l = 0 ∨ c l ≠ 0)

theorem chainLen_unique {c : Nat → Int} {l l' : Nat} (h : IsChainLen c l)
    (h' : IsChainLen c l') : l = l' := by
  rcases Nat.lt_trichotomy l l' with hlt | heq | hgt
  · rcases h'.2 with h0 | h0
    · omega
    · exact absurd (h.1 l' hlt) h0
  · exact heq
  · rcases h.2 with h0 | h0
    · omega
    · exact absurd (h'.1 l hgt) h0

namespace Elt
variable (g : Elt)

/-- the travel indicator vanishes off [k_-, k_+) -/
theorem f_zero_off {j : Int} (h : j < g.km ∨ g.kp ≤ j) : g.f j = 0 := by
  have := trav_cases g.k j; simp only [f, km, kp] at *; omega

theorem f_ne_zero_on {j : Int} (h1 : g.km ≤ j) (h2 : j < g.kp) : g.f j ≠ 0 := by
  have := trav_cases g.k j; simp only [f, km, kp] at *; omega

theorem A_le_km : g.A ≤ g.km := by
  have hA := g.A_spec
  by_cases hk : g.k < 0
  · have : g.occ g.k := Or.inr (g.f_ne_zero_on (by simp [km]; omega) (by simp [kp]; omega))
    have := hA.2.1 _ this; simp [km]; omega
  · simp [km]; omega

theorem kp_le_B : g.kp - 1 ≤ g.B := by
  have hB := g.B_spec
  by_cases hk : 0 < g.k
  · have : g.occ (g.k - 1) := Or.inr (g.f_ne_zero_on (by simp [km]; omega) (by simp [kp]; omega))
    have := hB.2.1 _ this; simp [kp]; omega
  · simp [kp]; omega

/-- left chain length ℓ -/
def ell : Nat := (g.km - g.A).toNat
/-- right chain length r -/
def r : Nat := (g.B - g.kp + 1).toNat

/-- **M3:lem:span.**  A = k_- - ℓ, B = k_+ - 1 + r, and ℓ, r are the lengths of the left and
right chains. -/
theorem span :
    g.A = g.km - g.ell ∧ g.B = g.kp - 1 + g.r ∧
    IsChainLen g.cL g.ell ∧ IsChainLen g.cR g.r := by
  have h1 := g.A_le_km
  have h2 := g.kp_le_B
  have hA := g.A_spec
  have hB := g.B_spec
  refine ⟨by simp [ell]; omega, by simp [r]; omega, ⟨fun i hi => ?_, ?_⟩, ⟨fun i hi => ?_, ?_⟩⟩
  · -- beyond ℓ the left chain vanishes
    simp only [cL]
    by_cases hz : g.d (g.km - i) = 0
    · exact hz
    · have := hA.2.1 _ (Or.inl hz); simp [ell] at hi; omega
  · by_cases hl : g.ell = 0
    · exact Or.inl hl
    · right
      simp only [cL]
      have he : g.km - (g.ell : Int) = g.A := by simp [ell]; omega
      rw [he]
      have hlt : g.A < g.km := by simp [ell] at hl; omega
      have hocc := hA.2.2 (by simp [km] at hlt; omega)
      have hf := g.f_zero_off (Or.inl hlt)
      rcases hocc with h | h
      · exact h
      · exact absurd hf h
  · simp only [cR]
    by_cases hz : g.d (g.kp - 1 + i) = 0
    · exact hz
    · have := hB.2.1 _ (Or.inl hz); simp [r] at hi; omega
  · by_cases hl : g.r = 0
    · exact Or.inl hl
    · right
      simp only [cR]
      have he : g.kp - 1 + (g.r : Int) = g.B := by simp [r]; omega
      rw [he]
      have hlt : g.kp ≤ g.B := by simp [r] at hl; omega
      have hocc := hB.2.2 (by simp [kp] at hlt; omega)
      have hf := g.f_zero_off (Or.inr hlt)
      rcases hocc with h | h
      · exact h
      · exact absurd hf h

theorem A_eq : g.A = g.km - g.ell := g.span.1
theorem B_eq : g.B = g.kp - 1 + g.r := g.span.2.1

/-- **M3:lem:span (iii), corrected.**  Membership of the junction sites in the open
interval (A, B+1), where cuts are counted. -/
theorem junction_open :
    ((g.A < g.km ∧ g.km < g.B + 1) ↔ (0 < g.ell ∧ (g.km < g.kp ∨ 0 < g.r))) ∧
    ((g.A < g.kp ∧ g.kp < g.B + 1) ↔ (0 < g.r ∧ (g.km < g.kp ∨ 0 < g.ell))) := by
  have := g.A_eq; have := g.B_eq
  have : g.km ≤ g.kp := by simp [km, kp]; omega
  constructor <;> constructor <;> intro h <;> omega

/-- k ≠ 0 ⇔ k_- < k_+ -/
theorem km_lt_kp_iff : g.km < g.kp ↔ g.k ≠ 0 := by simp [km, kp]; omega

end Elt

/-- The element with k = -1, d_{-1} = 1 and nothing else: ℓ = 0 and k < 0, yet the junction
site k_- = -1 is NOT in the open interval (A, B+1), because A = -1.  This refutes item (iii)
of M3:lem:span as printed. -/
def eIII : Elt where
  k := -1
  eps := 1
  delta := false
  d := fun j => if j = -1 then 1 else 0
  N := 1
  heps := Or.inl rfl
  hpar := by
    intro j; simp only [trav]
    by_cases h : j = -1
    · subst h; decide
    · simp only [h, if_false]
      rw [if_neg (by omega), if_neg (by omega)]; decide
  hsupp := by
    intro j h
    by_cases hj : j = -1
    · subst hj; omega
    · exact absurd (by simp [hj]) h
  hk := by omega

theorem printed_iii_false :
    eIII.k < 0 ∧ eIII.ell = 0 ∧ ¬ (eIII.A < eIII.km ∧ eIII.km < eIII.B + 1) := by decide

end M3
