/-
GamLengthSb.lean  --  core Lean 4 (v4.13.0); imports `GamLengthH`.

gamma.tex, Proposition `prop:rational`, step "Length":
  for h ∈ Γ⁺ and ε ∈ {0,1},   |h ν^ε|_{S_b} = |h|_{S₀} + ε,   S_b = {a^{±1}, b^{±1}, ν},
with true word lengths on both sides (least length of a word).

Proof route: the function F(g) = E(g) + [s(g) = -1] is 1-Lipschitz along every letter of S_b
(`E` is 1-Lipschitz along `S₀` and `ν`-invariant; `ν` flips the indicator) and F(1) = 0; so every
S_b-word for g has length ≥ F(g).  Conversely an S₀-word of length E for h (from `GamLengthH`),
followed by ν if ε = 1.  (The paper's argument moves the letters ν to the right; the count of
letters ν ≡ ε mod 2 is replaced by the indicator in F.)  Combined with `GamLengthH.wordLengthH_eq`:
  `lengthB_pos` : |h|_{S_b} = |h|_{S₀}        (h.s = +1),
  `lengthB_neg` : |h ν|_{S_b} = |h|_{S₀} + 1   (h.s = +1),
  `lengthB_eq`  : |g|_{S_b} = E(g) + [s(g) = -1] for every g.
The sphere-level consequence σ_b = (1+z) σ_H is drawn in `GamCount`.
No `sorry`, no `native_decide`, no new axioms.
-/
import GamLengthH

namespace GamLengthSb

open GammaMetric GamModel GamLengthH
open Classical

/-- `S_b = S₀ ∪ {ν}` -/
inductive Sb
  | h (γ : S0)
  | nu

def actSb (g : G) : Sb → G
  | .h γ => actH g γ
  | .nu => actNu g

def evalB (w : List Sb) : G := w.foldl actSb one

/-- `F(g) = E(g) + [s = -1]` -/
noncomputable def F (g : G) : Nat := E g + (if g.s then 0 else 1)

theorem F_act_le (g : G) (γ : Sb) : F (actSb g γ) ≤ F g + 1 := by
  cases γ with
  | h γ =>
    have h1 := E_actH_le g γ
    have hs : (actH g γ).s = g.s := by
      cases γ <;> first | rfl | (show (!!g.s) = g.s; cases g.s <;> rfl)
    unfold F; show E (actH g γ) + (if (actH g γ).s then 0 else 1) ≤ _
    rw [hs]; omega
  | nu =>
    unfold F
    show E (actNu g) + (if (!g.s) then 0 else 1) ≤ E g + (if g.s then 0 else 1) + 1
    rw [E_nu]; cases g.s <;> simp <;> omega

theorem F_one : F one = 0 := by
  unfold F; rw [E_one]; rfl

theorem F_foldl (w : List Sb) : ∀ g : G, F (w.foldl actSb g) ≤ F g + w.length := by
  induction w with
  | nil => intro g; simp
  | cons γ w ih =>
    intro g
    have h1 := ih (actSb g γ)
    have h2 := F_act_le g γ
    simp only [List.foldl, List.length_cons]
    omega

theorem F_le_length (w : List Sb) : F (evalB w) ≤ w.length := by
  have := F_foldl w one
  rw [F_one] at this
  unfold evalB; omega

theorem foldl_map_h (w : List S0) : ∀ g : G, (w.map Sb.h).foldl actSb g = w.foldl actH g := by
  induction w with
  | nil => intro g; rfl
  | cons γ w ih => intro g; exact ih (actH g γ)

theorem exists_wordB (g : G) : ∃ w : List Sb, evalB w = g ∧ w.length = F g := by
  cases hs : g.s
  · have hs' : (actNu g).s = true := by show (!g.s) = true; rw [hs]; rfl
    obtain ⟨w, hw, hl⟩ := exists_wordH (actNu g) hs'
    refine ⟨w.map Sb.h ++ [Sb.nu], ?_, ?_⟩
    · show List.foldl actSb one (w.map Sb.h ++ [Sb.nu]) = g
      rw [List.foldl_append, foldl_map_h]
      show actNu (evalH w) = g
      rw [hw]; exact nu_sq g
    · unfold F; rw [hs, List.length_append, List.length_map, hl, E_nu]; rfl
  · obtain ⟨w, hw, hl⟩ := exists_wordH g hs
    refine ⟨w.map Sb.h, ?_, ?_⟩
    · show List.foldl actSb one (w.map Sb.h) = g
      rw [foldl_map_h]; exact hw
    · unfold F; rw [hs, List.length_map, hl]; rfl

def ReachB (g : G) (n : Nat) : Prop := ∃ w : List Sb, evalB w = g ∧ w.length = n

noncomputable def wordLengthB (g : G) : Nat :=
  if h : ∃ n, ReachB g n then least (ReachB g) (Classical.choose h) else 0

theorem wordLengthB_spec {g : G} {n : Nat} (h : ReachB g n) :
    ReachB g (wordLengthB g) ∧ ∀ m, m < wordLengthB g → ¬ ReachB g m := by
  have hex : ∃ n, ReachB g n := ⟨n, h⟩
  unfold wordLengthB
  rw [dif_pos hex]
  exact least_spec (Classical.choose_spec hex)

/-- `|g|_{S_b} = E(g) + [s(g) = -1]` for every element `g` -/
theorem lengthB_eq (g : G) : wordLengthB g = F g := by
  have hR : ReachB g (F g) := exists_wordB g
  obtain ⟨hW, hmin⟩ := wordLengthB_spec hR
  obtain ⟨w, hw, hl⟩ := hW
  have h1 : F g ≤ wordLengthB g := by rw [← hl, ← hw]; exact F_le_length w
  have h2 : wordLengthB g ≤ F g := by
    by_cases h : wordLengthB g ≤ F g
    · exact h
    · exact absurd hR (hmin _ (by omega))
  omega

/-- `|h|_{S_b} = |h|_{S₀}` for `h ∈ Γ⁺` -/
theorem lengthB_pos (h : G) (hs : h.s = true) : wordLengthB h = wordLengthH h := by
  rw [lengthB_eq, wordLengthH_eq h hs]; unfold F; rw [hs]; rfl

/-- `|h ν|_{S_b} = |h|_{S₀} + 1` for `h ∈ Γ⁺` -/
theorem lengthB_neg (h : G) (hs : h.s = true) : wordLengthB (actNu h) = wordLengthH h + 1 := by
  rw [lengthB_eq, wordLengthH_eq h hs]; unfold F
  show E (actNu h) + (if (!h.s) then 0 else 1) = E h + 1
  rw [hs, E_nu]; rfl

end GamLengthSb

#print axioms GamLengthSb.lengthB_eq
#print axioms GamLengthSb.lengthB_pos
#print axioms GamLengthSb.lengthB_neg
