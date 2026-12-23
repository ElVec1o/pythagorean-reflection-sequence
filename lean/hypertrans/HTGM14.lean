import HTGM12b
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring

/-!
# HTGM14: the generating set `X_F` of `(ℤ × F) ≀ ℤ` has `2|F|² + 6|F| - 2` elements

The words of `X_F` are indexed by `(Bool × (F × F ⊕ Bool × F)) ⊕ (Bool × {f // f ≠ 1})`:
* `F × F ⊕ Bool × F`: the elements `f b z f' b` (marker `2`) and `f b`, `z f b` (marker `1`);
  the factor `Bool` in front chooses the element or its inverse (marker negative);
* `Bool × {f // f ≠ 1}`: the elements `f` and `b⁻¹ f b` (marker `0`).
The marker and the lamps at `-1`, `0`, `1` recover the index, so the indexing is injective (`word_inj`).
The count holds for the trivial group too, so no lower bound on `|F|` is assumed.
-/

namespace HTGM14

open HTGM12 LL

variable {F : Type} [Group F]

/-- the words with positive marker: `f b z f' b`, and `f b`, `z f b` -/
def posWord : (F × F) ⊕ (Bool × F) → W F
  | .inl (f, f') => sg 0 f * sg 1 f'
  | .inr (e, f) => sg (bif e then 1 else 0) f

/-- all words of `X_F` -/
def word : (Bool × ((F × F) ⊕ (Bool × F))) ⊕ (Bool × {f : F // f ≠ 1}) → W F
  | .inl (true, j) => posWord j
  | .inl (false, j) => (posWord j)⁻¹
  | .inr (true, f) => fW f.1
  | .inr (false, f) => bW⁻¹ * fW f.1 * bW

theorem posWord_pos (j : (F × F) ⊕ (Bool × F)) : 0 < (posWord j).pos := by
  rcases j with ⟨f, f'⟩ | ⟨e, f⟩
  · show (0 : ℤ) < 1 + 1; omega
  · show (0 : ℤ) < 1; omega

theorem posWord_inj : Function.Injective (posWord (F := F)) := by
  rintro (⟨f, f'⟩ | ⟨e, f⟩) (⟨g, g'⟩ | ⟨d, g⟩) h
  · have h0 := congrArg (fun w : W F => (w.lamp 0).2) h
    have h1 := congrArg (fun w : W F => (w.lamp 1).2) h
    simp [posWord, sg, mkZ] at h0 h1
    rw [h0, h1]
  · have hp : (1 + 1 : ℤ) = 1 := congrArg Wr.pos h
    omega
  · have hp : (1 : ℤ) = 1 + 1 := congrArg Wr.pos h
    omega
  · have h0 : mkZ (bif e then 1 else 0) f = mkZ (bif d then 1 else 0) g :=
      congrArg (fun w : W F => w.lamp 0) h
    obtain ⟨h1, rfl⟩ := mkZ_inj h0
    cases e <;> cases d <;> first | rfl | simp at h1

theorem word_inj : Function.Injective (word (F := F)) := by
  rintro (⟨_ | _, j⟩ | ⟨_ | _, f, hf⟩) (⟨_ | _, i⟩ | ⟨_ | _, g, hg⟩) h
  all_goals
    have hp := congrArg Wr.pos h
    have h0 := congrArg (fun w : W F => (w.lamp 0).2) h
    have h1 := congrArg (fun w : W F => (w.lamp (-1)).2) h
    try have hj := posWord_pos j
    try have hi := posWord_pos i
    simp only [word, Wr.inv_pos] at hp
  -- equal signs: injectivity of `posWord`; unequal signs: the markers differ
  · rw [posWord_inj (inv_injective h)]
  · omega
  · change -(posWord j).pos = 0 at hp; omega
  · change -(posWord j).pos = 0 at hp; omega
  · omega
  · rw [posWord_inj h]
  · change (posWord j).pos = 0 at hp; omega
  · change (posWord j).pos = 0 at hp; omega
  · change 0 = -(posWord i).pos at hp; omega
  · change 0 = (posWord i).pos at hp; omega
  · simp [word, fW, bW, mkZ] at h1
    subst h1; rfl
  · simp [word, fW, bW, mkZ] at h1
    exact absurd h1 hf
  · change 0 = -(posWord i).pos at hp; omega
  · change 0 = (posWord i).pos at hp; omega
  · simp [word, fW, bW, mkZ] at h0
    exact absurd h0 hf
  · simp [word, fW, mkZ] at h0
    subst h0; rfl

theorem range_word : Set.range (word (F := F)) = XF F := by
  have e2 (f f' : F) : sg 0 f * sg 1 f' = fW f * bW * zW * fW f' * bW := by
    simp only [sg0, sg1, mul_assoc]
  ext x
  constructor
  · rintro ⟨⟨_ | _, ⟨f, f'⟩ | ⟨_ | _, f⟩⟩ | ⟨_ | _, f, hf⟩, rfl⟩
    · exact .inl ⟨f, f', .inr (congrArg (·⁻¹) (e2 f f'))⟩
    · exact .inr (.inl ⟨f, .inr (congrArg (·⁻¹) (sg0 f))⟩)
    · exact .inr (.inr (.inl ⟨f, .inr (congrArg (·⁻¹) (sg1 f))⟩))
    · exact .inl ⟨f, f', .inl (e2 f f')⟩
    · exact .inr (.inl ⟨f, .inl (sg0 f)⟩)
    · exact .inr (.inr (.inl ⟨f, .inl (sg1 f)⟩))
    · exact .inr (.inr (.inr ⟨f, hf, .inr rfl⟩))
    · exact .inr (.inr (.inr ⟨f, hf, .inl rfl⟩))
  · rintro (⟨f, f', rfl | rfl⟩ | ⟨f, rfl | rfl⟩ | ⟨f, rfl | rfl⟩ | ⟨f, hf, rfl | rfl⟩)
    · exact ⟨.inl (true, .inl (f, f')), e2 f f'⟩
    · exact ⟨.inl (false, .inl (f, f')), congrArg (·⁻¹) (e2 f f')⟩
    · exact ⟨.inl (true, .inr (false, f)), sg0 f⟩
    · exact ⟨.inl (false, .inr (false, f)), congrArg (·⁻¹) (sg0 f)⟩
    · exact ⟨.inl (true, .inr (true, f)), sg1 f⟩
    · exact ⟨.inl (false, .inr (true, f)), congrArg (·⁻¹) (sg1 f)⟩
    · exact ⟨.inr (true, ⟨f, hf⟩), rfl⟩
    · exact ⟨.inr (false, ⟨f, hf⟩), rfl⟩

/-- `|X_F| = 2|F|² + 6|F| - 2` for every finite group `F`. -/
theorem card_XF (F : Type) [Group F] [Fintype F] [DecidableEq F] :
    Nat.card (XF F) = 2 * Fintype.card F ^ 2 + 6 * Fintype.card F - 2 := by
  rw [← range_word, Nat.card_range_of_injective word_inj, Nat.card_eq_fintype_card]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq]
  have h : 0 < Fintype.card F := Fintype.card_pos
  have e : 2 * (Fintype.card F * Fintype.card F + 2 * Fintype.card F) =
    2 * Fintype.card F ^ 2 + 4 * Fintype.card F := by ring
  omega

end HTGM14

#print axioms HTGM14.card_XF
