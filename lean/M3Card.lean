/-
M3Card.lean  --  Mathlib-free (Lean core v4.13.0).  No imports.

Finite cardinalities, Mathlib-free, for the counting side of (M3') (paper2b app:M3prime):
the coefficient [x^n y^m] of Σ_c ω(c) is the NUMBER of chains c with ℓ(c) = n, γ(c) = m.

  `HasCard p k`  :⟺  there is a duplicate-free list whose members are exactly the x with p x,
                     and it has length k   (i.e. {x | p x} is finite with k elements).

Proved: uniqueness (`card_unique`), invariance under ⟺ (`card_congr`), empty / singleton,
disjoint union (`card_or`), injective image (`card_image`), finite disjoint union over an
index range (`card_iUnion`), and existence from a duplicate-free superset (`card_of_superset`).
-/
set_option linter.unusedSectionVars false

namespace M3

def HasCard {α : Type} (p : α → Prop) (k : Nat) : Prop :=
  ∃ l : List α, l.Nodup ∧ (∀ x, x ∈ l ↔ p x) ∧ l.length = k

/-- Σ_{i<N} f i in ℕ -/
def natSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | N + 1 => natSum f N + f N

theorem natSum_congr {f g : Nat → Nat} : ∀ {N : Nat}, (∀ i, i < N → f i = g i) → natSum f N = natSum g N
  | 0, _ => rfl
  | N + 1, h => by
    simp only [natSum]; rw [natSum_congr (fun i hi => h i (by omega)), h N (by omega)]

section
variable {α : Type} [DecidableEq α]

theorem length_eq_of_nodup_mem : ∀ {l₁ l₂ : List α}, l₁.Nodup → l₂.Nodup →
    (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁.length = l₂.length
  | [], l₂, _, _, h => by
    cases l₂ with
    | nil => rfl
    | cons b t => exact absurd ((h b).2 (List.mem_cons_self b t)) (List.not_mem_nil b)
  | a :: t, l₂, h₁, h₂, h => by
    have ha : a ∈ l₂ := (h a).1 (List.mem_cons_self a t)
    have hn := List.nodup_cons.1 h₁
    have e : t.length = (l₂.erase a).length := by
      apply length_eq_of_nodup_mem hn.2 (h₂.erase a)
      intro x
      rw [List.Nodup.mem_erase_iff h₂]
      constructor
      · intro hx; exact ⟨fun e => hn.1 (e ▸ hx), (h x).1 (List.mem_cons_of_mem a hx)⟩
      · rintro ⟨hne, hx⟩
        rcases List.mem_cons.1 ((h x).2 hx) with e | e
        · exact absurd e hne
        · exact e
    rw [List.length_erase_of_mem ha] at e
    have : 0 < l₂.length := List.length_pos.2 (fun e => by rw [e] at ha; exact List.not_mem_nil a ha)
    simp only [List.length_cons]; omega

theorem card_unique {p : α → Prop} {k k' : Nat} (h : HasCard p k) (h' : HasCard p k') : k = k' := by
  obtain ⟨l, hl, hm, rfl⟩ := h
  obtain ⟨l', hl', hm', rfl⟩ := h'
  exact length_eq_of_nodup_mem hl hl' (fun x => (hm x).trans (hm' x).symm)

theorem card_congr {p q : α → Prop} {k : Nat} (hpq : ∀ x, p x ↔ q x) (h : HasCard p k) :
    HasCard q k := by
  obtain ⟨l, hl, hm, hk⟩ := h
  exact ⟨l, hl, fun x => (hm x).trans (hpq x), hk⟩

theorem card_empty {p : α → Prop} (h : ∀ x, ¬ p x) : HasCard p 0 :=
  ⟨[], List.nodup_nil, fun x => ⟨fun hx => absurd hx (List.not_mem_nil x), fun hx => absurd hx (h x)⟩, rfl⟩

theorem card_single {p : α → Prop} (a : α) (h : ∀ x, p x ↔ x = a) : HasCard p 1 :=
  ⟨[a], List.nodup_cons.2 ⟨List.not_mem_nil a, List.nodup_nil⟩,
    fun x => by rw [h x]; simp, rfl⟩

theorem card_or {p q : α → Prop} {k₁ k₂ : Nat} (hd : ∀ x, p x → ¬ q x)
    (h₁ : HasCard p k₁) (h₂ : HasCard q k₂) : HasCard (fun x => p x ∨ q x) (k₁ + k₂) := by
  obtain ⟨l₁, n₁, m₁, rfl⟩ := h₁
  obtain ⟨l₂, n₂, m₂, rfl⟩ := h₂
  refine ⟨l₁ ++ l₂, ?_, fun x => by rw [List.mem_append, m₁, m₂], List.length_append _ _⟩
  unfold List.Nodup
  rw [List.pairwise_append]
  refine ⟨n₁, n₂, fun a ha b hb e => ?_⟩
  subst e; exact hd a ((m₁ a).1 ha) ((m₂ a).1 hb)

theorem card_image {β : Type} {p : α → Prop} {k : Nat} (f : α → β)
    (hf : ∀ a b, f a = f b → a = b) (h : HasCard p k) :
    HasCard (fun y => ∃ x, p x ∧ y = f x) k := by
  obtain ⟨l, hl, hm, rfl⟩ := h
  refine ⟨l.map f, ?_, fun y => ?_, List.length_map _ _⟩
  · unfold List.Nodup
    exact List.Pairwise.map f (fun a b hab e => hab (hf a b e)) hl
  · rw [List.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, (hm x).1 hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, (hm x).2 hx, rfl⟩

/-- disjoint union over i < N -/
theorem card_iUnion (p : Nat → α → Prop) (k : Nat → Nat)
    (hd : ∀ i j x, i ≠ j → p i x → ¬ p j x) (h : ∀ i, HasCard (p i) (k i)) :
    ∀ N, HasCard (fun x => ∃ i, i < N ∧ p i x) (natSum k N)
  | 0 => card_empty (fun x ⟨i, hi, _⟩ => absurd hi (by omega))
  | N + 1 => by
    have ih := card_iUnion p k hd h N
    have hu := card_or (fun x ⟨i, hi, hx⟩ hN => hd i N x (by omega) hx hN) ih (h N)
    refine card_congr (fun x => ?_) hu
    constructor
    · rintro (⟨i, hi, hx⟩ | hx)
      · exact ⟨i, by omega, hx⟩
      · exact ⟨N, by omega, hx⟩
    · rintro ⟨i, hi, hx⟩
      by_cases e : i = N
      · subst e; exact Or.inr hx
      · exact Or.inl ⟨i, by omega, hx⟩

/-- existence from a duplicate-free superset -/
theorem card_of_superset {p : α → Prop} [DecidablePred p] (l : List α) (hl : l.Nodup)
    (hs : ∀ x, p x → x ∈ l) : HasCard p (l.filter (fun x => decide (p x))).length := by
  refine ⟨l.filter (fun x => decide (p x)), List.Pairwise.filter _ hl, fun x => ?_, rfl⟩
  rw [List.mem_filter]
  constructor
  · rintro ⟨_, h⟩; simpa using h
  · intro h; exact ⟨hs x h, by simpa using h⟩

end
end M3
