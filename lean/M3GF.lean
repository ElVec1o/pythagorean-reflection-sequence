/-
M3GF.lean  --  Mathlib-free (Lean core v4.13.0).  Imports M3BulkSol.

Generating functions of weighted sets, as cardinalities (toolkit for the assembly of
thm:M3prime).  `IsGF p w c F` says: for every (n, m) the set {a : p a, w a = n, c a = m} is
finite with cardinality [x^n y^m] F.  So F = Σ_{a : p a} x^{w a} y^{c a}, the sum being
legitimate (finitely many terms per coefficient).

Rules: uniqueness, congruence, empty, singleton, disjoint union (add), injective image,
monomial shift (mulMono), countable disjoint union (tsum), product (Cauchy `mul`).
Also `mul_ord` (ord(f g) ≥ ord f + ord g) and the symmetry/linearity facts of `mul` used later.
-/
import M3BulkSol

namespace M3

set_option linter.unusedSectionVars false

def IsGF {α : Type} (p : α → Prop) (w c : α → Nat) (F : PS) : Prop :=
  ∀ n m, ∃ k : Nat, HasCard (fun a => p a ∧ w a = n ∧ c a = m) k ∧ F n m = k

section
variable {α β : Type} [DecidableEq α] [DecidableEq β]

theorem gf_unique {p : α → Prop} {w c : α → Nat} {F F' : PS} (h : IsGF p w c F) (h' : IsGF p w c F') :
    F = F' := by
  funext n m
  obtain ⟨k, hk, e⟩ := h n m
  obtain ⟨k', hk', e'⟩ := h' n m
  rw [e, e', card_unique hk hk']

theorem gf_congr {p q : α → Prop} {w c w' c' : α → Nat} {F : PS} (hpq : ∀ a, p a ↔ q a)
    (hw : ∀ a, p a → w a = w' a ∧ c a = c' a) (h : IsGF p w c F) : IsGF q w' c' F := by
  intro n m
  obtain ⟨k, hk, e⟩ := h n m
  refine ⟨k, card_congr (fun a => ?_) hk, e⟩
  constructor
  · rintro ⟨hp, h1, h2⟩; have := hw a hp; exact ⟨(hpq a).1 hp, by omega, by omega⟩
  · rintro ⟨hq, h1, h2⟩; have hp := (hpq a).2 hq; have := hw a hp; exact ⟨hp, by omega, by omega⟩

theorem gf_eq {p : α → Prop} {w c : α → Nat} {F G : PS} (h : IsGF p w c F) (e : F = G) :
    IsGF p w c G := e ▸ h

theorem gf_empty {p : α → Prop} {w c : α → Nat} (h : ∀ a, ¬ p a) : IsGF p w c zeroPS :=
  fun _ _ => ⟨0, card_empty (fun a ha => h a ha.1), rfl⟩

theorem gf_single {p : α → Prop} {w c : α → Nat} (a0 : α) (h : ∀ a, p a ↔ a = a0) :
    IsGF p w c (mono (w a0) (c a0) 1) := by
  intro n m
  by_cases e : n = w a0 ∧ m = c a0
  · refine ⟨1, card_single a0 (fun a => ?_), by simp [mono, e]⟩
    constructor
    · rintro ⟨hp, _, _⟩; exact (h a).1 hp
    · intro e'; rw [e']; exact ⟨(h a0).2 rfl, e.1.symm, e.2.symm⟩
  · refine ⟨0, card_empty (fun a ⟨hp, h1, h2⟩ => ?_), by simp only [mono]; rw [if_neg e]; rfl⟩
    have := (h a).1 hp; rw [this] at h1 h2; exact e ⟨h1.symm, h2.symm⟩

theorem gf_or {p q : α → Prop} {w c : α → Nat} {F G : PS} (hd : ∀ a, p a → ¬ q a)
    (hF : IsGF p w c F) (hG : IsGF q w c G) : IsGF (fun a => p a ∨ q a) w c (add F G) := by
  intro n m
  obtain ⟨k, hk, e⟩ := hF n m
  obtain ⟨k', hk', e'⟩ := hG n m
  refine ⟨k + k', card_congr (fun a => ?_) (card_or (fun a h1 h2 => hd a h1.1 h2.1) hk hk'), ?_⟩
  · constructor
    · rintro (⟨h, h1, h2⟩ | ⟨h, h1, h2⟩)
      · exact ⟨Or.inl h, h1, h2⟩
      · exact ⟨Or.inr h, h1, h2⟩
    · rintro ⟨h | h, h1, h2⟩
      · exact Or.inl ⟨h, h1, h2⟩
      · exact Or.inr ⟨h, h1, h2⟩
  · simp only [add, e, e']; omega

theorem gf_image {p : α → Prop} {w c : α → Nat} {F : PS} (f : α → β)
    (hf : ∀ a b, f a = f b → a = b) {w' c' : β → Nat}
    (hw : ∀ a, p a → w' (f a) = w a ∧ c' (f a) = c a) (h : IsGF p w c F) :
    IsGF (fun y => ∃ x, p x ∧ y = f x) w' c' F := by
  intro n m
  obtain ⟨k, hk, e⟩ := h n m
  refine ⟨k, card_congr (fun y => ?_) (card_image f hf hk), e⟩
  constructor
  · rintro ⟨x, ⟨hp, h1, h2⟩, rfl⟩; have := hw x hp; exact ⟨⟨x, hp, rfl⟩, by omega, by omega⟩
  · rintro ⟨⟨x, hp, rfl⟩, h1, h2⟩; have := hw x hp; exact ⟨x, ⟨hp, by omega, by omega⟩, rfl⟩

theorem gf_shift {p : α → Prop} {w c : α → Nat} {F : PS} (a b : Nat) (h : IsGF p w c F) :
    IsGF p (fun x => w x + a) (fun x => c x + b) (mulMono a b 1 F) := by
  intro n m
  by_cases g : a ≤ n ∧ b ≤ m
  · obtain ⟨k, hk, e⟩ := h (n - a) (m - b)
    refine ⟨k, card_congr (fun x => ?_) hk, ?_⟩
    · constructor
      · rintro ⟨hp, h1, h2⟩; exact ⟨hp, by dsimp only; omega, by dsimp only; omega⟩
      · rintro ⟨hp, h1, h2⟩; dsimp only at h1 h2; exact ⟨hp, by omega, by omega⟩
    · simp only [mulMono]; rw [if_pos g, e, Int.one_mul]
  · refine ⟨0, card_empty (fun x ⟨_, h1, h2⟩ => g ⟨by dsimp only at h1; omega, by dsimp only at h2; omega⟩), ?_⟩
    simp only [mulMono]; rw [if_neg g]; rfl

theorem natSum_cast' (f : Nat → Nat) : ∀ n, ((natSum f n : Nat) : Int) = fsum (fun i => (f i : Int)) n
  | 0 => rfl
  | n + 1 => by simp only [natSum, fsum]; rw [← natSum_cast' f n]; push_cast; rfl

/-- countable disjoint union; members of the i-th part have weight ≥ i -/
theorem gf_iUnion {p : Nat → α → Prop} {w c : α → Nat} {F : Nat → PS}
    (hd : ∀ i j a, i ≠ j → p i a → ¬ p j a) (hb : ∀ i a, p i a → i ≤ w a)
    (h : ∀ i, IsGF (p i) w c (F i)) : IsGF (fun a => ∃ i, p i a) w c (tsum F) := by
  intro n m
  have hk : ∀ i, ∃ k : Nat, HasCard (fun a => p i a ∧ w a = n ∧ c a = m) k ∧ F i n m = k :=
    fun i => h i n m
  let K : Nat → Nat := fun i => Classical.choose (hk i)
  have hK : ∀ i, HasCard (fun a => p i a ∧ w a = n ∧ c a = m) (K i) ∧ F i n m = K i :=
    fun i => Classical.choose_spec (hk i)
  have hu := card_iUnion (fun i a => p i a ∧ w a = n ∧ c a = m) K
    (fun i j a hij h1 h2 => hd i j a hij h1.1 h2.1) (fun i => (hK i).1) (n + 1)
  refine ⟨natSum K (n + 1), card_congr (fun a => ?_) hu, ?_⟩
  · constructor
    · rintro ⟨i, _, hp, h1, h2⟩; exact ⟨⟨i, hp⟩, h1, h2⟩
    · rintro ⟨⟨i, hp⟩, h1, h2⟩; exact ⟨i, by have := hb i a hp; omega, hp, h1, h2⟩
  · simp only [tsum]; rw [natSum_cast']; exact fsum_congr (fun i _ => (hK i).2)

theorem card_prod {p : α → Prop} {q : β → Prop} {k₁ k₂ : Nat} (h₁ : HasCard p k₁) (h₂ : HasCard q k₂) :
    HasCard (fun x : α × β => p x.1 ∧ q x.2) (k₁ * k₂) := by
  obtain ⟨l, hl, hm, rfl⟩ := h₁
  have key : ∀ l : List α, l.Nodup → HasCard (fun x : α × β => x.1 ∈ l ∧ q x.2) (l.length * k₂) := by
    intro l
    induction l with
    | nil => intro _; rw [List.length_nil, Nat.zero_mul]; exact card_empty (fun (x : α × β) (h : x.1 ∈ [] ∧ q x.2) => absurd h.1 (List.not_mem_nil _))
    | cons a t ih =>
      intro hn
      have hn' := List.nodup_cons.1 hn
      have h1 := card_image (fun b => (a, b)) (fun b b' e => by simpa using e) h₂
      have h2 := card_or (fun x ⟨b, _, e⟩ ht => by rw [e] at ht; exact hn'.1 ht.1) h1 (ih hn'.2)
      rw [show (a :: t).length * k₂ = k₂ + t.length * k₂ by
        rw [List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]]
      refine card_congr (fun x => ?_) h2
      constructor
      · rintro (⟨b, hb, rfl⟩ | ⟨ht, hq⟩)
        · exact ⟨List.mem_cons_self _ _, hb⟩
        · exact ⟨List.mem_cons_of_mem _ ht, hq⟩
      · rintro ⟨hx, hq⟩
        rcases List.mem_cons.1 hx with e | e
        · left; exact ⟨x.2, hq, by rw [← e]⟩
        · right; exact ⟨e, hq⟩
  exact card_congr (fun x => by rw [hm]) (key l hl)

/-- product of weighted sets: weights add, GF multiplies -/
theorem gf_prod {p : α → Prop} {q : β → Prop} {w c : α → Nat} {w' c' : β → Nat} {F G : PS}
    (hF : IsGF p w c F) (hG : IsGF q w' c' G) :
    IsGF (fun x : α × β => p x.1 ∧ q x.2) (fun x => w x.1 + w' x.2) (fun x => c x.1 + c' x.2)
      (mul F G) := by
  intro n m
  have hk : ∀ i j, ∃ k : Nat, HasCard (fun x : α × β => (p x.1 ∧ w x.1 = i ∧ c x.1 = j) ∧
      (q x.2 ∧ w' x.2 = n - i ∧ c' x.2 = m - j)) k ∧ F i j * G (n - i) (m - j) = k := by
    intro i j
    obtain ⟨k₁, h₁, e₁⟩ := hF i j
    obtain ⟨k₂, h₂, e₂⟩ := hG (n - i) (m - j)
    exact ⟨k₁ * k₂, card_prod h₁ h₂, by rw [e₁, e₂]; push_cast; rfl⟩
  let K : Nat → Nat → Nat := fun i j => Classical.choose (hk i j)
  have hK := fun i j => Classical.choose_spec (hk i j)
  have hin : ∀ i, HasCard (fun x : α × β => ∃ j, j < m + 1 ∧ ((p x.1 ∧ w x.1 = i ∧ c x.1 = j) ∧
      (q x.2 ∧ w' x.2 = n - i ∧ c' x.2 = m - j))) (natSum (K i) (m + 1)) :=
    fun i => card_iUnion _ (K i) (fun j j' x hjj h1 h2 => hjj (by have := h1.1.2.2; have := h2.1.2.2; omega))
      (fun j => (hK i j).1) (m + 1)
  have hout := card_iUnion _ (fun i => natSum (K i) (m + 1))
    (fun i i' x hii ⟨j, _, h1⟩ ⟨j', _, h2⟩ => hii (by have := h1.1.2.1; have := h2.1.2.1; omega))
    hin (n + 1)
  refine ⟨_, card_congr (fun x => ?_) hout, ?_⟩
  · constructor
    · rintro ⟨i, _, j, _, ⟨hp, h1, h2⟩, ⟨hq, h3, h4⟩⟩
      exact ⟨⟨hp, hq⟩, by dsimp only; omega, by dsimp only; omega⟩
    · rintro ⟨⟨hp, hq⟩, h1, h2⟩
      dsimp only at h1 h2
      exact ⟨w x.1, by omega, c x.1, by omega, ⟨hp, rfl, rfl⟩, ⟨hq, by omega, by omega⟩⟩
  · simp only [mul]; rw [natSum_cast']
    apply fsum_congr; intro i _
    rw [natSum_cast']; exact fsum_congr (fun j _ => (hK i j).2)

end

/-! ### order of products -/

theorem mul_ord {f g : PS} {a b : Nat} (hf : OrdGe f a) (hg : OrdGe g b) : OrdGe (mul f g) (a + b) := by
  intro n m hn
  simp only [mul]
  apply fsum_zero_of; intro i hi
  apply fsum_zero_of; intro j _
  by_cases h : i < a
  · rw [hf i j h, Int.zero_mul]
  · rw [hg (n - i) (m - j) (by omega), Int.mul_zero]

end M3
