/-
BodartListUtil.lean  --  Mathlib-free (Lean core v4.13.0).  No imports.

Small list utilities used by the thm:B files: repetition-free binds and products,
and integer sums over lists.
-/

namespace BodartListUtil

/-- repetition-free bind: each block is repetition-free and different keys give disjoint blocks -/
theorem nodup_bind {α β : Type} (g : α → List β) : ∀ (L : List α), L.Nodup →
    (∀ a ∈ L, (g a).Nodup) → (∀ a ∈ L, ∀ a' ∈ L, a ≠ a' → ∀ x, x ∈ g a → x ∉ g a') →
    (L.bind g).Nodup
  | [], _, _, _ => List.Pairwise.nil
  | a :: L, hL, hg, hdisj => by
    rw [List.nodup_cons] at hL
    show List.Pairwise (· ≠ ·) (g a ++ L.bind g)
    rw [List.pairwise_append]
    refine ⟨hg a (List.mem_cons_self _ _),
      nodup_bind g L hL.2 (fun a' h => hg a' (List.mem_cons_of_mem _ h))
        (fun a1 h1 a2 h2 => hdisj a1 (List.mem_cons_of_mem _ h1) a2 (List.mem_cons_of_mem _ h2)), ?_⟩
    intro x hx y hy hxy
    subst hxy
    rw [List.mem_bind] at hy
    obtain ⟨a', ha', hy⟩ := hy
    have hne : a ≠ a' := fun e => hL.1 (e ▸ ha')
    exact hdisj a (List.mem_cons_self _ _) a' (List.mem_cons_of_mem _ ha') hne x hx hy

/-- map by a function injective on the list -/
theorem nodup_map_on {α β : Type} (f : α → β) : ∀ (L : List α), L.Nodup →
    (∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) → (L.map f).Nodup
  | [], _, _ => List.Pairwise.nil
  | a :: L, hL, hf => by
    rw [List.nodup_cons] at hL
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun h => ?_, nodup_map_on f L hL.2 (fun x hx y hy => hf x (List.mem_cons_of_mem _ hx)
      y (List.mem_cons_of_mem _ hy))⟩
    rw [List.mem_map] at h
    obtain ⟨b, hb, e⟩ := h
    have := hf b (List.mem_cons_of_mem _ hb) a (List.mem_cons_self _ _) e
    exact hL.1 (this ▸ hb)

/-- product list -/
def prodL {α β : Type} (L₁ : List α) (L₂ : List β) : List (α × β) :=
  L₁.bind (fun a => L₂.map (fun b => (a, b)))

theorem mem_prodL {α β : Type} (L₁ : List α) (L₂ : List β) (x : α × β) :
    x ∈ prodL L₁ L₂ ↔ x.1 ∈ L₁ ∧ x.2 ∈ L₂ := by
  unfold prodL
  simp only [List.mem_bind, List.mem_map]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨ha, hb⟩
  · rintro ⟨h1, h2⟩; exact ⟨x.1, h1, x.2, h2, rfl⟩

theorem nodup_prodL {α β : Type} (L₁ : List α) (L₂ : List β) (h1 : L₁.Nodup) (h2 : L₂.Nodup) :
    (prodL L₁ L₂).Nodup := by
  apply nodup_bind _ L₁ h1
  · intro a _
    exact nodup_map_on _ L₂ h2 (fun x _ y _ e => (Prod.mk.inj e).2)
  · intro a _ a' _ hne x hx hx'
    rw [List.mem_map] at hx hx'
    obtain ⟨b, _, rfl⟩ := hx
    obtain ⟨b', _, e⟩ := hx'
    exact hne (Prod.mk.inj e).1.symm

/-! ## Integer sums over lists -/

def lsum {α : Type} (f : α → Int) : List α → Int
  | [] => 0
  | x :: l => f x + lsum f l

theorem lsum_append {α : Type} (f : α → Int) (l₁ l₂ : List α) :
    lsum f (l₁ ++ l₂) = lsum f l₁ + lsum f l₂ := by
  induction l₁ with
  | nil => simp [lsum]
  | cons x l ih =>
    show f x + lsum f (l ++ l₂) = (f x + lsum f l) + lsum f l₂
    rw [ih]; omega

theorem lsum_map {α β : Type} (f : β → Int) (g : α → β) (l : List α) :
    lsum f (l.map g) = lsum (fun x => f (g x)) l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, lsum, ih]

theorem lsum_bind {α β : Type} (f : β → Int) (g : α → List β) (l : List α) :
    lsum f (l.bind g) = lsum (fun a => lsum f (g a)) l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.bind_cons, lsum_append, lsum, ih]

theorem lsum_congr {α : Type} {f g : α → Int} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) →
    lsum f l = lsum g l
  | [], _ => rfl
  | x :: l, h => by
    simp only [lsum]
    rw [h x (List.mem_cons_self _ _), lsum_congr (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem lsum_add {α : Type} (f g : α → Int) (l : List α) :
    lsum (fun x => f x + g x) l = lsum f l + lsum g l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [lsum, ih]; omega

theorem lsum_mul_left {α : Type} (c : Int) (f : α → Int) (l : List α) :
    lsum (fun x => c * f x) l = c * lsum f l := by
  induction l with
  | nil => simp [lsum]
  | cons x l ih => simp only [lsum, ih, Int.mul_add]

theorem lsum_zero {α : Type} (l : List α) : lsum (fun _ => (0 : Int)) l = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [lsum, ih]; rfl

theorem countP_lsum {α : Type} (p : α → Bool) (l : List α) :
    (l.countP p : Int) = lsum (fun x => if p x then 1 else 0) l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.countP_cons]
    simp only [lsum]
    cases p x <;> simp <;> omega

/-- Fubini for two lists -/
theorem lsum_swap {α β : Type} (F : α → β → Int) (l₁ : List α) (l₂ : List β) :
    lsum (fun a => lsum (fun b => F a b) l₂) l₁ = lsum (fun b => lsum (fun a => F a b) l₁) l₂ := by
  induction l₁ with
  | nil => simp only [lsum]; exact (lsum_zero l₂).symm
  | cons x l ih =>
    simp only [lsum]
    rw [ih, ← lsum_add]

/-- a sum of a single nonzero term over a repetition-free list -/
theorem lsum_single {α : Type} [DecidableEq α] (a : α) (v : Int) : ∀ (l : List α), l.Nodup →
    lsum (fun x => if x = a then v else 0) l = if a ∈ l then v else 0
  | [], _ => by simp [lsum]
  | x :: l, h => by
    rw [List.nodup_cons] at h
    simp only [lsum]
    rw [lsum_single a v l h.2]
    by_cases hx : x = a
    · subst hx
      simp [h.1]
    · simp only [hx, if_false, List.mem_cons]
      by_cases ha : a ∈ l
      · simp [ha]
      · have : ¬ (a = x ∨ a ∈ l) := fun hh => hh.elim (fun e => hx e.symm) ha
        have hxa : ¬ a = x := fun e => hx e.symm
        simp [ha, hxa]

end BodartListUtil
