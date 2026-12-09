/-
BodartBox.lean  --  Mathlib-free (Lean core v4.13.0).  Imports BodartQ35.

Counting infrastructure for lamplighter_q35.tex (Corollary `cor:ball`, Lemma `lem:local`).

`box n` is an explicit finite list of pairs (A,p) (A a strictly increasing list of integers
in [-n,n], |p| ≤ n).  Proved:
  * `box_nodup`     : no repetitions;
  * `box_sorted`    : every member has A sorted (a genuine finite set);
  * `box_complete`  : every (A,p) with A sorted and l(A,p) ≤ n is a member.
Hence for any decidable property P of pairs implying l(A,p) ≤ n, `(box n).countP P` is the
number of lamplighter elements with property P.  This is made explicit by `count_unique`:
any repetition-free list enumerating the same set gives the same count.

Definitions (lamplighter_q35.tex §3):
  σ(n)   = `sphereL n` = #{(A,p) : l(A,p) = n}           (sphere of C_2 ≀ Z)
  β_L(n) = `ballL n`   = #{(A,p) : l(A,p) ≤ n}           (ball of C_2 ≀ Z)
  r_I(n) = `r I n`     = #{(A,p) rigid : l(A,p) = n}.
-/
import BodartQ35

namespace BodartBox
open BodartQ35

/-! ## Repetition-free lists with the same members have the same length -/

theorem nodup_length_le {α : Type} [DecidableEq α] : ∀ (l₁ l₂ : List α), l₁.Nodup →
    (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | x :: l₁, l₂, hn, hsub => by
    rw [List.nodup_cons] at hn
    have hx : x ∈ l₂ := hsub x (List.mem_cons_self _ _)
    have h' : ∀ y ∈ l₁, y ∈ l₂.erase x := fun y hy => by
      have hne : y ≠ x := fun e => hn.1 (e ▸ hy)
      exact (List.mem_erase_of_ne hne).2 (hsub y (List.mem_cons_of_mem _ hy))
    have h1 := nodup_length_le l₁ (l₂.erase x) hn.2 h'
    have h2 := List.length_erase_of_mem hx
    have h3 : 0 < l₂.length := List.length_pos_of_mem hx
    simp only [List.length_cons]
    rw [h2] at h1
    omega

theorem nodup_length_eq {α : Type} [DecidableEq α] {l₁ l₂ : List α} (h1 : l₁.Nodup)
    (h2 : l₂.Nodup) (h : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁.length = l₂.length :=
  Nat.le_antisymm (nodup_length_le _ _ h1 (fun x hx => (h x).1 hx))
    (nodup_length_le _ _ h2 (fun x hx => (h x).2 hx))

theorem nodup_filter {α : Type} {l : List α} (p : α → Bool) (h : l.Nodup) : (l.filter p).Nodup :=
  List.Nodup.sublist (List.filter_sublist l) h

/-- counting a property over two repetition-free enumerations of the same set -/
theorem count_unique {α : Type} [DecidableEq α] {l₁ l₂ : List α} (p : α → Bool)
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (h : ∀ x, p x = true → (x ∈ l₁ ↔ x ∈ l₂)) :
    l₁.countP p = l₂.countP p := by
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
  apply nodup_length_eq (nodup_filter p h1) (nodup_filter p h2)
  intro x
  simp only [List.mem_filter]
  constructor
  · rintro ⟨hx, hp⟩; exact ⟨(h x hp).1 hx, hp⟩
  · rintro ⟨hx, hp⟩; exact ⟨(h x hp).2 hx, hp⟩

/-! ## Integer intervals and subsets -/

/-- [lo, lo+1, ..., lo+k-1] -/
def ints (lo : Int) : Nat → List Int
  | 0 => []
  | k + 1 => lo :: ints (lo + 1) k

theorem mem_ints : ∀ (k : Nat) (lo x : Int), x ∈ ints lo k ↔ lo ≤ x ∧ x < lo + k
  | 0, lo, x => by simp [ints]; omega
  | k + 1, lo, x => by
    simp only [ints, List.mem_cons, mem_ints k (lo + 1) x]; omega

theorem ints_sorted : ∀ (k : Nat) (lo : Int), Sorted (ints lo k)
  | 0, _ => List.Pairwise.nil
  | k + 1, lo => sorted_cons.2 ⟨fun y hy => by rw [mem_ints] at hy; omega, ints_sorted k (lo + 1)⟩

theorem sorted_nodup {A : List Int} (h : Sorted A) : A.Nodup :=
  List.Pairwise.imp (fun h => Int.ne_of_lt h) h

/-- all sublists (= all subsets, for a sorted list) -/
def subs : List Int → List (List Int)
  | [] => [[]]
  | x :: xs => subs xs ++ (subs xs).map (x :: ·)

theorem mem_subs_of_sublist {A L : List Int} (h : List.Sublist A L) : A ∈ subs L := by
  induction h with
  | slnil => simp [subs]
  | cons x _ ih => simp only [subs, List.mem_append]; exact Or.inl ih
  | cons₂ x _ ih => simp only [subs, List.mem_append, List.mem_map]; exact Or.inr ⟨_, ih, rfl⟩

theorem sublist_of_mem_subs : ∀ {L A : List Int}, A ∈ subs L → List.Sublist A L
  | [], A, h => by
    simp only [subs, List.mem_singleton] at h; subst h; exact List.Sublist.slnil
  | x :: xs, A, h => by
    simp only [subs, List.mem_append, List.mem_map] at h
    rcases h with h | ⟨B, hB, rfl⟩
    · exact (sublist_of_mem_subs h).cons x
    · exact (sublist_of_mem_subs hB).cons₂ x

theorem nodup_subs : ∀ (L : List Int), L.Nodup → (subs L).Nodup
  | [], _ => by simp [subs]
  | x :: xs, h => by
    rw [List.nodup_cons] at h
    have ih := nodup_subs xs h.2
    show List.Pairwise (· ≠ ·) (subs xs ++ (subs xs).map (x :: ·))
    rw [List.pairwise_append, List.pairwise_map]
    refine ⟨ih, ih.imp (fun hne e => hne (List.cons.inj e).2), ?_⟩
    intro a ha b hb e
    rw [List.mem_map] at hb
    obtain ⟨B, _, rfl⟩ := hb
    have hxa : x ∈ a := by rw [e]; exact List.mem_cons_self _ _
    exact h.1 ((sublist_of_mem_subs ha).subset hxa)

theorem sublist_ints : ∀ (k : Nat) (lo : Int) (A : List Int), Sorted A →
    (∀ x ∈ A, lo ≤ x ∧ x < lo + k) → List.Sublist A (ints lo k)
  | _, _, [], _, _ => List.nil_sublist _
  | 0, lo, x :: _, _, h => by have := h x (List.mem_cons_self _ _); omega
  | k + 1, lo, x :: A, hs, h => by
    have hs' := sorted_cons.1 hs
    have hx := h x (List.mem_cons_self _ _)
    by_cases hxl : x = lo
    · subst hxl
      refine List.Sublist.cons₂ x (sublist_ints k (x + 1) A hs'.2 (fun y hy => ?_))
      have := hs'.1 y hy; have := h y (List.mem_cons_of_mem _ hy); omega
    · refine List.Sublist.cons lo (sublist_ints k (lo + 1) (x :: A) hs (fun y hy => ?_))
      have := h y hy
      rcases List.mem_cons.1 hy with e | e
      · subst e; omega
      · have := hs'.1 y e; omega

/-! ## The box -/

def rng (n : Nat) : List Int := ints (-(n : Int)) (2 * n + 1)

theorem mem_rng (n : Nat) (x : Int) : x ∈ rng n ↔ -(n : Int) ≤ x ∧ x ≤ n := by
  unfold rng; rw [mem_ints]; omega

def box (n : Nat) : List (List Int × Int) :=
  (subs (rng n)).bind (fun A => (rng n).map (fun p => (A, p)))

theorem mem_box (n : Nat) (x : List Int × Int) : x ∈ box n ↔ x.1 ∈ subs (rng n) ∧ x.2 ∈ rng n := by
  unfold box
  simp only [List.mem_bind, List.mem_map]
  constructor
  · rintro ⟨A, hA, p, hp, rfl⟩; exact ⟨hA, hp⟩
  · rintro ⟨hA, hp⟩; exact ⟨x.1, hA, x.2, hp, rfl⟩

theorem rng_sorted (n : Nat) : Sorted (rng n) := ints_sorted _ _

theorem box_sorted {n : Nat} {x : List Int × Int} (h : x ∈ box n) : Sorted x.1 :=
  List.Pairwise.sublist (sublist_of_mem_subs ((mem_box n x).1 h).1) (rng_sorted n)

/-- l(A,p) ≤ n confines A and p to [-n, n] -/
theorem ell_bound {A : List Int} {p : Int} {n : Nat} (h : ell A p ≤ n) :
    (∀ x ∈ A, -(n : Int) ≤ x ∧ x ≤ n) ∧ -(n : Int) ≤ p ∧ p ≤ n := by
  have h0 := hA_nonneg A
  have h1 := lA_nonpos A
  unfold ell absI at h
  refine ⟨fun x hx => ?_, by omega, by omega⟩
  have := le_hA hx; have := lA_le hx
  omega

theorem box_complete {A : List Int} {p : Int} {n : Nat} (hs : Sorted A) (h : ell A p ≤ n) :
    (A, p) ∈ box n := by
  obtain ⟨hA, hp1, hp2⟩ := ell_bound h
  rw [mem_box]
  refine ⟨mem_subs_of_sublist (sublist_ints _ _ A hs (fun x hx => ?_)), (mem_rng n p).2 ⟨hp1, hp2⟩⟩
  have := hA x hx; omega

theorem nodup_bind_pairs : ∀ (L₁ : List (List Int)) (L₂ : List Int), L₁.Nodup → L₂.Nodup →
    (L₁.bind (fun A => L₂.map (fun p => (A, p)))).Nodup
  | [], _, _, _ => List.Pairwise.nil
  | A :: L₁, L₂, h1, h2 => by
    rw [List.nodup_cons] at h1
    have ih := nodup_bind_pairs L₁ L₂ h1.2 h2
    show List.Pairwise (· ≠ ·) (L₂.map (fun p => (A, p)) ++ L₁.bind (fun A => L₂.map (fun p => (A, p))))
    rw [List.pairwise_append, List.pairwise_map]
    refine ⟨h2.imp (fun hne e => hne (Prod.mk.inj e).2), ih, ?_⟩
    intro a ha b hb e
    rw [List.mem_map] at ha
    rw [List.mem_bind] at hb
    obtain ⟨p, _, rfl⟩ := ha
    obtain ⟨B, hB, hb⟩ := hb
    rw [List.mem_map] at hb
    obtain ⟨q, _, rfl⟩ := hb
    exact h1.1 ((Prod.mk.inj e).1 ▸ hB)

theorem box_nodup (n : Nat) : (box n).Nodup :=
  nodup_bind_pairs _ _ (nodup_subs _ (sorted_nodup (rng_sorted n))) (sorted_nodup (rng_sorted n))

/-! ## The counts -/

instance (I : Int → Bool) (A : List Int) (p : Int) : Decidable (Rigid I A p) := by
  unfold Rigid; infer_instance

/-- σ(n): sphere of radius n in (C_2 ≀ Z, {a, t^±}) (lengths l(A,p), eq. (eq:ell)) -/
def sphereL (n : Nat) : Nat := (box n).countP (fun x => decide (ell x.1 x.2 = n))

/-- β_L(n): ball of radius n in (C_2 ≀ Z, {a, t^±}) -/
def ballL (n : Nat) : Nat := (box n).countP (fun x => decide (ell x.1 x.2 ≤ n))

/-- r_I(n) = #{(A,p) rigid : l(A,p) = n} -/
def r (I : Int → Bool) (n : Nat) : Nat :=
  (box n).countP (fun x => decide (ell x.1 x.2 = n ∧ Rigid I x.1 x.2))

/-- the counts are counts: any repetition-free enumeration L of the pairs (A,p) (A sorted)
    with l(A,p) ≤ n gives the same values -/
theorem counts_faithful (I : Int → Bool) (n : Nat) (L : List (List Int × Int)) (hL : L.Nodup)
    (hmem : ∀ A p, (A, p) ∈ L ↔ Sorted A ∧ ell A p ≤ n) :
    r I n = L.countP (fun x => decide (ell x.1 x.2 = n ∧ Rigid I x.1 x.2)) ∧
    sphereL n = L.countP (fun x => decide (ell x.1 x.2 = n)) ∧
    ballL n = L.countP (fun x => decide (ell x.1 x.2 ≤ n)) := by
  have key : ∀ x : List Int × Int, ell x.1 x.2 ≤ n → (x ∈ box n ↔ x ∈ L) := by
    intro x hx
    obtain ⟨A, p⟩ := x
    rw [hmem]
    exact ⟨fun h => ⟨box_sorted h, hx⟩, fun h => box_complete h.1 hx⟩
  refine ⟨count_unique _ (box_nodup n) hL (fun x hx => key x ?_),
    count_unique _ (box_nodup n) hL (fun x hx => key x ?_),
    count_unique _ (box_nodup n) hL (fun x hx => key x ?_)⟩
  · have := (of_decide_eq_true hx).1; omega
  · have := of_decide_eq_true hx; omega
  · exact of_decide_eq_true hx

end BodartBox
