import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The free product `C₂ * C₂ * C₂`: reduced words, faithfulness, word counts modulo 2

Words are lists over `Fin 3` (`0, 1, 2` are `a, b, c`); `red` is free reduction.
-/

namespace HK

open Finset

/-! ### Words of given length -/

section words
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- All words of length `n`. -/
def words (α : Type*) [Fintype α] [DecidableEq α] : ℕ → Finset (List α)
  | 0 => {[]}
  | n + 1 => (univ ×ˢ words α n).image fun p => p.1 :: p.2

lemma mem_words {n : ℕ} {l : List α} : l ∈ words α n ↔ l.length = n := by
  induction n generalizing l with
  | zero => simp [words]
  | succ n ih =>
    rw [words, mem_image]
    constructor
    · rintro ⟨⟨x, l'⟩, h, rfl⟩
      rw [mem_product] at h
      simp [ih.1 h.2]
    · intro h
      cases l with
      | nil => simp at h
      | cons x l' => exact ⟨(x, l'), by simpa [ih] using h, rfl⟩

lemma sum_words_succ {M : Type*} [AddCommMonoid M] (n : ℕ) (f : List α → M) :
    ∑ l ∈ words α (n + 1), f l = ∑ x, ∑ l ∈ words α n, f (x :: l) := by
  rw [words, sum_image, sum_product]
  rintro ⟨x, l⟩ _ ⟨y, l'⟩ _ h
  simpa using h
end words

/-! ### Free reduction -/

def push (x : Fin 3) : List (Fin 3) → List (Fin 3)
  | [] => [x]
  | y :: l => if x = y then l else x :: y :: l

def red (w : List (Fin 3)) : List (Fin 3) := w.foldr push []

/-- No two equal neighbours. -/
def Rd : List (Fin 3) → Prop
  | [] => True
  | [_] => True
  | x :: y :: l => x ≠ y ∧ Rd (y :: l)

lemma Rd.tail {x : Fin 3} {l : List (Fin 3)} (h : Rd (x :: l)) : Rd l := by
  cases l with
  | nil => trivial
  | cons y l => exact h.2

lemma Rd.push {l : List (Fin 3)} (h : Rd l) (x : Fin 3) : Rd (push x l) := by
  cases l with
  | nil => trivial
  | cons y l =>
    rw [HK.push]; split_ifs with hx
    · exact h.tail
    · exact ⟨hx, h⟩

lemma push_push {l : List (Fin 3)} (h : Rd l) (x : Fin 3) : push x (push x l) = l := by
  cases l with
  | nil => simp [push]
  | cons y l =>
    by_cases hx : x = y
    · subst hx
      rw [push, if_pos rfl]
      cases l with
      | nil => rfl
      | cons z l => rw [push, if_neg h.1]
    · rw [push, if_neg hx, push, if_pos rfl]

lemma red_cons (x : Fin 3) (w : List (Fin 3)) : red (x :: w) = push x (red w) := rfl

lemma Rd_red (w : List (Fin 3)) : Rd (red w) := by
  induction w with
  | nil => trivial
  | cons x w ih => exact ih.push x

lemma red_eq_self {l : List (Fin 3)} (h : Rd l) : red l = l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [red_cons, ih h.tail]
    cases l with
    | nil => rfl
    | cons y l => rw [push, if_neg h.1]

/-! ### Representations by involutions -/

/-- The product of the matrices of a word. -/
def ev {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Fin 3 → Matrix ι ι ℤ) (w : List (Fin 3)) : Matrix ι ι ℤ :=
  (w.map ρ).prod

section ev
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : Fin 3 → Matrix ι ι ℤ}

@[simp] lemma ev_nil : ev ρ [] = 1 := rfl
lemma ev_cons (x : Fin 3) (w : List (Fin 3)) : ev ρ (x :: w) = ρ x * ev ρ w := by simp [ev]
lemma ev_append (v w : List (Fin 3)) : ev ρ (v ++ w) = ev ρ v * ev ρ w := by simp [ev]

lemma ev_push (hρ : ∀ x, ρ x * ρ x = 1) (x : Fin 3) (l : List (Fin 3)) : ev ρ (push x l) = ρ x * ev ρ l := by
  cases l with
  | nil => simp [push, ev]
  | cons y l =>
    rw [push]; split_ifs with h
    · subst h; rw [ev_cons, ← mul_assoc, hρ, one_mul]
    · rw [ev_cons]

lemma ev_red (hρ : ∀ x, ρ x * ρ x = 1) (w : List (Fin 3)) : ev ρ (red w) = ev ρ w := by
  induction w with
  | nil => rfl
  | cons x w ih => rw [red_cons, ev_push hρ, ih, ev_cons]

lemma ev_reverse_mul (hρ : ∀ x, ρ x * ρ x = 1) (w : List (Fin 3)) : ev ρ w.reverse * ev ρ w = 1 := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [List.reverse_cons, ev_append, ev_cons, ev_cons, ev_nil, mul_one, mul_assoc, ← mul_assoc (ρ x), hρ, one_mul, ih]

lemma ev_mul_reverse (hρ : ∀ x, ρ x * ρ x = 1) (w : List (Fin 3)) : ev ρ w * ev ρ w.reverse = 1 := by
  have := ev_reverse_mul hρ w.reverse
  rwa [List.reverse_reverse] at this
end ev

/-- The reflections `a, b, c` in `GL(2, ℤ)`. -/
def rmu : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ := ![!![1, 0; 0, -1], !![1, -2; 0, -1], !![1, 0; 2, -1]]

lemma rmu_sq (x : Fin 3) : rmu x * rmu x = 1 := by
  fin_cases x <;> · ext i j; fin_cases i <;> fin_cases j <;> simp [rmu, Matrix.mul_apply, Fin.sum_univ_two]

/-! ### Faithfulness

The point `z₀` inside the ideal triangle is the form `(2, 1, 2)`; a word moves it across the side named by its first
letter. -/

def act (x : Fin 3) (s : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  if x = 0 then (s.1, -s.2.1, s.2.2)
  else if x = 1 then (s.1 - 4 * s.2.1 + 4 * s.2.2, -s.2.1 + 2 * s.2.2, s.2.2)
  else (s.1, 2 * s.1 - s.2.1, 4 * s.1 - 4 * s.2.1 + s.2.2)

def side (x : Fin 3) (s : ℤ × ℤ × ℤ) : ℤ :=
  if x = 0 then s.2.1 else if x = 1 then s.2.2 - s.2.1 else s.1 - s.2.1

def st (w : List (Fin 3)) : ℤ × ℤ × ℤ := w.foldr act (2, 1, 2)

def ofM (M : Matrix (Fin 2) (Fin 2) ℤ) : ℤ × ℤ × ℤ :=
  (2 * M 0 0 ^ 2 + 2 * M 0 0 * M 0 1 + 2 * M 0 1 ^ 2,
    2 * M 0 0 * M 1 0 + M 0 0 * M 1 1 + M 0 1 * M 1 0 + 2 * M 0 1 * M 1 1,
    2 * M 1 0 ^ 2 + 2 * M 1 0 * M 1 1 + 2 * M 1 1 ^ 2)

lemma st_eq (w : List (Fin 3)) : st w = ofM (ev rmu w) := by
  induction w with
  | nil => simp [st, ofM]
  | cons x w ih =>
    have : st (x :: w) = act x (st w) := rfl
    rw [this, ih, ev_cons]
    generalize ev rmu w = M
    fin_cases x <;> refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp [ofM, act, rmu, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma act_act (x : Fin 3) (s : ℤ × ℤ × ℤ) : act x (act x s) = s := by
  obtain ⟨u, v, w⟩ := s
  fin_cases x <;> simp [act] <;> ring

lemma side_act (x : Fin 3) (s : ℤ × ℤ × ℤ) : side x (act x s) = -side x s := by
  obtain ⟨u, v, w⟩ := s
  fin_cases x <;> simp [act, side] <;> ring

def Cone (s : ℤ × ℤ × ℤ) : Prop := 0 < s.1 ∧ 0 < s.2.2 ∧ s.1 * s.2.2 - s.2.1 ^ 2 = 3

lemma cone_pos {u v w : ℤ} (hu : 0 ≤ u) (h : u * w - v ^ 2 = 3) : 0 < w := by
  by_contra hcon
  nlinarith [sq_nonneg v, mul_nonneg hu (neg_nonneg.2 (not_lt.1 hcon))]

lemma Cone.act {s : ℤ × ℤ × ℤ} (h : Cone s) (x : Fin 3) : Cone (act x s) := by
  obtain ⟨u, v, w⟩ := s
  obtain ⟨h1, h2, h3⟩ := h
  simp only at h1 h2 h3
  fin_cases x
  · exact ⟨h1, h2, by simp [HK.act]; linarith⟩
  · refine ⟨?_, h2, ?_⟩
    · simp only [HK.act]
      have : w * (u - 4 * v + 4 * w) - (-v + 2 * w) ^ 2 = 3 := by linarith
      simpa using cone_pos h2.le this
    · simp [HK.act]; linarith
  · refine ⟨h1, ?_, ?_⟩
    · simp only [HK.act]
      have : u * (4 * u - 4 * v + w) - (2 * u - v) ^ 2 = 3 := by linarith
      simpa using cone_pos h1.le this
    · simp [HK.act]; linarith

lemma cone_st (w : List (Fin 3)) : Cone (st w) := by
  induction w with
  | nil => exact ⟨by norm_num [st], by norm_num [st], by norm_num [st]⟩
  | cons x w ih => exact ih.act x

/-- The three half planes beyond the sides are disjoint. -/
lemma side_disj {s : ℤ × ℤ × ℤ} (h : Cone s) {x y : Fin 3} (hxy : x ≠ y) (hy : side y s < 0) : 0 < side x s := by
  obtain ⟨u, v, w⟩ := s
  obtain ⟨h1, h2, h3⟩ := h
  simp only at h1 h2 h3
  fin_cases x <;> fin_cases y <;> simp [side] at hxy hy ⊢ <;> first | linarith | nlinarith

lemma side_st {l : List (Fin 3)} (h : Rd l) (x : Fin 3) :
    (l.head? = some x → side x (st l) < 0) ∧ (l.head? ≠ some x → 0 < side x (st l)) := by
  induction l generalizing x with
  | nil =>
    refine ⟨fun h => by simp at h, fun _ => ?_⟩
    fin_cases x <;> norm_num [side, st]
  | cons y l ih =>
    have h1 : side y (st (y :: l)) < 0 := by
      have e : st (y :: l) = act y (st l) := rfl
      rw [e, side_act, neg_lt_zero]
      refine (ih h.tail y).2 ?_
      cases l with
      | nil => simp
      | cons z l => simpa using Ne.symm h.1
    refine ⟨fun hx => ?_, fun hx => side_disj (cone_st _) ?_ h1⟩
    · simp only [List.head?_cons, Option.some.injEq] at hx
      rwa [← hx]
    · rintro rfl; simp at hx

lemma st_injective {l l' : List (Fin 3)} (h : Rd l) (h' : Rd l') (e : st l = st l') : l = l' := by
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => rfl
    | cons x l' =>
      have h1 := (side_st h x).2 (by simp)
      have h2 := (side_st h' x).1 rfl
      rw [e] at h1; omega
  | cons x l ih =>
    have h1 := (side_st h x).1 rfl
    cases l' with
    | nil =>
      have h2 := (side_st h' x).2 (by simp)
      rw [e] at h1; omega
    | cons y l' =>
      by_cases hxy : x = y
      · subst hxy
        rw [ih h.tail h'.tail]
        have e' : act x (st l) = act x (st l') := e
        rw [← act_act x (st l), e', act_act]
      · have h2 := (side_st h' x).2 (by simpa using Ne.symm hxy)
        rw [e] at h1; omega

/-- **Faithfulness.** -/
theorem red_eq_of_mu {v w : List (Fin 3)} (h : ev rmu v = ev rmu w) : red v = red w := by
  refine st_injective (Rd_red _) (Rd_red _) ?_
  rw [st_eq, st_eq, ev_red rmu_sq, ev_red rmu_sq, h]

lemma ev_eq_of_mu {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : Fin 3 → Matrix ι ι ℤ} (hρ : ∀ x, ρ x * ρ x = 1)
    {v w : List (Fin 3)} (h : ev rmu v = ev rmu w) : ev ρ v = ev ρ w := by
  rw [← ev_red hρ v, red_eq_of_mu h, ev_red hρ]

/-! ### Word counts modulo 2 (Lemma 1) -/

/-- The number of words of length `k` with reduced form `r`, modulo 2. -/
def Nw (k : ℕ) (r : List (Fin 3)) : ZMod 2 := ∑ w ∈ words (Fin 3) k, if red w = r then 1 else 0

lemma Nw_succ (k : ℕ) {r : List (Fin 3)} (hr : Rd r) : Nw (k + 1) r = ∑ x, Nw k (push x r) := by
  rw [Nw, sum_words_succ]
  refine sum_congr rfl fun x _ => sum_congr rfl fun w _ => ?_
  have : red (x :: w) = r ↔ red w = push x r := by
    rw [red_cons]
    constructor
    · intro h; rw [← h, push_push (Rd_red w)]
    · intro h; rw [h, push_push hr]
  simp only [this]

lemma push_length_ne {x y : Fin 3} (h : x ≠ y) (l : List (Fin 3)) : (push x (y :: l)).length = l.length + 2 := by
  rw [push, if_neg h]; rfl

theorem Nw_eq (k : ℕ) {r : List (Fin 3)} (hr : Rd r) :
    Nw k r = if r.length ≤ k ∧ r.length % 2 = k % 2 then 1 else 0 := by
  induction k generalizing r with
  | zero =>
    cases r with
    | nil => simp [Nw, words, red]
    | cons x r => simp [Nw, words, red]
  | succ k ih =>
    rw [Nw_succ k hr, sum_congr rfl fun x _ => ih (hr.push x)]
    have two : ∀ z : ZMod 2, z + z = 0 := by decide
    cases r with
    | nil =>
      simp only [push, List.length_cons, List.length_nil, Fin.sum_univ_three]
      split_ifs <;> first | decide | (exfalso; omega)
    | cons y l =>
      have hy : (push y (y :: l)).length = l.length := by rw [push, if_pos rfl]
      have hs : ∀ F : Fin 3 → ZMod 2, ∀ c, (∀ x, x ≠ y → F x = c) → ∑ x, F x = F y := by
        intro F c hF
        rw [Fin.sum_univ_three]
        fin_cases y
        · rw [hF 1 (by decide), hF 2 (by decide), add_assoc, two, add_zero]; rfl
        · rw [hF 0 (by decide), hF 2 (by decide), add_right_comm, two, zero_add]; rfl
        · rw [hF 0 (by decide), hF 1 (by decide), two, zero_add]; rfl
      rw [hs _ (if l.length + 2 ≤ k ∧ (l.length + 2) % 2 = k % 2 then 1 else 0)
        fun x hx => by rw [push_length_ne hx], hy, List.length_cons]
      by_cases h : l.length ≤ k ∧ l.length % 2 = k % 2
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h, if_neg (by omega)]

end HK
