import HKTree
import Mathlib.Data.List.Rotate
import Mathlib.Data.Int.Order.Units
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Data.Fintype.Units

/-!
# Counting the words equal to 1 modulo `2^12` (Lemma 5)

`Lt` are the 9 undecorated letters: `inl i` is `a, b, c`; `inr (0, e)`, `inr (1, e)`, `inr (2, e)` are `P, Q, R` for `e = true`
and their inverses for `e = false`. `Dc` are the 27 letters, `inr (y, h)` being `y` times the diagonal matrix `h`.
The predicate `full` ("the word is 1 in all blocks but the last") enters only through `Adm`.
-/

namespace HK

open Finset

abbrev Lt := Fin 3 ⊕ (Fin 3 × Bool)
abbrev HH := Fin 2 → ℤˣ
abbrev Dc := Fin 3 ⊕ ((Fin 3 × Bool) × HH)

/-- Forget the decoration. -/
def und : Dc → Lt | .inl i => .inl i | .inr (y, _) => .inr y
/-- The decoration. -/
def hpart : Dc → HH | .inl _ => 1 | .inr (_, h) => h

def eps (e : Bool) : ℤ := if e then 1 else -1

/-- The number of letters other than `a, b, c`. -/
def mm (u : List Lt) : ℕ := u.countP fun x => x.isRight
def isK (k : Fin 3) : Lt → Bool | .inl _ => false | .inr y => decide (y.1 = k)
def isL (y : Fin 3 × Bool) : Lt → Bool | .inl _ => false | .inr y' => decide (y' = y)

def linv : Lt → Lt | .inl i => .inl i | .inr (k, e) => .inr (k, !e)
def winv (u : List Lt) : List Lt := (u.map linv).reverse

/-- Coordinates in the Heisenberg group (block 3). -/
def hz : List Lt → ℤ × ℤ × ℤ
  | [] => (0, 0, 0)
  | .inl _ :: u => hz u
  | .inr (k, e) :: u =>
    if k = 0 then ((hz u).1 + eps e, (hz u).2.1, (hz u).2.2 + eps e * (hz u).2.1)
    else if k = 1 then ((hz u).1, (hz u).2.1 + eps e, (hz u).2.2)
    else ((hz u).1, (hz u).2.1, (hz u).2.2 - eps e)

/-- What the count uses about the words equal to 1. -/
structure Adm (full : List Lt → Prop) : Prop where
  rot : ∀ u v, full (u ++ v) → full (v ++ u)
  inv : ∀ u, full u → full (winv u)
  cen : ∀ e u v, full (u ++ .inr (2, e) :: v) → full (.inr (2, e) :: (u ++ v))
  heis : ∀ u, full u → hz u = (0, 0, 0)
  sgn : ∀ u, full u → Even (u.length - u.countP (isK 2))

/-! ### Decorations -/

/-- The number of decorations of `u` with product `h`. -/
def dn (u : List Lt) (h : HH) : ℕ := if mm u = 0 then (if h = 1 then 1 else 0) else 4 ^ (mm u - 1)

lemma card_HH : Fintype.card HH = 4 := by
  rw [Fintype.card_fun, Fintype.card_units_int, Fintype.card_fin]; norm_num

lemma mm_inl (i : Fin 3) (u : List Lt) : mm (.inl i :: u) = mm u := by simp [mm]
lemma mm_inr (y : Fin 3 × Bool) (u : List Lt) : mm (.inr y :: u) = mm u + 1 := by simp [mm]

lemma dn_inr (y : Fin 3 × Bool) (u : List Lt) (h : HH) : ∑ h' : HH, dn u (h'⁻¹ * h) = dn (.inr y :: u) h := by
  have h1 : dn (.inr y :: u) h = 4 ^ mm u := by rw [dn, mm_inr, if_neg (by omega), Nat.add_sub_cancel]
  rw [h1]
  by_cases h0 : mm u = 0
  · simp only [dn, inv_mul_eq_one, h0, pow_zero]
    simp
  · simp only [dn, if_neg h0, sum_const, card_univ, card_HH, smul_eq_mul]
    rw [← pow_succ']; congr 1; omega

lemma sum_dec (n : ℕ) (φ : List Lt → ℕ) (h : HH) :
    ∑ w ∈ words Dc n, (if (w.map hpart).prod = h then φ (w.map und) else 0) = ∑ u ∈ words Lt n, φ u * dn u h := by
  induction n generalizing φ h with
  | zero =>
    simp only [words, sum_singleton, List.map_nil, List.prod_nil, dn, mm, List.countP_nil, if_true]
    by_cases h1 : h = 1
    · rw [if_pos h1, if_pos h1.symm, mul_one]
    · rw [if_neg h1, if_neg (Ne.symm h1), mul_zero]
  | succ n ih =>
    rw [sum_words_succ, sum_words_succ]
    refine (Fintype.sum_sum_type _).trans (Eq.trans ?_ (Fintype.sum_sum_type _).symm)
    refine congrArg₂ (· + ·) ?_ ?_
    · refine sum_congr rfl fun i _ => ?_
      have := ih (fun u => φ (.inl i :: u)) h
      simp only [List.map_cons, List.prod_cons, hpart, one_mul, und]
      rw [this]
      refine sum_congr rfl fun u _ => ?_
      rw [dn, dn, mm_inl]
    · refine (Fintype.sum_prod_type _).trans ?_
      refine sum_congr rfl fun y _ => ?_
      have h1 : ∀ h' : HH, ∑ w ∈ words Dc n, (if ((Sum.inr (y, h') :: w).map hpart).prod = h then
          φ ((Sum.inr (y, h') :: w).map und) else 0) = ∑ u ∈ words Lt n, φ (.inr y :: u) * dn u (h'⁻¹ * h) := by
        intro h'
        rw [← ih (fun u => φ (.inr y :: u)) (h'⁻¹ * h)]
        refine sum_congr rfl fun w _ => ?_
        simp only [List.map_cons, List.prod_cons, hpart, und, eq_inv_mul_iff_mul_eq]
      rw [sum_congr rfl fun h' _ => h1 h', sum_comm]
      refine sum_congr rfl fun u _ => ?_
      rw [← mul_sum, dn_inr]

/-! ### Letter counts of a word equal to 1 -/

lemma mm_eq (u : List Lt) : mm u = u.countP (isK 0) + u.countP (isK 1) + u.countP (isK 2) := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    rcases x with i | ⟨k, e⟩
    · rw [mm_inl, ih]; simp [isK]
    · rw [mm_inr, ih]
      fin_cases k <;> simp [isK] <;> omega

lemma hz_p (u : List Lt) : (hz u).1 = 2 * (u.countP (isL (0, true)) : ℤ) - u.countP (isK 0) := by
  induction u with
  | nil => simp [hz]
  | cons x u ih =>
    rcases x with i | ⟨k, e⟩
    · simp [hz, ih, isK, isL]
    · fin_cases k <;> cases e <;> simp [hz, ih, isK, isL, eps] <;> ring

lemma hz_q (u : List Lt) : (2 : ℤ) ∣ (hz u).2.1 - u.countP (isK 1) := by
  induction u with
  | nil => simp [hz]
  | cons x u ih =>
    rcases x with i | ⟨k, e⟩
    · simpa [hz, isK] using ih
    · fin_cases k <;> cases e <;> simp [hz, isK, eps] <;> omega

lemma hz_noP (u : List Lt) (h : u.countP (isK 0) = 0) : (2 : ℤ) ∣ (hz u).2.2 - u.countP (isK 2) := by
  induction u with
  | nil => simp [hz]
  | cons x u ih =>
    rcases x with i | ⟨k, e⟩
    · simp only [List.countP_cons, isK] at h ⊢
      simpa [hz] using ih (by simpa using h)
    · fin_cases k
      · simp [isK] at h
      · have := ih (by simpa [isK] using h)
        simpa [hz, isK] using this
      · have := ih (by simpa [isK] using h)
        cases e <;> simp [hz, isK, eps] <;> omega

lemma hz_noQ (u : List Lt) (h : u.countP (isK 1) = 0) :
    (hz u).2.1 = 0 ∧ (2 : ℤ) ∣ (hz u).2.2 - u.countP (isK 2) := by
  induction u with
  | nil => simp [hz]
  | cons x u ih =>
    rcases x with i | ⟨k, e⟩
    · simp only [List.countP_cons, isK] at h ⊢
      simpa [hz] using ih (by simpa using h)
    · fin_cases k
      · have := ih (by simpa [isK] using h)
        simpa [hz, isK, this.1] using this.2
      · simp [isK] at h
      · have := ih (by simpa [isK] using h)
        refine ⟨by simpa [hz] using this.1, ?_⟩
        have h2 := this.2
        cases e <;> simp [hz, isK, eps] <;> omega

variable {full : List Lt → Prop}

lemma stats (A : Adm full) {u : List Lt} (hu : full u) (hodd : u.length % 2 = 1) :
    5 ≤ mm u ∧ mm u % 2 = 1 ∧ (mm u = 5 → u.countP (isK 2) = 1 ∧ u.countP (isL (0, true)) = 1) := by
  have h0 := A.heis u hu
  have hp := hz_p u
  have hq := hz_q u
  have hP := hz_noP u
  have hQ := hz_noQ u
  rw [h0] at hp hq hP hQ
  have hs := Nat.even_iff.1 (A.sgn u hu)
  have hle : u.countP (isK 2) ≤ u.length := List.countP_le_length
  have hm := mm_eq u
  simp only at hp hq hP hQ
  have h1 : u.countP (isK 0) ≠ 0 := fun h => by have := hP h; omega
  have h2 : u.countP (isK 1) ≠ 0 := fun h => by have := (hQ h).2; omega
  refine ⟨by omega, by omega, fun h5 => ⟨by omega, by omega⟩⟩

/-! ### Rotations -/

lemma card_rot {α : Type*} [DecidableEq α] (W : Finset (List α)) (p : α → Bool) (n : ℕ)
    (hl : ∀ u ∈ W, u.length = n) (hc : ∀ u ∈ W, u.countP p = 1) (hr : ∀ u v, u ++ v ∈ W → v ++ u ∈ W) :
    W.card = n * (W.filter fun u => u.head?.any p).card := by
  have hrot : ∀ u ∈ W, ∀ k ≤ n, u.rotate k ∈ W := by
    intro u hu k hk
    rw [List.rotate_eq_drop_append_take (by rw [hl u hu]; exact hk)]
    exact hr _ _ (by rwa [List.take_append_drop])
  rw [← card_range n, ← card_product]
  symm
  refine card_nbij' (fun x => x.2.rotate (n - x.1)) (fun u => (u.findIdx p, u.rotate (u.findIdx p))) ?_ ?_ ?_ ?_
  · rintro ⟨k, w⟩ h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_filter] at h ⊢
    exact hrot w h.2.1 _ (Nat.sub_le _ _)
  · intro u hu
    rw [mem_coe] at hu
    have hex : ∃ a ∈ u, p a := by
      have := hc u hu
      exact List.countP_pos_iff.1 (by omega)
    have hlt : u.findIdx p < u.length := List.findIdx_lt_length_of_exists hex
    simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_range]
    refine ⟨by rw [← hl u hu]; exact hlt, hrot u hu _ (by rw [← hl u hu]; exact hlt.le), ?_⟩
    rw [List.rotate_eq_drop_append_take hlt.le, List.drop_eq_getElem_cons hlt]
    rw [List.cons_append]
    exact List.findIdx_getElem (w := hlt)
  · rintro ⟨k, w⟩ h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_range] at h
    obtain ⟨hk, hw, hpw⟩ := h
    have hlen := hl w hw
    have hcw := hc w hw
    have hf : (w.rotate (n - k)).findIdx p = k := by
      cases w with
      | nil => simp at hpw
      | cons a l =>
        have ha : p a = true := by simpa using hpw
        have hno : ∀ b ∈ l, p b = false := by
          rw [List.countP_cons, if_pos ha] at hcw
          have h0 : l.countP p = 0 := by omega
          intro b hb
          simpa using List.countP_eq_zero.1 h0 b hb
        rw [List.length_cons] at hlen
        rw [List.rotate_eq_drop_append_take (by rw [List.length_cons]; omega)]
        obtain ⟨j, hj⟩ : ∃ j, n - k = j + 1 := ⟨n - k - 1, by omega⟩
        rw [hj, List.drop_succ_cons, List.take_succ_cons, List.findIdx_append]
        have h1 : (l.drop j).findIdx p = (l.drop j).length :=
          List.findIdx_eq_length.2 fun b hb => hno b (List.mem_of_mem_drop hb)
        rw [h1, if_neg (lt_irrefl _), List.findIdx_cons, ha, List.length_drop]
        simp; omega
    refine Prod.ext hf ?_
    simp only [hf]
    rw [List.rotate_rotate, Nat.sub_add_cancel hk.le, ← hlen, List.rotate_length]
  · intro u hu
    rw [mem_coe] at hu
    have hle : u.findIdx p ≤ n := by rw [← hl u hu]; exact List.findIdx_le_length
    simp only
    rw [List.rotate_rotate, Nat.add_sub_cancel' hle, ← hl u hu, List.rotate_length]

/-! ### The count -/

lemma winv_winv (u : List Lt) : winv (winv u) = u := by
  have : linv ∘ linv = id := by funext x; rcases x with i | ⟨k, e⟩ <;> simp [linv]
  rw [winv, winv, List.map_reverse, List.reverse_reverse, List.map_map, this, List.map_id]

lemma length_winv (u : List Lt) : (winv u).length = u.length := by simp [winv]

lemma mm_winv (u : List Lt) : mm (winv u) = mm u := by
  rw [mm, winv, List.countP_reverse, List.countP_map, mm]
  congr 1
  funext x; rcases x with i | ⟨k, e⟩ <;> rfl

open Classical in
/-- The words that begin with `P` and become 1 after one letter `R` is put in front; length `N`, four letters `P, Q`. -/
noncomputable def EE (full : List Lt → Prop) (N : ℕ) : Finset (List Lt) :=
  (words Lt N).filter fun u => full (.inr (2, true) :: u) ∧ mm u = 4 ∧ u.head? = some (.inr (0, true))

open Classical in
/-- **Lemma 5**, before reduction modulo `2^12`: the number of words with exactly five letters `P, Q, R`. -/
lemma card_five (A : Adm full) (N : ℕ) (hN : N % 2 = 0) :
    ((words Lt (N + 1)).filter fun u => full u ∧ mm u = 5).card = (N + 1) * (2 * (N * (EE full N).card)) := by
  have hodd : (N + 1) % 2 = 1 := by omega
  rw [card_rot _ (isK 2) (N + 1)]
  rotate_left
  · intro u hu; exact mem_words.1 (mem_filter.1 hu).1
  · intro u hu
    rw [mem_filter, mem_words] at hu
    exact ((stats A hu.2.1 (by rw [hu.1]; exact hodd)).2.2 hu.2.2).1
  · intro u v h
    rw [mem_filter, mem_words] at h ⊢
    refine ⟨by rw [List.length_append, add_comm, ← List.length_append]; exact h.1, A.rot _ _ h.2.1, ?_⟩
    rw [mm, List.countP_append, add_comm, ← List.countP_append]; exact h.2.2
  congr 1
  set B : Bool → Finset (List Lt) := fun e => (words Lt N).filter fun u => full (.inr (2, e) :: u) ∧ mm u = 4 with hB
  have h1 : ((words Lt (N + 1)).filter fun u => full u ∧ mm u = 5).filter (fun u => u.head?.any (isK 2)) =
      (B true).image (List.cons (.inr (2, true))) ∪ (B false).image (List.cons (.inr (2, false))) := by
    ext u
    simp only [mem_filter, mem_union, mem_image, mem_words, hB]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      cases u with
      | nil => simp at h4
      | cons x u =>
        rcases x with i | ⟨k, e⟩
        · simp [isK] at h4
        · have hk : k = 2 := by simpa [isK] using h4
          subst hk
          rw [mm_inr] at h3
          rw [List.length_cons] at h1
          cases e
          · exact Or.inr ⟨u, ⟨by omega, h2, by omega⟩, rfl⟩
          · exact Or.inl ⟨u, ⟨by omega, h2, by omega⟩, rfl⟩
    · rintro (⟨u, ⟨h1, h2, h3⟩, rfl⟩ | ⟨u, ⟨h1, h2, h3⟩, rfl⟩) <;>
        exact ⟨⟨by rw [List.length_cons, h1], h2, by rw [mm_inr, h3]⟩, by simp [isK]⟩
  have hdis : Disjoint ((B true).image (List.cons (.inr (2, true)))) ((B false).image (List.cons (.inr (2, false)))) := by
    rw [disjoint_left]
    intro u hu hu'
    obtain ⟨v, _, rfl⟩ := mem_image.1 hu
    obtain ⟨w, _, hw⟩ := mem_image.1 hu'
    simp at hw
  rw [h1, card_union_of_disjoint hdis, card_image_of_injective _ (List.cons_injective), card_image_of_injective _
    (List.cons_injective)]
  have hinv : ∀ e, ∀ u ∈ B e, winv u ∈ B (!e) := by
    intro e u hu
    simp only [hB, mem_filter, mem_words] at hu ⊢
    refine ⟨by rw [length_winv]; exact hu.1, ?_, by rw [mm_winv]; exact hu.2.2⟩
    have h2 := A.inv _ hu.2.1
    have h3 : winv (.inr (2, e) :: u) = winv u ++ [.inr (2, !e)] := by simp [winv, linv]
    rw [h3] at h2
    exact A.rot _ _ h2
  have h2 : (B false).card = (B true).card :=
    card_nbij' winv winv (fun u hu => hinv false u hu) (fun u hu => hinv true u hu)
      (fun u _ => winv_winv u) (fun u _ => winv_winv u)
  rw [h2, ← two_mul]
  congr 1
  rw [card_rot (B true) (isL (0, true)) N]
  · congr 2
    ext u
    simp only [hB, EE, mem_filter, and_assoc]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
    cases u with
    | nil => simp
    | cons x u => rcases x with i | y <;> simp [isL]
  · intro u hu; exact mem_words.1 (mem_filter.1 hu).1
  · intro u hu
    simp only [hB, mem_filter, mem_words] at hu
    have := ((stats A hu.2.1 (by rw [List.length_cons, hu.1]; exact hodd)).2.2 (by rw [mm_inr, hu.2.2])).2
    simpa [isL] using this
  · intro u v h
    simp only [hB, mem_filter, mem_words] at h ⊢
    refine ⟨by rw [List.length_append, add_comm, ← List.length_append]; exact h.1, ?_, ?_⟩
    · refine A.cen true v u ?_
      have h3 := h.2.1
      rw [← List.cons_append] at h3
      exact A.rot _ _ h3
    · rw [mm, List.countP_append, add_comm, ← List.countP_append]; exact h.2.2

open Classical in
/-- **Lemma 5.** For `n = 8 j + 5` the number of words of length `n` equal to 1 is `2^11 b` with `b` of the parity of
the number of words in `EE`. -/
theorem count_mod (A : Adm full) (j : ℕ) : ∃ b : ℕ,
    ((words Dc (8 * j + 5)).filter fun w => full (w.map und) ∧ (w.map hpart).prod = 1).card = 2 ^ 11 * b ∧
      b % 2 = (EE full (8 * j + 4)).card % 2 := by
  have h1 := sum_dec (8 * j + 5) (fun u => if full u then 1 else 0) 1
  have h2 : ((words Dc (8 * j + 5)).filter fun w => full (w.map und) ∧ (w.map hpart).prod = 1).card =
      ∑ w ∈ words Dc (8 * j + 5), (if (w.map hpart).prod = 1 then (if full (w.map und) then 1 else 0) else 0) := by
    rw [card_filter]
    refine sum_congr rfl fun w _ => ?_
    by_cases a1 : full (w.map und) <;> by_cases a2 : (w.map hpart).prod = 1 <;> simp [a1, a2]
  rw [h2, h1]
  have h3 : ∀ u ∈ words Lt (8 * j + 5), ∃ c, (if full u then 1 else 0) * dn u 1 =
      256 * (if full u ∧ mm u = 5 then 1 else 0) + 4096 * c := by
    intro u hu
    by_cases hf : full u
    · obtain ⟨h5, ho, _⟩ := stats A hf (by rw [mem_words.1 hu]; omega)
      rw [if_pos hf, one_mul, dn, if_neg (by omega)]
      by_cases h : mm u = 5
      · exact ⟨0, by rw [if_pos ⟨hf, h⟩, h]; norm_num⟩
      · refine ⟨4 ^ (mm u - 7), ?_⟩
        rw [if_neg fun h' => h h'.2, show mm u - 1 = 6 + (mm u - 7) by omega, pow_add]; norm_num
    · exact ⟨0, by simp [hf]⟩
  choose! c hc using h3
  rw [sum_congr rfl hc, sum_add_distrib, ← mul_sum, ← mul_sum, ← card_filter,
    card_five A (8 * j + 4) (by omega)]
  set E := (EE full (8 * j + 4)).card
  set S := ∑ u ∈ words Lt (8 * j + 5), c u
  refine ⟨(8 * j + 5) * (2 * j + 1) * E + 2 * S, by ring, ?_⟩
  have : (8 * j + 5) * (2 * j + 1) * E + 2 * S = E + 2 * ((8 * j * j + 9 * j + 2) * E + S) := by ring
  rw [this]; omega

end HK
