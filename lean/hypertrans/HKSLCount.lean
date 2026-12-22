import HKSLQuad
import HKSet

/-!
# Counting words equal to 1

`wc s n` is the number of words of length `n` over a finite family `s` of group elements with product 1. For a copy `y` of
the core in a group: `wc_dec` for the letters decorated by a commuting group of order 4, `wc_four` for the letters
`P, Q, R` and their inverses taken 4 times each.
-/

namespace HS

open Finset HK

variable {full : List Lt → Prop}

open Classical in
/-- **Lemma 5**, before reduction modulo `2^12`: the number of words with exactly five letters `P, Q, R`. -/
lemma card_five7 (A : Adm7 full) (N : ℕ) (hN : N % 2 = 0) :
    ((words Lt (N + 1)).filter fun u => full u ∧ mm u = 5).card = (N + 1) * (2 * (N * (EE full N).card)) := by
  have hodd : (N + 1) % 2 = 1 := by omega
  rw [card_rot _ (isK 2) (N + 1)]
  rotate_left
  · intro u hu; exact mem_words.1 (mem_filter.1 hu).1
  · intro u hu
    rw [mem_filter, mem_words] at hu
    exact ((A.stat _ hu.2.1 (by rw [hu.1]; exact hodd)).2.2 hu.2.2).1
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
    have := ((A.stat _ hu.2.1 (by rw [List.length_cons, hu.1]; exact hodd)).2.2 (by rw [mm_inr, hu.2.2])).2
    simpa [isL] using this
  · intro u v h
    simp only [hB, mem_filter, mem_words] at h ⊢
    refine ⟨by rw [List.length_append, add_comm, ← List.length_append]; exact h.1, ?_, ?_⟩
    · refine A.cen true v u ?_
      have h3 := h.2.1
      rw [← List.cons_append] at h3
      exact A.rot _ _ h3
    · rw [mm, List.countP_append, add_comm, ← List.countP_append]; exact h.2.2

/-- The weighted count. -/
theorem count_weight (g : ℕ → ℕ) (M : ℕ) (h7 : ∀ m, 7 ≤ m → M ∣ g m) (h16 : M ∣ 16 * g 5) (j : ℕ) :
    (letI := Classical.decPred full7
     ∑ u ∈ words Lt (8 * j + 5), if full7 u then g (mm u) else 0) ≡ 8 * g 5 * cnt j [MOD M] := by
  classical
  have h5 := card_five7 adm7 (8 * j + 4) (by omega)
  have hE := EE7_mod j
  set E := (EE full7 (8 * j + 4)).card
  have h1 : (∑ u ∈ words Lt (8 * j + 5), if full7 u then g (mm u) else 0) ≡
      ∑ u ∈ words Lt (8 * j + 5), g 5 * (if full7 u ∧ mm u = 5 then 1 else 0) [MOD M] := by
    rw [Nat.modEq_iff_dvd]
    push_cast
    rw [← sum_sub_distrib]
    refine dvd_sum fun u hu => ?_
    by_cases hf : full7 u
    · obtain ⟨a1, a2, _⟩ := stat7 hf (by rw [mem_words.1 hu]; omega)
      by_cases h : mm u = 5
      · simp [hf, h]
      · simp only [hf, h, and_false, if_true, if_false, mul_zero, zero_sub, dvd_neg]
        exact_mod_cast h7 _ (by omega)
    · simp [hf]
  have h2 : ∑ u ∈ words Lt (8 * j + 5), g 5 * (if full7 u ∧ mm u = 5 then 1 else 0) =
      8 * g 5 * ((8 * j + 5) * (2 * j + 1) * E) := by
    rw [← mul_sum, ← card_filter, show 8 * j + 5 = 8 * j + 4 + 1 from rfl, h5]; ring
  have h3 : (8 * j + 5) * (2 * j + 1) * E ≡ cnt j [MOD 2] := by
    have : (8 * j + 5) * (2 * j + 1) * E = E + 2 * ((8 * j * j + 9 * j + 2) * E) := by ring
    rw [this, Nat.ModEq, Nat.add_mul_mod_self_left]; exact hE
  have h4 : 8 * g 5 * ((8 * j + 5) * (2 * j + 1) * E) ≡ 8 * g 5 * cnt j [MOD M] :=
    (h3.mul_left' (8 * g 5)).of_dvd (by rw [show 8 * g 5 * 2 = 16 * g 5 by ring]; exact h16)
  have h5 := h1
  rw [h2] at h5
  convert h5.trans h4

/-! ### Families of group elements -/

variable {L : Type*} [Group L] [DecidableEq L]

/-- The number of words of length `n` over the family `s` with product 1. -/
def wc {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → L) (n : ℕ) : ℕ :=
  ((words ι n).filter fun w => (w.map s).prod = 1).card

lemma wc_equiv {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (s : κ → L) (n : ℕ) :
    wc (fun i => s (e i)) n = wc s n := by
  refine card_bij (fun w _ => w.map e) ?_ (fun _ _ _ _ h => List.map_injective_iff.2 e.injective h) ?_
  · intro w hw
    rw [mem_filter, mem_words] at hw ⊢
    exact ⟨by rw [List.length_map]; exact hw.1, by rw [List.map_map]; exact hw.2⟩
  · intro w hw
    rw [mem_filter, mem_words] at hw
    have h1 : (w.map e.symm).map e = w := by rw [List.map_map]; simp
    refine ⟨w.map e.symm, mem_filter.2 ⟨mem_words.2 (by rw [List.length_map]; exact hw.1), ?_⟩, h1⟩
    rw [← hw.2, ← h1, List.map_map, List.map_map, List.map_map]; simp [Function.comp_def]

lemma card_fun {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → L) (n : ℕ) :
    Fintype.card {w : Fin n → ι // (List.ofFn fun i => s (w i)).prod = 1} = wc s n := by
  rw [Fintype.card_subtype]
  refine card_bij (fun w _ => List.ofFn w) ?_ (fun _ _ _ _ h => List.ofFn_injective h) ?_
  · intro w hw
    rw [mem_filter] at hw ⊢
    exact ⟨mem_words.2 List.length_ofFn, by rw [List.map_ofFn]; exact hw.2⟩
  · intro l hl
    rw [mem_filter, mem_words] at hl
    obtain ⟨rfl, hl⟩ := hl
    refine ⟨l.get, mem_filter.2 ⟨mem_univ _, ?_⟩, List.ofFn_get l⟩
    rw [← hl]
    congr 1
    conv_rhs => rw [← List.ofFn_get l, List.map_ofFn]
    rfl

lemma cogrowth_eq_wc (S : Finset L) (n : ℕ) : cogrowth S n = wc (fun g : S => (g : L)) n := card_fun _ n

lemma cogrowth_image {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → L} (hs : Function.Injective s) (n : ℕ) :
    cogrowth (univ.image s) n = wc s n := by
  let e : ι ≃ (univ.image s : Finset L) := Equiv.ofBijective (fun i => ⟨s i, mem_image_of_mem _ (mem_univ _)⟩)
    ⟨fun i j h => hs (congrArg Subtype.val h), fun ⟨g, hg⟩ => by
      obtain ⟨i, _, rfl⟩ := mem_image.1 hg; exact ⟨i, rfl⟩⟩
  rw [cogrowth_eq_wc, ← wc_equiv e]; rfl

/-! ### Copies of the core in a group -/

lemma blk7_injective : ∀ a b : Lt, blk7 a = blk7 b → a = b := by decide

/-- A copy of the core. -/
def IsCore (y : Lt → L) : Prop := ∀ u : List Lt, (u.map y).prod = 1 ↔ full7 u

section core
variable {y : Lt → L} (hy : IsCore y)
include hy

omit [DecidableEq L] in
lemma IsCore.inv (a : Lt) : y (linv a) = (y a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one]
  have := (hy [linv a, a]).2 (by rw [full7]; simpa using blk7_linv a)
  simpa using this

omit [DecidableEq L] in
lemma IsCore.injective : Function.Injective y := by
  intro a b h
  have h1 := (hy [linv a, b]).1 (by simp [hy.inv, h])
  rw [full7] at h1
  have h2 : blk7 (linv a) * blk7 b = 1 := by simpa using h1
  have h3 := mul_eq_one_comm.1 (blk7_linv a)
  refine blk7_injective a b ?_
  calc blk7 a = blk7 a * (blk7 (linv a) * blk7 b) := by rw [h2, mul_one]
    _ = _ := by rw [← mul_assoc, h3, one_mul]

/-- The letters `P, Q, R` and their inverses four times each. -/
theorem IsCore.wc_four (j : ℕ) : wc (fun x : Dc => y (und x)) (8 * j + 5) ≡ 2 ^ 13 * cnt j [MOD 2 ^ 14] := by
  classical
  have h1 := count_weight (fun m => 4 ^ m) (2 ^ 14)
    (fun m hm => by rw [show (2 : ℕ) ^ 14 = 4 ^ 7 by norm_num]; exact pow_dvd_pow 4 hm) (by norm_num) j
  have h2 : wc (fun x : Dc => y (und x)) (8 * j + 5) =
      ∑ u ∈ words Lt (8 * j + 5), if full7 u then 4 ^ mm u else 0 := by
    have h3 : wc (fun x : Dc => y (und x)) (8 * j + 5) = ∑ h : HH, ∑ w ∈ words Dc (8 * j + 5),
        (if (w.map hpart).prod = h then (if full7 (w.map und) then 1 else 0) else 0) := by
      rw [wc, card_filter, sum_comm]
      refine sum_congr rfl fun w _ => ?_
      rw [sum_ite_eq, if_pos (mem_univ _)]
      refine if_congr ?_ rfl rfl
      rw [← hy, List.map_map]; rfl
    rw [h3, sum_congr rfl fun h _ => sum_dec (8 * j + 5) (fun u => if full7 u then 1 else 0) h, sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [← mul_sum]
    have h4 : ∑ h : HH, dn u h = 4 ^ mm u := by
      by_cases h0 : mm u = 0
      · simp [dn, h0]
      · simp only [dn, if_neg h0, sum_const, card_univ, card_HH, smul_eq_mul]
        rw [← pow_succ']; congr 1; omega
    rw [h4]; split_ifs <;> simp
  rw [h2]
  refine Nat.ModEq.trans ?_ (h1.trans ?_)
  · convert Nat.ModEq.refl _
  · norm_num; rfl

/-- The decorated letters. -/
def dec (y : Lt → L) (d : HH →* L) (x : Dc) : L := y (und x) * d (hpart x)

omit hy [DecidableEq L] in
lemma prod_dec {d : HH →* L} (hc : ∀ a h, Commute (y a) (d h)) (w : List Dc) :
    (w.map (dec y d)).prod = ((w.map und).map y).prod * d (w.map hpart).prod := by
  induction w with
  | nil => simp
  | cons x w ih =>
    have h1 : Commute (d (hpart x)) ((w.map und).map y).prod := by
      refine Commute.list_prod_right _ _ fun z hz => ?_
      obtain ⟨a, _, rfl⟩ := List.mem_map.1 hz
      exact (hc a _).symm
    simp only [List.map_cons, List.prod_cons, ih, map_mul, dec]
    rw [mul_assoc, ← mul_assoc (d (hpart x)), h1.eq]; simp only [mul_assoc]

/-- The decorated letters: the count. -/
theorem IsCore.wc_dec {d : HH →* L} (hc : ∀ a h, Commute (y a) (d h))
    (hd : ∀ (u : List Lt) h, (u.map y).prod * d h = 1 → h = 1) (j : ℕ) :
    wc (dec y d) (8 * j + 5) ≡ 2 ^ 11 * cnt j [MOD 2 ^ 12] := by
  classical
  have h1 := count_weight (fun m => 4 ^ (m - 1)) (2 ^ 12)
    (fun m hm => by rw [show (2 : ℕ) ^ 12 = 4 ^ 6 by norm_num]; exact pow_dvd_pow 4 (by omega)) (by norm_num) j
  have h2 : wc (dec y d) (8 * j + 5) = ∑ u ∈ words Lt (8 * j + 5), if full7 u then 4 ^ (mm u - 1) else 0 := by
    have h3 : wc (dec y d) (8 * j + 5) = ∑ w ∈ words Dc (8 * j + 5),
        (if (w.map hpart).prod = 1 then (if full7 (w.map und) then 1 else 0) else 0) := by
      rw [wc, card_filter]
      refine sum_congr rfl fun w _ => ?_
      rw [prod_dec hc]
      by_cases a2 : (w.map hpart).prod = 1
      · rw [if_pos a2, a2, map_one, mul_one]; exact if_congr (hy _) rfl rfl
      · rw [if_neg a2, if_neg fun h => a2 (hd _ _ h)]
    rw [h3, sum_dec (8 * j + 5) (fun u => if full7 u then 1 else 0) 1]
    refine sum_congr rfl fun u hu => ?_
    by_cases hf : full7 u
    · have := (stat7 hf (by rw [mem_words.1 hu]; omega)).1
      rw [if_pos hf, if_pos hf, one_mul, dn, if_neg (by omega)]
    · simp [hf]
  rw [h2]
  refine Nat.ModEq.trans ?_ (h1.trans ?_)
  · convert Nat.ModEq.refl _
  · norm_num; rfl

lemma IsCore.dec_injective {d : HH →* L} (hc : ∀ a h, Commute (y a) (d h))
    (hd : ∀ (u : List Lt) h, (u.map y).prod * d h = 1 → h = 1) : Function.Injective (dec y d) := by
  intro x x' h
  have h1 : (([und x, linv (und x')] : List Lt).map y).prod * d (hpart x * (hpart x')⁻¹) = 1 := by
    have h2 : dec y d x * (dec y d x')⁻¹ = 1 := by rw [h, mul_inv_cancel]
    rw [← h2]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hy.inv, dec, map_mul, map_inv,
      mul_inv_rev]
    have c1 := (hc (und x') (hpart x)).inv_left
    have c2 := ((hc (und x') (hpart x')).inv_left).inv_right
    rw [mul_assoc, ← mul_assoc (y (und x'))⁻¹, c1.eq, mul_assoc (d (hpart x)), c2.eq, mul_assoc]
  have h3 := hd _ _ h1
  have h4 : hpart x = hpart x' := mul_inv_eq_one.1 h3
  have h5 : und x = und x' := by
    refine hy.injective ?_
    have h6 := h
    rw [dec, dec, h4] at h6
    exact mul_right_cancel h6
  rcases x with i | ⟨a, b⟩ <;> rcases x' with i' | ⟨a', b'⟩
  · simpa [und] using h5
  · simp [und] at h5
  · simp [und] at h5
  · simp only [und, Sum.inr.injEq] at h5
    simp only [hpart] at h4
    rw [h5, h4]

lemma IsCore.dec_inv {d : HH →* L} (hc : ∀ a h, Commute (y a) (d h)) (x : Dc) :
    (dec y d x)⁻¹ = dec y d (dinv x) := by
  have hh : ∀ h : HH, h⁻¹ = h := fun h => by funext i; exact Int.units_inv_eq_self _
  have h1 : und (dinv x) = linv (und x) := by rcases x with i | ⟨⟨k, e⟩, h⟩ <;> rfl
  have h2 : hpart (dinv x) = hpart x := by rcases x with i | ⟨⟨k, e⟩, h⟩ <;> rfl
  rw [dec, dec, h1, h2, hy.inv, mul_inv_rev, ← map_inv, hh]
  exact (hc _ _).inv_left.symm.eq
end core

end HS

#print axioms HS.IsCore.wc_four
#print axioms HS.IsCore.wc_dec
