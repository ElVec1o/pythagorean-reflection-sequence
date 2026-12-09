/-
BodartLocal.lean  --  Mathlib-free (Lean core v4.13.0).  Imports BodartBox.

lamplighter_q35.tex, Lemma `lem:local`:  let d ≥ 1 and I ∩ [1,d-1] = J ∩ [1,d-1].  Then
    r_I(n) = r_J(n)  for n ≤ 2d+1,     r_I(2d+2) - r_J(2d+2) = -(d+1)(χ_I(d) - χ_J(d)),
and in particular I ↦ R_I is injective.

I, J : Int → Bool; only their values at positive integers enter (the paper's I = -I).
r_I(n) is the honest count `BodartBox.r` (see `BodartBox.counts_faithful`).

Proved:
  * `rigid_local_le`, `rigid_local_eq`: the per-element statements (which pairs (A,p) can
    change rigidity status), including the d+1 exceptional elements ({-k, d-k}, 0).
  * `special_rigid`: ({-k,d-k},0) is rigid iff d ∉ I.
  * `lemma_local_lt`, `lemma_local_eq`: the two count statements.
  * `injective`: if r_I(n) = r_J(n) for all n then I(d) = J(d) for all d ≥ 1.
-/
import BodartBox

namespace BodartLocal
open BodartQ35 BodartBox

/-! ## Rigidity depends only on the relevant differences -/

theorem CL_congr (I J : Int → Bool) (A : List Int) (i : Int)
    (h : ∀ j ∈ A, j < i → I (i - j) = J (i - j)) : CL I A i = CL J A i := by
  unfold CL
  apply ssum_congr
  intro j hj
  by_cases hji : j < i
  · rw [h j hj hji]
  · simp [hji]

theorem CR_congr (I J : Int → Bool) (A : List Int) (i : Int)
    (h : ∀ j ∈ A, i < j → I (j - i) = J (j - i)) : CR I A i = CR J A i := by
  unfold CR
  apply ssum_congr
  intro j hj
  by_cases hij : i < j
  · rw [h j hj hij]
  · simp [hij]

theorem rigid_congr (I J : Int → Bool) (A : List Int) (p : Int)
    (ha : ∀ i ∈ A, i ≤ min 0 p → ∀ j ∈ A, j < i → I (i - j) = J (i - j))
    (hb : ∀ i ∈ A, max 0 p ≤ i → ∀ j ∈ A, i < j → I (j - i) = J (j - i))
    (hc : p = 0 → ∀ i ∈ A, ∀ j ∈ A, i < j → I (j - i) = J (j - i)) :
    Rigid I A p ↔ Rigid J A p := by
  unfold Rigid
  have e1 : ∀ i ∈ A, i ≤ min 0 p → CL I A i = CL J A i :=
    fun i hi hle => CL_congr I J A i (ha i hi hle)
  have e2 : ∀ i ∈ A, max 0 p ≤ i → CR I A i = CR J A i :=
    fun i hi hle => CR_congr I J A i (hb i hi hle)
  have e3 : p = 0 → E I A = E J A := by
    intro hp
    unfold E
    apply ssum_congr
    intro i hi
    exact CR_congr I J A i (hc hp i hi)
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i hi hle => ?_, fun i hi hle => ?_, fun hp => ?_⟩
    · rw [← e1 i hi hle]; exact h1 i hi hle
    · rw [← e2 i hi hle]; exact h2 i hi hle
    · rw [← e3 hp]; exact h3 hp
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i hi hle => ?_, fun i hi hle => ?_, fun hp => ?_⟩
    · rw [e1 i hi hle]; exact h1 i hi hle
    · rw [e2 i hi hle]; exact h2 i hi hle
    · rw [e3 hp]; exact h3 hp

theorem two_le_length {A : List Int} {i j : Int} (hi : i ∈ A) (hj : j ∈ A) (hij : i < j) :
    2 ≤ A.length := by
  match A, hi, hj with
  | [x], hi, hj =>
    simp only [List.mem_singleton] at hi hj; subst hi; subst hj; exact absurd hij (Int.lt_irrefl _)
  | _ :: _ :: _, _, _ => simp

/-- the three kinds of relevant pairs i < j and their lower bounds on l(A,p) -/
theorem pair_bounds {A : List Int} {p i j : Int} (hi : i ∈ A) (hj : j ∈ A) (hij : i < j) :
    (j ≤ min 0 p → (A.length : Int) + absI p + 2 * (j - i) ≤ ell A p) ∧
    (max 0 p ≤ i → (A.length : Int) + absI p + 2 * (j - i) ≤ ell A p) ∧
    (p = 0 → (A.length : Int) + 2 * (hA A - lA A) ≤ ell A p ∧ j - i ≤ hA A - lA A) := by
  have h1 := le_hA hj
  have h2 := lA_le hi
  have h3 := hA_nonneg A
  have h4 := lA_nonpos A
  unfold ell absI
  refine ⟨fun h => by omega, fun h => by omega, fun h => by subst h; omega⟩

/-! ## Lemma lem:local, element by element -/

/-- l(A,p) ≤ 2d+1: rigidity only involves χ on [1, d-1] -/
theorem rigid_local_le (I J : Int → Bool) (d : Nat)
    (hIJ : ∀ k : Int, 1 ≤ k → k < d → I k = J k) (A : List Int) (p : Int)
    (hn : ell A p ≤ 2 * d + 1) : Rigid I A p ↔ Rigid J A p := by
  apply rigid_congr
  · intro i hi hle j hj hji
    have := (pair_bounds hj hi hji).1 hle
    have := two_le_length hj hi hji
    unfold absI at *
    exact hIJ _ (by omega) (by omega)
  · intro i hi hle j hj hij
    have := (pair_bounds hi hj hij).2.1 hle
    have := two_le_length hi hj hij
    unfold absI at *
    exact hIJ _ (by omega) (by omega)
  · intro hp i hi j hj hij
    have := (pair_bounds hi hj hij).2.2 hp
    have := two_le_length hi hj hij
    exact hIJ _ (by omega) (by omega)

/-- the d+1 exceptional elements ({-k, d-k}, 0), 0 ≤ k ≤ d -/
def special (d : Nat) : List (List Int) :=
  (List.range (d + 1)).map (fun (k : Nat) => [-(k : Int), (d : Int) - k])

theorem mem_special (d : Nat) (A : List Int) :
    A ∈ special d ↔ ∃ k : Nat, k ≤ d ∧ A = [-(k : Int), (d : Int) - k] := by
  unfold special
  rw [List.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩; rw [List.mem_range] at hk; exact ⟨k, by omega, rfl⟩
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, List.mem_range.2 (by omega), rfl⟩

/-- l(A,p) = 2d+2: rigidity only involves χ on [1, d-1], except at the special elements -/
theorem rigid_local_eq (I J : Int → Bool) (d : Nat)
    (hIJ : ∀ k : Int, 1 ≤ k → k < d → I k = J k) (A : List Int) (p : Int) (hs : Sorted A)
    (hn : ell A p = 2 * d + 2) : (Rigid I A p ↔ Rigid J A p) ∨ (p = 0 ∧ A ∈ special d) := by
  by_cases hsp : p = 0 ∧ A ∈ special d
  · exact Or.inr hsp
  · left
    -- if a relevant pair had gap ≥ d, then p = 0, |A| = 2 and A = {-k, d-k}
    have key : ∀ i ∈ A, ∀ j ∈ A, i < j → d ≤ j - i →
        (j ≤ min 0 p ∨ max 0 p ≤ i ∨ p = 0) → False := by
      intro i hi j hj hij hd hrel
      have hb := pair_bounds (p := p) hi hj hij
      have hl := two_le_length hi hj hij
      have hp0 : p = 0 := by
        rcases hrel with h | h | h
        · have := hb.1 h; unfold absI at this; omega
        · have := hb.2.1 h; unfold absI at this; omega
        · exact h
      subst hp0
      have hb3 := hb.2.2 rfl
      have hlen : A.length = 2 := by omega
      -- A = [i, j]
      match A, hs, hi, hj, hlen with
      | [x, y], hs, hi, hj, _ =>
        have hxy : x < y := (sorted_cons.1 hs).1 y (by simp)
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi hj
        have hix : i = x := by rcases hi with h | h <;> rcases hj with h' | h' <;> subst h <;> subst h' <;> omega
        have hjy : j = y := by rcases hi with h | h <;> rcases hj with h' | h' <;> subst h <;> subst h' <;> omega
        subst hix; subst hjy
        have e : ell [i, j] 0 = 2 + 2 * (max i (max j 0) - min i (min j 0)) := by
          simp [ell, hA, lA, absI]; omega
        rw [e] at hn
        apply hsp
        refine ⟨rfl, (mem_special d _).2 ⟨(-i).toNat, by omega, ?_⟩⟩
        have h1 : (((-i).toNat : Nat) : Int) = -i := Int.toNat_of_nonneg (by omega)
        rw [h1]
        congr 1
        · omega
        · congr 1; omega
    apply rigid_congr
    · intro i hi hle j hj hji
      have := (pair_bounds hj hi hji).1 hle
      have := two_le_length hj hi hji
      unfold absI at *
      refine hIJ _ (by omega) ?_
      apply Classical.byContradiction; intro hc
      exact key j hj i hi hji (by omega) (Or.inl hle)
    · intro i hi hle j hj hij
      refine hIJ _ (by omega) ?_
      apply Classical.byContradiction; intro hc
      exact key i hi j hj hij (by omega) (Or.inr (Or.inl hle))
    · intro hp i hi j hj hij
      refine hIJ _ (by omega) ?_
      apply Classical.byContradiction; intro hc
      exact key i hi j hj hij (by omega) (Or.inr (Or.inr hp))

theorem special_ell (d : Nat) {A : List Int} (h : A ∈ special d) : ell A 0 = 2 * d + 2 := by
  obtain ⟨k, hk, rfl⟩ := (mem_special d A).1 h
  simp [ell, hA, lA, absI]; omega

theorem special_sorted (d : Nat) (hd : 1 ≤ d) {A : List Int} (h : A ∈ special d) : Sorted A := by
  obtain ⟨k, hk, rfl⟩ := (mem_special d A).1 h
  refine sorted_cons.2 ⟨fun y hy => ?_, sorted_cons.2 ⟨fun y hy => by simp at hy, List.Pairwise.nil⟩⟩
  simp only [List.mem_singleton] at hy; subst hy; omega

/-- ({-k, d-k}, 0) is rigid iff d ∉ I -/
theorem special_rigid (I : Int → Bool) (d : Nat) (hd : 1 ≤ d) {A : List Int} (h : A ∈ special d) :
    Rigid I A 0 ↔ I d = false := by
  obtain ⟨k, hk, rfl⟩ := (mem_special d _).1 h
  have hlt : -(k : Int) < (d : Int) - k := by omega
  have hgt : ¬ ((d : Int) - k < -(k : Int)) := by omega
  have hdiff : (d : Int) - k - -(k : Int) = d := by omega
  have cLi : CL I [-(k : Int), (d : Int) - k] (-(k : Int)) = 0 := by
    simp [CL, ssum, ind, hgt]
  have cLj : CL I [-(k : Int), (d : Int) - k] ((d : Int) - k) = ind (I d) := by
    simp [CL, ssum, ind, hlt, hdiff]
  have cRi : CR I [-(k : Int), (d : Int) - k] (-(k : Int)) = ind (I d) := by
    simp [CR, ssum, ind, hlt, hdiff]
  have cRj : CR I [-(k : Int), (d : Int) - k] ((d : Int) - k) = 0 := by
    simp [CR, ssum, ind, hgt]
  have hE : E I [-(k : Int), (d : Int) - k] = ind (I d) := by
    show CR I _ (-(k : Int)) + (CR I _ ((d : Int) - k) + 0) = _
    rw [cRi, cRj]; omega
  unfold Rigid
  constructor
  · rintro ⟨_, _, h3⟩
    have := h3 rfl
    rw [hE] at this
    cases hI : I d
    · rfl
    · rw [hI] at this; simp [ind] at this
  · intro hI
    have hind : ind (I d) = 0 := by rw [hI]; rfl
    refine ⟨fun i hi _ => ?_, fun i hi _ => ?_, fun _ => ?_⟩
    · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
      rcases hi with hi | hi <;> subst hi
      · rw [cLi]
      · rw [cLj, hind]
    · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
      rcases hi with hi | hi <;> subst hi
      · rw [cRi, hind]
      · rw [cRj]
    · rw [hE, hind]

/-! ## The counts -/

theorem lemma_local_lt (I J : Int → Bool) (d : Nat)
    (hIJ : ∀ k : Int, 1 ≤ k → k < d → I k = J k) (n : Nat) (hn : n ≤ 2 * d + 1) :
    r I n = r J n := by
  unfold r
  apply List.countP_congr
  intro x hx
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (rigid_local_le I J d hIJ x.1 x.2 (by omega)).1 h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (rigid_local_le I J d hIJ x.1 x.2 (by omega)).2 h2⟩

theorem countP_split {α : Type} (p q : α → Bool) : ∀ l : List α,
    l.countP p = l.countP (fun x => p x && q x) + l.countP (fun x => p x && !q x)
  | [] => rfl
  | x :: l => by
    have := countP_split p q l
    simp only [List.countP_cons]
    cases p x <;> cases q x <;> simp <;> omega

/-- the number of exceptional elements in the box is d+1 -/
theorem count_special (d : Nat) (hd : 1 ≤ d) :
    (box (2 * d + 2)).countP (fun x => decide (x.2 = 0 ∧ x.1 ∈ special d)) = d + 1 := by
  rw [List.countP_eq_length_filter]
  have hspec_nodup : ((special d).map (fun A => (A, (0 : Int)))).Nodup := by
    unfold special
    rw [List.map_map]
    show List.Pairwise (· ≠ ·) _
    rw [List.pairwise_map]
    refine (List.nodup_range (d + 1)).imp (fun {a b} hne e => hne ?_)
    have e1 : ([-(a : Int), (d : Int) - a], (0 : Int)) = ([-(b : Int), (d : Int) - b], 0) := e
    have e2 := (List.cons.inj (Prod.mk.inj e1).1).1
    omega
  have h := nodup_length_eq (nodup_filter (fun x : List Int × Int => decide (x.2 = 0 ∧ x.1 ∈ special d))
    (box_nodup (2 * d + 2))) hspec_nodup (fun x => by
    rw [List.mem_filter, List.mem_map]
    constructor
    · rintro ⟨_, hx⟩
      have hx := of_decide_eq_true hx
      exact ⟨x.1, hx.2, by rw [← hx.1]⟩
    · rintro ⟨A, hA, rfl⟩
      refine ⟨box_complete (special_sorted d hd hA) (by rw [special_ell d hA]; omega), ?_⟩
      simpa using hA)
  rw [h, List.length_map]
  unfold special
  rw [List.length_map, List.length_range]

/-- the rigid count at length 2d+2 splits into exceptional and ordinary elements -/
theorem r_split (I : Int → Bool) (d : Nat) (hd : 1 ≤ d) :
    r I (2 * d + 2) = (if I d then 0 else d + 1) +
      (box (2 * d + 2)).countP (fun x => decide (ell x.1 x.2 = ↑(2 * d + 2) ∧ Rigid I x.1 x.2)
        && !decide (x.2 = 0 ∧ x.1 ∈ special d)) := by
  unfold r
  rw [countP_split _ (fun x => decide (x.2 = 0 ∧ x.1 ∈ special d))]
  congr 1
  have e : (box (2 * d + 2)).countP (fun x => decide (ell x.1 x.2 = ↑(2 * d + 2) ∧ Rigid I x.1 x.2)
      && decide (x.2 = 0 ∧ x.1 ∈ special d)) =
      (box (2 * d + 2)).countP (fun x => decide (x.2 = 0 ∧ x.1 ∈ special d) && !I d) := by
    apply List.countP_congr
    intro x hx
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
    constructor
    · rintro ⟨⟨_, hR⟩, h0, hA⟩
      refine ⟨⟨h0, hA⟩, ?_⟩
      obtain ⟨A, p⟩ := x
      simp only at h0 hA hR
      subst h0
      exact (special_rigid I d hd hA).1 hR
    · rintro ⟨⟨h0, hA⟩, hI⟩
      obtain ⟨A, p⟩ := x
      simp only at h0 hA ⊢
      subst h0
      exact ⟨⟨by rw [special_ell d hA]; simp, (special_rigid I d hd hA).2 hI⟩, rfl, hA⟩
  rw [e]
  cases hI : I d
  · simp only [Bool.not_false, Bool.and_true]
    rw [count_special d hd]; rfl
  · simp only [Bool.not_true, Bool.and_false, List.countP_false]; rfl

/-- **Lemma lem:local**, second statement:
    r_I(2d+2) - r_J(2d+2) = -(d+1)(χ_I(d) - χ_J(d)). -/
theorem lemma_local_eq (I J : Int → Bool) (d : Nat) (hd : 1 ≤ d)
    (hIJ : ∀ k : Int, 1 ≤ k → k < d → I k = J k) :
    (r I (2 * d + 2) : Int) - r J (2 * d + 2) =
      -((d : Int) + 1) * ((ind (I d) : Int) - ind (J d)) := by
  rw [r_split I d hd, r_split J d hd]
  have e : (box (2 * d + 2)).countP (fun x => decide (ell x.1 x.2 = ↑(2 * d + 2) ∧ Rigid I x.1 x.2)
        && !decide (x.2 = 0 ∧ x.1 ∈ special d)) =
      (box (2 * d + 2)).countP (fun x => decide (ell x.1 x.2 = ↑(2 * d + 2) ∧ Rigid J x.1 x.2)
        && !decide (x.2 = 0 ∧ x.1 ∈ special d)) := by
    apply List.countP_congr
    intro x hx
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    have hs := box_sorted hx
    constructor
    · rintro ⟨⟨hl, hR⟩, hns⟩
      rcases rigid_local_eq I J d hIJ x.1 x.2 hs (by rw [hl]; omega) with h | h
      · exact ⟨⟨hl, h.1 hR⟩, hns⟩
      · exact absurd h hns
    · rintro ⟨⟨hl, hR⟩, hns⟩
      rcases rigid_local_eq I J d hIJ x.1 x.2 hs (by rw [hl]; omega) with h | h
      · exact ⟨⟨hl, h.2 hR⟩, hns⟩
      · exact absurd h hns
  rw [e]
  cases I d <;> cases J d <;> simp [ind] <;> omega

/-- **Injectivity of I ↦ R_I** (on positive integers; with I = -I this is I = J). -/
theorem injective (I J : Int → Bool) (h : ∀ n, r I n = r J n) :
    ∀ d : Nat, 1 ≤ d → I d = J d := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro hd
    have hIJ : ∀ k : Int, 1 ≤ k → k < d → I k = J k := by
      intro k hk1 hk2
      have := ih k.toNat (by omega) (by omega)
      rwa [Int.toNat_of_nonneg (by omega)] at this
    have := lemma_local_eq I J d hd hIJ
    rw [h (2 * d + 2), Int.sub_self] at this
    cases hI : I d <;> cases hJ : J d <;> rw [hI, hJ] at this <;> simp [ind] at this <;> try rfl
    all_goals omega

end BodartLocal
