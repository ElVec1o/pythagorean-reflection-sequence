/-
M3ChainList.lean  --  Mathlib-free (Lean core v4.13.0).  Imports M3ChainRec, M3Card.

Chains as finite lists, for counting (paper2b app:M3prime, \S app:chains, Lemma M3:lem:bulk).

A chain of the paper is a finitely supported c : Z_{≥1} → 2Z; it is determined by its first
N(c) entries [c_1, …, c_N], the last of which is nonzero.  `Valid L` says exactly this for a
list L (even entries, last entry nonzero or L = []); `wl`, `gl` are ℓ and γ on lists.

Bridge to the chain functions of M3Chain (so counting valid lists = counting chains):
  * `list_bridge`  : Valid L → IsChainLen (ofL L) |L|, ℓ(ofL L) = wl L, γ(ofL L) = gl L;
  * `toL_spec`     : every chain c (IsChainLen c N, even entries) is ofL L on indices ≥ 1 for
                     the valid list L = toL c N of length N;
  * `ofL_inj`      : two valid lists giving the same chain are equal.
Also: bounds (`bounds`: |L| ≤ wl L, |x| ≤ wl L, gl L ≤ wl L), negation (`negL_*`), and
`box_card`: lists of length ≤ K with entries in [-M, M] form a finite set, so every set of
chains with bounded weight has a cardinality (`card_of_box`).
-/
import M3Port.ChainRec
import M3Port.Card

namespace M3

def Valid : List Int → Prop
  | [] => True
  | [x] => x % 2 = 0 ∧ x ≠ 0
  | x :: y :: t => x % 2 = 0 ∧ Valid (y :: t)

def wl : List Int → Nat
  | [] => 0
  | [x] => eW x + x.natAbs
  | x :: y :: t => eW x + max x.natAbs y.natAbs + wl (y :: t)

def gl : List Int → Nat
  | [] => 0
  | [_] => 0
  | x :: y :: t => (if x = 0 ∧ y = 0 then 1 else 0) + gl (y :: t)

/-- the chain (indices ≥ 1) of a list -/
def ofL : List Int → Nat → Int
  | [], _ => 0
  | _ :: _, 0 => 0
  | x :: _, 1 => x
  | _ :: t, i + 2 => ofL t (i + 1)

/-- the list of the first N entries of a chain -/
def toL (c : Nat → Int) : Nat → List Int
  | 0 => []
  | N + 1 => c 1 :: toL (shiftC c 1) N

theorem eW_ge (x : Int) : 1 ≤ eW x ∧ x.natAbs ≤ eW x := by
  simp only [eW]; split <;> omega

/-! ### congruence of the chain weights in the values at indices ≥ 1 -/

theorem omegaL_congr {c c' : Nat → Int} (N : Nat) (h : ∀ i, 1 ≤ i → c i = c' i) :
    omegaL c N = omegaL c' N ∧ gammaC c N = gammaC c' N := by
  constructor
  · unfold omegaL
    rw [csum_congr (h := fun i => eW (c i)) (h' := fun i => eW (c' i))
        (fun i h1 _ => by simp only [h i h1]),
      csum_congr (h := fun i => if 2 ≤ i then max (c (i - 1)).natAbs (c i).natAbs else 0)
        (h' := fun i => if 2 ≤ i then max (c' (i - 1)).natAbs (c' i).natAbs else 0)
        (fun i h1 _ => by
          by_cases h2 : 2 ≤ i
          · simp only [h2, if_true, h i h1, h (i - 1) (by omega)]
          · simp [h2])]
    by_cases hN : N = 0
    · simp [hN]
    · simp [hN, h N (by omega)]
  · unfold gammaC
    apply csum_congr
    intro i h1 _
    by_cases h2 : 2 ≤ i
    · rw [h i h1, h (i - 1) (by omega)]
    · simp [h2]

theorem chainLen_congr {c c' : Nat → Int} {N : Nat} (h : ∀ i, 1 ≤ i → c i = c' i)
    (hc : IsChainLen c N) : IsChainLen c' N := by
  refine ⟨fun i hi => by rw [← h i (by omega)]; exact hc.1 i hi, ?_⟩
  rcases hc.2 with h0 | h0
  · exact Or.inl h0
  · by_cases hN : N = 0
    · exact Or.inl hN
    · exact Or.inr (by rw [← h N (by omega)]; exact h0)

/-! ### the bridge -/

theorem ofL_shift (x : Int) (t : List Int) (i : Nat) (hi : 1 ≤ i) :
    shiftC (ofL (x :: t)) 1 i = ofL t i := by
  simp only [shiftC]
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  simp [ofL]

theorem list_bridge : ∀ L : List Int, Valid L →
    IsChainLen (ofL L) L.length ∧ omegaL (ofL L) L.length = wl L ∧ gammaC (ofL L) L.length = gl L
  | [], _ => ⟨⟨fun i _ => by simp [ofL], Or.inl rfl⟩, by simp [omegaL, csum, wl],
      by simp [gammaC, csum, gl]⟩
  | x :: t, hv => by
    have hlen : IsChainLen (ofL (x :: t)) (t.length + 1) := by
      cases t with
      | nil =>
        refine ⟨fun i hi => ?_, Or.inr (by simp [ofL]; exact hv.2)⟩
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by simp at hi; omega⟩
        simp [ofL]
      | cons y t' =>
        have ih := (list_bridge (y :: t') hv.2).1
        refine ⟨fun i hi => ?_, Or.inr ?_⟩
        · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by simp at hi; omega⟩
          simp only [ofL]
          exact ih.1 (j + 1) (by simp at hi ⊢; omega)
        · simp only [List.length_cons]
          have := ih.2
          rcases this with h0 | h0
          · simp at h0
          · simp only [List.length_cons] at h0
            show ofL (x :: y :: t') (t'.length + 1 + 1) ≠ 0
            simp only [ofL]; exact h0
    refine ⟨hlen, ?_⟩
    have hs := step hlen
    have hcong := omegaL_congr t.length (ofL_shift x t)
    simp only [List.length_cons]
    rw [hs.1, hs.2, hcong.1, hcong.2]
    cases t with
    | nil => simp [ofL, omegaL, gammaC, csum, wl, gl]; try exact hv.2
    | cons y t' =>
      have ih := list_bridge (y :: t') hv.2
      rw [ih.2.1, ih.2.2]
      simp [ofL, wl, gl]

theorem toL_length (c : Nat → Int) : ∀ N, (toL c N).length = N
  | 0 => rfl
  | N + 1 => by simp [toL, toL_length _ N]

theorem toL_spec : ∀ (N : Nat) (c : Nat → Int), IsChainLen c N → (∀ i, c i % 2 = 0) →
    Valid (toL c N) ∧ ∀ i, 1 ≤ i → ofL (toL c N) i = c i
  | 0, c, h, _ => ⟨trivial, fun i hi => by simp [toL, ofL]; exact (h.1 i (by omega)).symm⟩
  | N + 1, c, h, he => by
    have hs := chainLen_shift h
    have ih := toL_spec N (shiftC c 1) hs (fun i => he (i + 1))
    constructor
    · cases N with
      | zero =>
        simp only [toL]
        refine ⟨he 1, ?_⟩
        rcases h.2 with h0 | h0
        · omega
        · exact h0
      | succ N' =>
        simp only [toL] at ih ⊢
        exact ⟨he 1, ih.1⟩
    · intro i hi
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      cases j with
      | zero => simp [toL, ofL]
      | succ j =>
        simp only [toL, ofL]
        rw [ih.2 (j + 1) (by omega)]
        simp only [shiftC]

theorem ofL_inj : ∀ (L L' : List Int), Valid L → Valid L' →
    (∀ i, 1 ≤ i → ofL L i = ofL L' i) → L = L'
  | L, L', hv, hv', h => by
    have b1 := (list_bridge L hv).1
    have b2 := chainLen_congr (fun i hi => (h i hi).symm) (list_bridge L' hv').1
    have hl : L.length = L'.length := chainLen_unique b1 b2 |>.symm ▸ rfl
    clear b1 b2
    induction L generalizing L' with
    | nil => cases L' with
      | nil => rfl
      | cons _ _ => simp at hl
    | cons x t ih =>
      cases L' with
      | nil => simp at hl
      | cons x' t' =>
        have hx : x = x' := by have := h 1 (by omega); simpa [ofL] using this
        subst hx
        have hvt : Valid t := by cases t with
          | nil => trivial
          | cons _ _ => exact hv.2
        have hvt' : Valid t' := by cases t' with
          | nil => trivial
          | cons _ _ => exact hv'.2
        have := ih t' hvt hvt' (fun i hi => by
          have := h (i + 1) (by omega)
          rw [← ofL_shift x t i hi, ← ofL_shift x t' i hi]; simpa [shiftC] using this)
          (by simpa using hl)
        rw [this]

/-! ### bounds and negation -/

theorem bounds : ∀ L : List Int,
    L.length ≤ wl L ∧ (∀ x, x ∈ L → x.natAbs ≤ wl L) ∧ gl L ≤ wl L
  | [] => ⟨by simp, fun x hx => absurd hx (List.not_mem_nil), by simp [gl]⟩
  | [x] => by
    have := eW_ge x
    refine ⟨by simp [wl]; omega, fun y hy => ?_, by simp [gl]⟩
    simp at hy; subst hy; simp [wl]; try omega
  | x :: y :: t => by
    have ih := bounds (y :: t)
    have := eW_ge x
    refine ⟨by simp only [List.length_cons, wl] at ih ⊢; omega, fun z hz => ?_, ?_⟩
    · rcases List.mem_cons.1 hz with e | e
      · subst e; simp only [wl]; omega
      · have := ih.2.1 z e; simp only [wl]; omega
    · simp only [gl, wl]
      have : (if x = 0 ∧ y = 0 then 1 else 0) ≤ eW x := by split <;> omega
      have := ih.2.2
      omega

def negL (L : List Int) : List Int := L.map (fun x => -x)

theorem negL_spec : ∀ L : List Int, (Valid (negL L) ↔ Valid L) ∧ wl (negL L) = wl L ∧ gl (negL L) = gl L
  | [] => ⟨Iff.rfl, rfl, rfl⟩
  | [x] => by
    refine ⟨by simp [negL, Valid]; try omega, ?_, rfl⟩
    simp [negL, wl, eW]; try omega
  | x :: y :: t => by
    have ih := negL_spec (y :: t)
    simp only [negL, List.map] at ih ⊢
    refine ⟨?_, ?_, ?_⟩
    · simp only [Valid]; rw [ih.1]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    · simp only [wl]; rw [ih.2.1]
      have : eW (-x) = eW x := by simp only [eW]; split <;> split <;> omega
      rw [this]; omega
    · simp only [gl]; rw [ih.2.2]
      have : (-x = 0 ∧ -y = 0) ↔ (x = 0 ∧ y = 0) := by omega
      by_cases h : x = 0 ∧ y = 0
      · rw [if_pos (this.2 h), if_pos h]
      · rw [if_neg (fun h' => h (this.1 h')), if_neg h]

theorem negL_negL (L : List Int) : negL (negL L) = L := by
  induction L with
  | nil => rfl
  | cons x t ih => simp only [negL, List.map] at ih ⊢; rw [ih, Int.neg_neg]

/-! ### finiteness -/

/-- lists of length ≤ K with entries in [-M, M] -/
def InBox (K M : Nat) (L : List Int) : Prop := L.length ≤ K ∧ ∀ x, x ∈ L → x.natAbs ≤ M

theorem box_card (M : Nat) : ∀ K, ∃ k, HasCard (InBox K M) k
  | 0 => ⟨1, card_single [] (fun L => by
      cases L with
      | nil => simp [InBox]
      | cons x t => simp [InBox])⟩
  | K + 1 => by
    obtain ⟨k, hk⟩ := box_card M K
    let p : Nat → List Int → Prop := fun i L => ∃ t, InBox K M t ∧ L = ((i : Int) - M) :: t
    have hu := card_iUnion p (fun _ => k)
      (fun i j L hij ⟨t, _, e⟩ ⟨t', _, e'⟩ => by rw [e] at e'; simp at e'; omega)
      (fun i => card_image (fun t => ((i : Int) - M) :: t) (fun a b e => by simpa using e) hk)
      (2 * M + 1)
    have h0 := card_single (p := fun L : List Int => L = []) [] (fun _ => Iff.rfl)
    have hall := card_or (fun L h1 ⟨i, _, t, _, e⟩ => by rw [h1] at e; simp at e) h0 hu
    refine ⟨_, card_congr (fun L => ?_) hall⟩
    constructor
    · rintro (rfl | ⟨i, hi, t, ht, rfl⟩)
      · exact ⟨by simp, fun x hx => absurd hx (List.not_mem_nil)⟩
      · refine ⟨by simp; exact ht.1, fun x hx => ?_⟩
        rcases List.mem_cons.1 hx with e | e
        · subst e; omega
        · exact ht.2 x e
    · rintro ⟨hl, hx⟩
      cases L with
      | nil => exact Or.inl rfl
      | cons x t =>
        right
        have hxM := hx x (List.mem_cons_self)
        refine ⟨(x + M).toNat, by omega, t, ⟨by simp at hl; omega,
          fun y hy => hx y (List.mem_cons_of_mem x hy)⟩, by congr 1; omega⟩

/-- every predicate on lists confined to a box has a cardinality -/
theorem card_of_box (p : List Int → Prop) (K M : Nat) (h : ∀ L, p L → InBox K M L) :
    ∃ k, HasCard p k := by
  obtain ⟨k, l, hl, hm, _⟩ := box_card M K
  have : DecidablePred p := fun L => Classical.propDecidable (p L)
  exact ⟨_, card_of_superset l hl (fun L hp => (hm L).2 (h L hp))⟩

end M3
