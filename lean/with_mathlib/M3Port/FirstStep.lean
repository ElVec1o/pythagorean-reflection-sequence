/-
M3FirstStep.lean  --  Mathlib-free (Lean core v4.13.0).  Imports M3ChainList.

paper2b app:M3prime, Lemma M3:lem:bulk: the first-step decomposition of chains, as an
identity between CARDINALITIES (the coefficients of the chain generating functions).

  `Sh h n m`  = the set of chains (valid lists) with first entry h, ℓ = n, γ = m;
  `cnt h n m` = its cardinality (`cnt_spec`; it is finite by `card_of_box`).

`first_step` (h even): a chain with first entry h is
  * the one-entry chain [h] (h ≠ 0; ℓ = |h| + 2[h=0] + |h|, γ = 0), or
  * h followed by a chain with first entry 0 (site cost max(|h|,0) = |h|, cut iff h = 0), or
  * h followed by a chain with first entry y = ±2a, 1 ≤ a ≤ n (site cost max(|h|,|y|), no cut),
so
  cnt h n m = [h≠0 ∧ n = eW h + |h| ∧ m = 0]
            + [eW h + |h| ≤ n ∧ [h=0] ≤ m] · cnt 0 (n - eW h - |h|) (m - [h=0])
            + Σ_{i<2n} [eW h + max(|h|,|y_i|) ≤ n] · cnt y_i (n - eW h - max(|h|,|y_i|)) m,
with y_i = ±2(⌊i/2⌋+1) (`yv`).  Also `cnt_neg`: cnt (-h) = cnt h (c ↦ -c), and `cnt_low`:
cnt h n m = 0 for n < 2|h| when h ≠ 0.
-/
import M3Port.ChainList

namespace M3

def Sh (h : Int) (n m : Nat) (L : List Int) : Prop :=
  Valid L ∧ L.head? = some h ∧ wl L = n ∧ gl L = m

theorem sh_box {h : Int} {n m : Nat} {L : List Int} (hL : Sh h n m L) : InBox n n L := by
  have b := bounds L
  exact ⟨by rw [← hL.2.2.1]; exact b.1, fun x hx => by rw [← hL.2.2.1]; exact b.2.1 x hx⟩

theorem cnt_exists (h : Int) (n m : Nat) : ∃ k, HasCard (Sh h n m) k :=
  card_of_box (Sh h n m) n n (fun _ hL => sh_box hL)

noncomputable def cnt (h : Int) (n m : Nat) : Nat := Classical.choose (cnt_exists h n m)

theorem cnt_spec (h : Int) (n m : Nat) : HasCard (Sh h n m) (cnt h n m) :=
  Classical.choose_spec (cnt_exists h n m)

theorem cnt_eq {h : Int} {n m k : Nat} (hk : HasCard (Sh h n m) k) : cnt h n m = k :=
  card_unique (cnt_spec h n m) hk

theorem valid_head_even {y : Int} {t : List Int} (h : Valid (y :: t)) : y % 2 = 0 := by
  cases t with
  | nil => exact h.1
  | cons _ _ => exact h.1

theorem valid_tail {y : Int} {t : List Int} (h : Valid (y :: t)) : Valid t := by
  cases t with
  | nil => trivial
  | cons _ _ => exact h.2

/-! ### negation -/

theorem cnt_neg (h : Int) (n m : Nat) : cnt (-h) n m = cnt h n m := by
  apply cnt_eq
  have hi := card_image negL (fun a b e => by rw [← negL_negL a, e, negL_negL]) (cnt_spec h n m)
  refine card_congr (fun L => ?_) hi
  constructor
  · rintro ⟨t, ⟨hv, hh, hw, hg⟩, rfl⟩
    have s := negL_spec t
    refine ⟨s.1.2 hv, ?_, by rw [s.2.1, hw], by rw [s.2.2, hg]⟩
    cases t with
    | nil => simp at hh
    | cons x t => simp at hh; simp [negL, hh]
  · intro ⟨hv, hh, hw, hg⟩
    have s := negL_spec (negL L)
    rw [negL_negL] at s
    refine ⟨negL L, ⟨s.1.1 hv, ?_, by rw [← s.2.1, hw], by rw [← s.2.2, hg]⟩, (negL_negL L).symm⟩
    cases L with
    | nil => simp at hh
    | cons x t => simp at hh; simp [negL, hh]

/-! ### the first-step decomposition -/

def yv (i : Nat) : Int := if i % 2 = 0 then 2 * ((i / 2 : Nat) + 1 : Int) else -(2 * ((i / 2 : Nat) + 1 : Int))

theorem yv_ne (i : Nat) : yv i ≠ 0 := by simp only [yv]; split <;> omega
theorem yv_abs (i : Nat) : (yv i).natAbs = 2 * (i / 2 + 1) := by simp only [yv]; split <;> omega
theorem yv_inj (i j : Nat) (h : yv i = yv j) : i = j := by
  simp only [yv] at h; split at h <;> split at h <;> omega

/-- every even nonzero y with |y| ≤ 2n is some y_i, i < 2n -/
theorem yv_surj (y : Int) (n : Nat) (he : y % 2 = 0) (h0 : y ≠ 0) (hb : y.natAbs ≤ n) :
    ∃ i, i < 2 * n ∧ yv i = y := by
  by_cases hp : 0 < y
  · refine ⟨2 * (y.natAbs / 2 - 1), by omega, ?_⟩
    simp only [yv]; rw [if_pos (by omega)]; omega
  · refine ⟨2 * (y.natAbs / 2 - 1) + 1, by omega, ?_⟩
    simp only [yv]; rw [if_neg (by omega)]; omega

def iv (p : Prop) [Decidable p] : Nat := if p then 1 else 0

theorem card_cond {α : Type} [DecidableEq α] (c : Prop) [Decidable c] {q : α → Prop} {k : Nat} (hq : HasCard q k) :
    HasCard (fun x => c ∧ q x) (if c then k else 0) := by
  by_cases hc : c
  · rw [if_pos hc]; exact card_congr (fun x => ⟨fun h => ⟨hc, h⟩, fun h => h.2⟩) hq
  · rw [if_neg hc]; exact card_empty (fun x h => hc h.1)

theorem card_cons (h y : Int) (n m : Nat) :
    HasCard (fun L => ∃ t, Sh y n m t ∧ L = h :: t) (cnt y n m) :=
  card_image (fun t => h :: t) (fun a b e => by simpa using e) (cnt_spec y n m)

theorem first_step (h : Int) (n m : Nat) (he : h % 2 = 0) :
    cnt h n m =
      iv (h ≠ 0 ∧ n = eW h + h.natAbs ∧ m = 0)
      + (if eW h + h.natAbs ≤ n ∧ iv (h = 0) ≤ m
          then cnt 0 (n - eW h - h.natAbs) (m - iv (h = 0)) else 0)
      + natSum (fun i => if eW h + max h.natAbs (yv i).natAbs ≤ n
          then cnt (yv i) (n - eW h - max h.natAbs (yv i).natAbs) m else 0) (2 * n) := by
  apply cnt_eq
  let pA : List Int → Prop := fun L => (h ≠ 0 ∧ n = eW h + h.natAbs ∧ m = 0) ∧ L = [h]
  let pZ : List Int → Prop := fun L => (eW h + h.natAbs ≤ n ∧ iv (h = 0) ≤ m) ∧
    ∃ t, Sh 0 (n - eW h - h.natAbs) (m - iv (h = 0)) t ∧ L = h :: t
  let pB : Nat → List Int → Prop := fun i L => (eW h + max h.natAbs (yv i).natAbs ≤ n) ∧
    ∃ t, Sh (yv i) (n - eW h - max h.natAbs (yv i).natAbs) m t ∧ L = h :: t
  have cA : HasCard pA (iv (h ≠ 0 ∧ n = eW h + h.natAbs ∧ m = 0)) :=
    card_cond _ (card_single [h] (fun _ => Iff.rfl))
  have cZ := card_cond (eW h + h.natAbs ≤ n ∧ iv (h = 0) ≤ m)
    (card_cons h 0 (n - eW h - h.natAbs) (m - iv (h = 0)))
  have cB := card_iUnion pB _
    (fun i j L hij ⟨_, t, ht, e⟩ ⟨_, t', ht', e'⟩ => by
      rw [e] at e'; simp at e'; subst e'
      have h1 := ht.2.1; have h2 := ht'.2.1; rw [h1] at h2; simp at h2
      exact hij (yv_inj i j h2))
    (fun i => card_cond _ (card_cons h (yv i) _ m)) (2 * n)
  have cZB := card_or (fun L ⟨_, t, ht, e⟩ ⟨i, _, _, t', ht', e'⟩ => by
      rw [e] at e'; simp at e'; subst e'
      have h1 := ht.2.1; have h2 := ht'.2.1; rw [h1] at h2; simp at h2
      exact yv_ne i h2.symm) cZ cB
  have cAll := card_or (fun L ⟨_, e⟩ h' => by
      rcases h' with ⟨_, t, ht, e'⟩ | ⟨i, _, _, t, ht, e'⟩ <;>
      · rw [e] at e'; simp at e'; subst e'; exact absurd ht.2.1 (by simp)) cA cZB
  rw [Nat.add_assoc]
  refine card_congr (fun L => ?_) cAll
  constructor
  · -- from the decomposition to a chain with first entry h
    rintro (⟨⟨h0, hn, hm⟩, rfl⟩ | ⟨⟨hn, hm⟩, t, ⟨hv, hh, hw, hg⟩, rfl⟩ | ⟨i, _, hn, t, ⟨hv, hh, hw, hg⟩, rfl⟩)
    · exact ⟨⟨he, h0⟩, rfl, by simp [wl, hn], by simp [gl, hm]⟩
    · cases t with
      | nil => simp at hh
      | cons y t =>
        simp at hh; subst hh
        refine ⟨⟨he, hv⟩, rfl, ?_, ?_⟩
        · simp only [wl] at hw ⊢; simp; omega
        · simp only [gl] at hg ⊢; simp only [iv] at hm hg ⊢
          by_cases h0 : h = 0 <;> simp [h0] at hm hg ⊢ <;> omega
    · cases t with
      | nil => simp at hh
      | cons y t =>
        simp at hh; subst hh
        refine ⟨⟨he, hv⟩, rfl, ?_, ?_⟩
        · simp only [wl] at hw ⊢; omega
        · simp only [gl]; rw [if_neg (fun h' => yv_ne i h'.2), hg]; omega
  · rintro ⟨hv, hh, hw, hg⟩
    cases L with
    | nil => simp at hh
    | cons x t =>
      simp at hh; subst hh
      cases t with
      | nil =>
        left
        exact ⟨⟨hv.2, by simp [wl] at hw; omega, by simp [gl] at hg; omega⟩, rfl⟩
      | cons y t =>
        right
        have hvt : Valid (y :: t) := hv.2
        have hb := bounds (y :: t)
        simp only [wl] at hw; simp only [gl] at hg
        by_cases hy : y = 0
        · subst hy
          left
          refine ⟨⟨by simp at hw; omega, ?_⟩, (0 :: t), ⟨hvt, rfl, ?_, ?_⟩, rfl⟩
          · simp only [iv]; by_cases h0 : x = 0 <;> simp [h0] at hg ⊢ <;> omega
          · simp at hw; omega
          · simp only [iv]; by_cases h0 : x = 0 <;> simp [h0] at hg ⊢ <;> omega
        · right
          have hyn : y.natAbs ≤ n := by have := hb.2.1 y (List.mem_cons_self); omega
          obtain ⟨i, hi, rfl⟩ := yv_surj y n (valid_head_even hvt) hy hyn
          refine ⟨i, hi, by omega, (yv i :: t), ⟨hvt, rfl, by omega, ?_⟩, rfl⟩
          rw [if_neg (fun h' => hy h'.2)] at hg; omega

/-- chains with first entry h ≠ 0 have ℓ ≥ 2|h| -/
theorem cnt_low (h : Int) (n m : Nat) (h0 : h ≠ 0) (hn : n < 2 * h.natAbs) : cnt h n m = 0 := by
  apply cnt_eq
  refine card_empty (fun L ⟨hv, hh, hw, _⟩ => ?_)
  cases L with
  | nil => simp at hh
  | cons x t =>
    simp at hh; subst hh
    have := eW_ge x
    cases t with
    | nil => simp [wl] at hw; omega
    | cons y t => simp only [wl] at hw; omega

end M3
