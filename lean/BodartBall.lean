/-
BodartBall.lean  --  Mathlib-free (Lean core v4.13.0).  Imports BodartLocal, BodartFaithful.

lamplighter_q35.tex, Corollary `cor:ball`:  β_{G_I,S'}(n) = 2 β_L(n) - r_I(n)  for all n
(coefficientwise form of Γ_{G_I,S'} = 2 Γ_{C_2≀Z} - R_I), and Remark `rem:sign`.

`ballG I n` counts the elements (A,p,ε) of G_I of word length ≤ n with respect to S'
(as a `countP` over the explicit finite list `lifts (box n)`; `ballG_faithful` shows it is
the number of elements of any repetition-free enumeration of that ball, and
`inBall_group` identifies the ball of the model with the ball of the presented group G_I).

Proved:
  * `cor_ball`          : ballG I n + r I n = 2 * ballL n   (all I, all n);
  * `ball_eq_of_agree`  : if I, J agree on [1, d-1] then β_{G_I}(n) = β_{G_J}(n) for
                          n ≤ 2d+1 ([B, Lemma 3.3] with d = r+1);
  * `remark_sign`       : if I, J agree on [1, d-1], d ∈ I, d ∉ J, then
                          β_{G_I}(2d+2) = β_{G_J}(2d+2) + (d+1)
                          (with d = r+1: the corrected sign "+ r + 2" of Remark rem:sign).
Not formalised here: rationality of Γ_{C_2≀Z} [Johnson] and the "rational iff" clause.
-/
import BodartLocal
import BodartFaithful

namespace BodartBall
open BodartQ35 BodartBox BodartLocal

def lifts (L : List (List Int × Int)) : List Elt :=
  L.bind (fun x => [⟨x.1, x.2, false⟩, ⟨x.1, x.2, true⟩])

/-- g lies in the ball of radius n of (G_I, S') -/
def InBall (I : Int → Bool) (n : Nat) (g : Elt) : Prop := ∃ m : Nat, m ≤ n ∧ IsWordLength I g m

open Classical in
/-- β_{G_I,S'}(n) -/
noncomputable def ballG (I : Int → Bool) (n : Nat) : Nat :=
  (lifts (box n)).countP (fun g => decide (InBall I n g))

theorem inBall_iff {I : Int → Bool} {g : Elt} {m : Nat} (n : Nat) (h : IsWordLength I g m) :
    InBall I n g ↔ m ≤ n := by
  constructor
  · rintro ⟨m', hm', h'⟩
    rw [isWordLength_unique I h h']; exact hm'
  · intro hm; exact ⟨m, hm, h⟩

/-- the ball of the model is the ball of the presented group G_I -/
theorem inBall_group (I : Int → Bool) (hsym : ∀ d, I (-d) = I d) (n : Nat) (w : List Gen) :
    (∃ m : Nat, m ≤ n ∧ BodartFaithful.IsGLength I w m) ↔ InBall I n (eval I w) := by
  constructor
  · rintro ⟨m, hm, h⟩; exact ⟨m, hm, (BodartFaithful.glength_iff I hsym w m).1 h⟩
  · rintro ⟨m, hm, h⟩; exact ⟨m, hm, (BodartFaithful.glength_iff I hsym w m).2 h⟩

/-- the contribution of one lamplighter element (A,p) -/
theorem per_elem (I : Int → Bool) (n : Nat) (A : List Int) (p : Int) (hs : Sorted A) :
    (open Classical in
      [(⟨A, p, false⟩ : Elt), ⟨A, p, true⟩].countP (fun g => decide (InBall I n g))) +
    [(A, p)].countP (fun x => decide (ell x.1 x.2 = n ∧ Rigid I x.1 x.2)) =
      2 * [(A, p)].countP (fun x => decide (ell x.1 x.2 ≤ n)) := by
  have hnn := ell_nonneg A p
  have hl : ell A p = (((ell A p).toNat : Nat) : Int) := by omega
  generalize hL : (ell A p).toNat = L at hl
  have hT := theoremA I A p hs
  by_cases hR : Rigid I A p
  · obtain ⟨h0, h1⟩ := hT.1 hR
    have c0 := inBall_iff n h0
    have c1 := inBall_iff n h1
    rw [hL] at c0 c1
    cases hb : beta I A p
    · rw [hb] at c0 c1
      simp only [Bool.not_false] at c1
      simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq, c0, c1]
      rw [hl]
      by_cases h2 : L ≤ n <;> by_cases h3 : L + 1 ≤ n <;> by_cases h4 : L = n <;>
        simp [h2, h3, h4, hR] <;> omega
    · rw [hb] at c0 c1
      simp only [Bool.not_true] at c1
      simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq, c0, c1]
      rw [hl]
      by_cases h2 : L ≤ n <;> by_cases h3 : L + 1 ≤ n <;> by_cases h4 : L = n <;>
        simp [h2, h3, h4, hR] <;> omega
  · have c0 := inBall_iff n (hT.2 hR false)
    have c1 := inBall_iff n (hT.2 hR true)
    rw [hL] at c0 c1
    simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq, c0, c1]
    rw [hl]
    by_cases h2 : L ≤ n <;> by_cases h4 : L = n <;> simp [h2, h4, hR] <;> omega

theorem sum_identity (I : Int → Bool) (n : Nat) : ∀ L : List (List Int × Int),
    (∀ x ∈ L, Sorted x.1) →
    (open Classical in (lifts L).countP (fun g => decide (InBall I n g))) +
      L.countP (fun x => decide (ell x.1 x.2 = n ∧ Rigid I x.1 x.2)) =
      2 * L.countP (fun x => decide (ell x.1 x.2 ≤ n))
  | [], _ => rfl
  | x :: L, hs => by
    have ih := sum_identity I n L (fun y hy => hs y (List.mem_cons_of_mem _ hy))
    have he := per_elem I n x.1 x.2 (hs x (List.mem_cons_self _ _))
    have hb : lifts (x :: L) = [(⟨x.1, x.2, false⟩ : Elt), ⟨x.1, x.2, true⟩] ++ lifts L := rfl
    have hx : x :: L = [(x.1, x.2)] ++ L := rfl
    rw [hb, List.countP_append, hx, List.countP_append, List.countP_append]
    omega

/-- **Corollary cor:ball**: β_{G_I,S'}(n) + r_I(n) = 2 β_L(n), i.e.
    β_{G_I,S'}(n) = 2 β_L(n) - r_I(n), for every I and n. -/
theorem cor_ball (I : Int → Bool) (n : Nat) : ballG I n + r I n = 2 * ballL n :=
  sum_identity I n (box n) (fun _ hx => box_sorted hx)

theorem cor_ball_int (I : Int → Bool) (n : Nat) :
    (ballG I n : Int) = 2 * (ballL n : Int) - (r I n : Int) := by
  have := cor_ball I n; omega

theorem lifts_nodup : ∀ L : List (List Int × Int), L.Nodup → (lifts L).Nodup
  | [], _ => List.Pairwise.nil
  | x :: L, h => by
    rw [List.nodup_cons] at h
    have ih := lifts_nodup L h.2
    show List.Pairwise (· ≠ ·) ([(⟨x.1, x.2, false⟩ : Elt), ⟨x.1, x.2, true⟩] ++ lifts L)
    rw [List.pairwise_append]
    refine ⟨by simp, ih, ?_⟩
    intro a ha b hb e
    unfold lifts at hb
    obtain ⟨y, hy, hb⟩ := List.mem_bind.1 hb
    have hxa : a.lamps = x.1 ∧ a.pos = x.2 := by
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> exact ⟨rfl, rfl⟩
    have hyb : b.lamps = y.1 ∧ b.pos = y.2 := by
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> exact ⟨rfl, rfl⟩
    have hxy : x = y := Prod.ext (by rw [← hxa.1, e, hyb.1]) (by rw [← hxa.2, e, hyb.2])
    exact h.1 (hxy ▸ hy)

open Classical in
/-- `ballG` is the size of the ball: any repetition-free list of the elements (sorted lamp
    set) of length ≤ n has length `ballG I n` -/
theorem ballG_faithful (I : Int → Bool) (n : Nat) (L : List Elt) (hL : L.Nodup)
    (hmem : ∀ g : Elt, g ∈ L ↔ Sorted g.lamps ∧ InBall I n g) : ballG I n = L.length := by
  have hnd := lifts_nodup (box n) (box_nodup n)
  unfold ballG
  rw [List.countP_eq_length_filter]
  apply nodup_length_eq (nodup_filter _ hnd) hL
  intro g
  rw [List.mem_filter, hmem, decide_eq_true_eq]
  constructor
  · rintro ⟨hg, hb⟩
    refine ⟨?_, hb⟩
    unfold lifts at hg
    rw [List.mem_bind] at hg
    obtain ⟨y, hy, hg⟩ := hg
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> exact box_sorted hy
  · rintro ⟨hs, hb⟩
    refine ⟨?_, hb⟩
    obtain ⟨m, hm, ⟨⟨w, hw, he⟩, _⟩⟩ := hb
    obtain ⟨A, p, ε⟩ := g
    have hlow := eval_lower I w he
    have hbox : (A, p) ∈ box n := box_complete hs (by omega)
    unfold lifts
    rw [List.mem_bind]
    refine ⟨(A, p), hbox, ?_⟩
    cases ε <;> simp

/-- [B, Lemma 3.3] recovered: if I, J agree on [1, d-1], the balls of radius ≤ 2d+1 agree -/
theorem ball_eq_of_agree (I J : Int → Bool) (d : Nat)
    (hIJ : ∀ k : Int, 1 ≤ k → k < d → I k = J k) (n : Nat) (hn : n ≤ 2 * d + 1) :
    ballG I n = ballG J n := by
  have h1 := cor_ball I n
  have h2 := cor_ball J n
  have h3 := lemma_local_lt I J d hIJ n hn
  omega

/-- **Remark rem:sign**: adding ±d to I (I, J agree on [1,d-1], d ∈ I, d ∉ J) INCREASES the
    ball of radius 2d+2 by d+1.  With d = r+1: β_{G_{I_r ∪ {±(r+1)}}}(2r+4) =
    β_{G_{I_r}}(2r+4) + r + 2. -/
theorem remark_sign (I J : Int → Bool) (d : Nat) (hd : 1 ≤ d)
    (hIJ : ∀ k : Int, 1 ≤ k → k < d → I k = J k) (hI : I d = true) (hJ : J d = false) :
    ballG I (2 * d + 2) = ballG J (2 * d + 2) + (d + 1) := by
  have h1 := cor_ball I (2 * d + 2)
  have h2 := cor_ball J (2 * d + 2)
  have h3 := lemma_local_eq I J d hd hIJ
  rw [hI, hJ] at h3
  simp only [ind] at h3
  omega

end BodartBall
