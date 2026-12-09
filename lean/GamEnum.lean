/-
GamEnum.lean  --  core Lean 4 (v4.13.0); imports `BodartRationalSeries` and `GamSeries`.

gamma.tex, Proposition `prop:rational`, step "Counting", the combinatorial half: explicit
duplicate-free enumerations of the hull data, by cost, and the four counting recurrences that
`GamSeries.series_identity` consumes.  No group theory here; `GamCode` links the codes to `Γ⁺`.

Data.  Lamp values are integers; one lamp costs `wt y = |y|` for `y ≠ 0` and `wt 0 = 2`.
  * a TAIL is a list of even lamps whose last entry is non-zero (or the empty list)
    (`isTail`; `isNT` = non-empty tail);
  * a SIDE is a list of odd lamps followed by a tail (`isSide`; `isSP` = at least one odd lamp).
A side, read from the vertex 0 outwards, is the list of lamps on the hull edges on one side of 0:
the travel edges (odd lamps) first, then the extension of the hull beyond the travel interval.
A CODE is a pair (A, B) of sides (A to the right of 0, B to the left) with at most one of them
containing odd lamps: `validCode (A,B) := (isSide A ∧ isTail B) ∨ (isTail A ∧ isSP B)`.

Proved: enumerators `tl`, `ntl`, `spl`, `sd`, `codes` with membership specs
(`tl_spec`, …, `codes_spec`: member ↔ valid ∧ cost = n), duplicate-freeness (`…_pw`), and
  tC n = [n=0] + ntC n,   ntC = E'·tC + z²·ntC,   PC = O·SC,   SC = tC + PC,
  #codes(n) = (SC·tC + tC·PC)(n)        (`count_codes`),
hence `codes_series`: Den · #codes = Num (from `GamSeries.series_identity`).
No `sorry`, no `native_decide`, no new axioms.
-/
import GamSeries

namespace GamEnum

open BodartRational GamSeries

/-! ## costs and shapes -/

def wt (y : Int) : Nat := if y = 0 then 2 else y.natAbs

def cost : List Int → Nat
  | [] => 0
  | y :: l => wt y + cost l

theorem wt_pos (y : Int) : 1 ≤ wt y := by unfold wt; split <;> omega

def isNT : List Int → Prop
  | [] => False
  | y :: l => (y % 2 = 0 ∧ y ≠ 0 ∧ (l = [] ∨ isNT l)) ∨ (y = 0 ∧ isNT l)

def isTail (l : List Int) : Prop := l = [] ∨ isNT l

def isSP : List Int → Prop
  | [] => False
  | y :: l => y % 2 = 1 ∧ (isTail l ∨ isSP l)

def isSide (l : List Int) : Prop := isTail l ∨ isSP l

def validCode (p : List Int × List Int) : Prop :=
  (isSide p.1 ∧ isTail p.2) ∨ (isTail p.1 ∧ isSP p.2)

theorem tail_not_sp {l : List Int} (h1 : isTail l) (h2 : isSP l) : False := by
  cases l with
  | nil => exact h2
  | cons y r =>
    rcases h1 with h | h
    · exact List.noConfusion h
    · have := h2.1
      rcases h with h | h <;> omega

/-! ## letters -/

def evL (c : Nat) : List Int := if c % 2 = 0 ∧ 2 ≤ c then [(c : Int), -(c : Int)] else []
def odL (c : Nat) : List Int := if c % 2 = 1 then [(c : Int), -(c : Int)] else []

theorem mem_evL {c : Nat} {y : Int} : y ∈ evL c ↔ y % 2 = 0 ∧ y ≠ 0 ∧ y.natAbs = c := by
  unfold evL
  split
  · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]; omega
  · simp only [List.not_mem_nil, false_iff]; omega

theorem mem_odL {c : Nat} {y : Int} : y ∈ odL c ↔ y % 2 = 1 ∧ y.natAbs = c := by
  unfold odL
  split
  · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]; omega
  · simp only [List.not_mem_nil, false_iff]; omega

theorem pw_evL (c : Nat) : (evL c).Pairwise (· ≠ ·) := by
  unfold evL; split
  · rw [List.pairwise_pair]; omega
  · exact List.Pairwise.nil

theorem pw_odL (c : Nat) : (odL c).Pairwise (· ≠ ·) := by
  unfold odL; split
  · rw [List.pairwise_pair]; omega
  · exact List.Pairwise.nil

theorem len_evL (c : Nat) : ((evL c).length : Int) = Ep c := by
  unfold evL Ep; split <;> rfl

theorem len_odL (c : Nat) : ((odL c).length : Int) = Od c := by
  unfold odL Od; split <;> rfl

/-! ## generic list tools -/

def rb {α : Type} (F : Nat → List α) : Nat → List α
  | 0 => []
  | n + 1 => rb F n ++ F n

theorem mem_rb {α : Type} {F : Nat → List α} {x : α} :
    ∀ {n : Nat}, x ∈ rb F n ↔ ∃ c, c < n ∧ x ∈ F c
  | 0 => by simp [rb]
  | n + 1 => by
    simp only [rb, List.mem_append, mem_rb]
    constructor
    · rintro (⟨c, hc, h⟩ | h)
      · exact ⟨c, by omega, h⟩
      · exact ⟨n, by omega, h⟩
    · rintro ⟨c, hc, h⟩
      by_cases e : c = n
      · subst e; exact Or.inr h
      · exact Or.inl ⟨c, by omega, h⟩

theorem length_rb {α : Type} (F : Nat → List α) :
    ∀ n, ((rb F n).length : Int) = fsum (fun c => ((F c).length : Int)) n
  | 0 => rfl
  | n + 1 => by
    simp only [rb, List.length_append, fsum]
    rw [← length_rb F n]; omega

theorem rb_congr {α : Type} {F G : Nat → List α} :
    ∀ {n : Nat}, (∀ c, c < n → F c = G c) → rb F n = rb G n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [rb]
    rw [rb_congr (fun c hc => h c (by omega)), h n (by omega)]

theorem pw_rb {α : Type} {F : Nat → List α} (key : α → Nat)
    (hF : ∀ c, (F c).Pairwise (· ≠ ·)) (hk : ∀ c x, x ∈ F c → key x = c) :
    ∀ n, (rb F n).Pairwise (· ≠ ·)
  | 0 => List.Pairwise.nil
  | n + 1 => by
    simp only [rb]
    rw [List.pairwise_append]
    refine ⟨pw_rb key hF hk n, hF n, fun a ha b hb e => ?_⟩
    obtain ⟨c, hc, ha'⟩ := mem_rb.1 ha
    have h1 := hk c a ha'
    have h2 := hk n b hb
    rw [e] at h1; omega

/-- prefix each list of `L` by each letter of `l` -/
def pre (l : List Int) (L : List (List Int)) : List (List Int) := l.bind (fun y => L.map (y :: ·))

theorem mem_pre {l : List Int} {L : List (List Int)} {x : List Int} :
    x ∈ pre l L ↔ ∃ y, y ∈ l ∧ ∃ r, r ∈ L ∧ x = y :: r := by
  unfold pre
  simp only [List.mem_bind, List.mem_map]
  constructor
  · rintro ⟨y, hy, r, hr, rfl⟩; exact ⟨y, hy, r, hr, rfl⟩
  · rintro ⟨y, hy, r, hr, rfl⟩; exact ⟨y, hy, r, hr, rfl⟩

theorem length_pre (l : List Int) (L : List (List Int)) :
    (pre l L).length = l.length * L.length := by
  induction l with
  | nil => simp [pre]
  | cons y l ih =>
    unfold pre at *
    rw [List.bind_cons, List.length_append, List.length_map, ih, List.length_cons,
      Nat.succ_mul]
    omega

theorem pw_pre {l : List Int} {L : List (List Int)} (hl : l.Pairwise (· ≠ ·))
    (hL : L.Pairwise (· ≠ ·)) : (pre l L).Pairwise (· ≠ ·) := by
  unfold pre
  rw [List.pairwise_bind]
  refine ⟨fun y _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    exact hL.imp (fun h e => h (List.cons.inj e).2)
  · refine hl.imp (fun hne x hx z hz e => ?_)
    rw [List.mem_map] at hx hz
    obtain ⟨r, _, rfl⟩ := hx
    obtain ⟨r', _, rfl⟩ := hz
    exact hne (List.cons.inj e).1

def prodL (A B : List (List Int)) : List (List Int × List Int) :=
  A.bind (fun a => B.map (fun b => (a, b)))

theorem mem_prodL {A B : List (List Int)} {p : List Int × List Int} :
    p ∈ prodL A B ↔ p.1 ∈ A ∧ p.2 ∈ B := by
  unfold prodL
  simp only [List.mem_bind, List.mem_map]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨ha, hb⟩
  · rintro ⟨ha, hb⟩; exact ⟨p.1, ha, p.2, hb, rfl⟩

theorem length_prodL (A B : List (List Int)) : (prodL A B).length = A.length * B.length := by
  induction A with
  | nil => simp [prodL]
  | cons a A ih =>
    unfold prodL at *
    rw [List.bind_cons, List.length_append, List.length_map, ih, List.length_cons, Nat.succ_mul]
    omega

theorem pw_prodL {A B : List (List Int)} (hA : A.Pairwise (· ≠ ·)) (hB : B.Pairwise (· ≠ ·)) :
    (prodL A B).Pairwise (· ≠ ·) := by
  unfold prodL
  rw [List.pairwise_bind]
  refine ⟨fun a _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    exact hB.imp (fun h e => h (congrArg Prod.snd e))
  · refine hA.imp (fun hne x hx z hz e => ?_)
    rw [List.mem_map] at hx hz
    obtain ⟨b, _, rfl⟩ := hx
    obtain ⟨b', _, rfl⟩ := hz
    exact hne (congrArg Prod.fst e)

/-! ## enumerators (fuel `f` bounds the length; used with `f = n`) -/

def ntl : Nat → Nat → List (List Int)
  | 0, _ => []
  | f + 1, n =>
    rb (fun c => pre (evL (c + 1))
        ((if n - (c + 1) = 0 then [[]] else []) ++ ntl f (n - (c + 1)))) n
    ++ (if 2 ≤ n then pre [0] (ntl f (n - 2)) else [])

def tl (f n : Nat) : List (List Int) := (if n = 0 then [[]] else []) ++ ntl f n

theorem ntl_succ (f n : Nat) : ntl (f + 1) n =
    rb (fun c => pre (evL (c + 1)) (tl f (n - (c + 1)))) n
    ++ (if 2 ≤ n then pre [0] (ntl f (n - 2)) else []) := rfl

def spl : Nat → Nat → List (List Int)
  | 0, _ => []
  | f + 1, n => rb (fun c => pre (odL (c + 1)) (tl f (n - (c + 1)) ++ spl f (n - (c + 1)))) n

def sd (f n : Nat) : List (List Int) := tl f n ++ spl f n

theorem spl_succ (f n : Nat) : spl (f + 1) n =
    rb (fun c => pre (odL (c + 1)) (sd f (n - (c + 1)))) n := rfl

/-! ## membership -/

theorem cost_pos_of_isNT {l : List Int} (h : isNT l) : 1 ≤ cost l := by
  cases l with
  | nil => exact h.elim
  | cons y r => have := wt_pos y; simp only [cost]; omega

theorem cost_pos_of_isSP {l : List Int} (h : isSP l) : 1 ≤ cost l := by
  cases l with
  | nil => exact h.elim
  | cons y r => have := wt_pos y; simp only [cost]; omega

theorem ntl_spec : ∀ f n (l : List Int), n ≤ f → (l ∈ ntl f n ↔ isNT l ∧ cost l = n) := by
  intro f
  induction f with
  | zero =>
    intro n l hn
    simp only [ntl, List.not_mem_nil, false_iff]
    rintro ⟨h1, h2⟩; have := cost_pos_of_isNT h1; omega
  | succ f ih =>
    intro n l hn
    have tlspec : ∀ m (r : List Int), m ≤ f → (r ∈ tl f m ↔ isTail r ∧ cost r = m) := by
      intro m r hm
      unfold tl isTail
      rw [List.mem_append, ih m r hm]
      constructor
      · rintro (h | h)
        · split at h
          · rw [List.mem_singleton] at h; subst h; exact ⟨Or.inl rfl, by simp [cost]; omega⟩
          · exact absurd h (List.not_mem_nil _)
        · exact ⟨Or.inr h.1, h.2⟩
      · rintro ⟨h | h, hc⟩
        · subst h; left; simp only [cost] at hc; rw [if_pos hc.symm]; exact List.mem_singleton_self _
        · exact Or.inr ⟨h, hc⟩
    rw [ntl_succ, List.mem_append, mem_rb]
    constructor
    · rintro (⟨c, hc, h⟩ | h)
      · obtain ⟨y, hy, r, hr, rfl⟩ := mem_pre.1 h
        rw [mem_evL] at hy
        rw [tlspec _ r (by omega)] at hr
        refine ⟨Or.inl ⟨hy.1, hy.2.1, hr.1⟩, ?_⟩
        simp only [cost, wt, if_neg hy.2.1]; omega
      · split at h
        · obtain ⟨y, hy, r, hr, rfl⟩ := mem_pre.1 h
          rw [List.mem_singleton] at hy; subst hy
          rw [ih _ r (by omega)] at hr
          exact ⟨Or.inr ⟨rfl, hr.1⟩, by show wt 0 + cost r = n; have : wt 0 = 2 := rfl; omega⟩
        · exact absurd h (List.not_mem_nil _)
    · rintro ⟨h, hc⟩
      cases l with
      | nil => exact h.elim
      | cons y r =>
        simp only [cost] at hc
        rcases h with ⟨hy0, hy1, hr⟩ | ⟨hy, hr⟩
        · left
          have hw : wt y = y.natAbs := by simp only [wt, if_neg hy1]
          refine ⟨y.natAbs - 1, by omega, mem_pre.2 ⟨y, mem_evL.2 ⟨hy0, hy1, by omega⟩, r, ?_, rfl⟩⟩
          rw [tlspec _ r (by omega)]
          exact ⟨hr, by omega⟩
        · right
          subst hy
          have hw : wt 0 = 2 := rfl
          rw [if_pos (by omega)]
          exact mem_pre.2 ⟨0, List.mem_singleton_self _, r, (ih _ r (by omega)).2 ⟨hr, by omega⟩, rfl⟩

theorem tl_spec (f n : Nat) (l : List Int) (hn : n ≤ f) :
    l ∈ tl f n ↔ isTail l ∧ cost l = n := by
  unfold tl isTail
  rw [List.mem_append, ntl_spec f n l hn]
  constructor
  · rintro (h | h)
    · split at h
      · rw [List.mem_singleton] at h; subst h; exact ⟨Or.inl rfl, by simp [cost]; omega⟩
      · exact absurd h (List.not_mem_nil _)
    · exact ⟨Or.inr h.1, h.2⟩
  · rintro ⟨h | h, hc⟩
    · subst h; left; simp only [cost] at hc; rw [if_pos hc.symm]; exact List.mem_singleton_self _
    · exact Or.inr ⟨h, hc⟩

theorem spl_spec : ∀ f n (l : List Int), n ≤ f → (l ∈ spl f n ↔ isSP l ∧ cost l = n) := by
  intro f
  induction f with
  | zero =>
    intro n l hn
    simp only [spl, List.not_mem_nil, false_iff]
    rintro ⟨h1, h2⟩; have := cost_pos_of_isSP h1; omega
  | succ f ih =>
    intro n l hn
    have sdspec : ∀ m (r : List Int), m ≤ f → (r ∈ sd f m ↔ isSide r ∧ cost r = m) := by
      intro m r hm
      unfold sd isSide
      rw [List.mem_append, tl_spec f m r hm, ih m r hm]
      constructor
      · rintro (h | h)
        · exact ⟨Or.inl h.1, h.2⟩
        · exact ⟨Or.inr h.1, h.2⟩
      · rintro ⟨h | h, hc⟩
        · exact Or.inl ⟨h, hc⟩
        · exact Or.inr ⟨h, hc⟩
    rw [spl_succ, mem_rb]
    constructor
    · rintro ⟨c, hc, h⟩
      obtain ⟨y, hy, r, hr, rfl⟩ := mem_pre.1 h
      rw [mem_odL] at hy
      rw [sdspec _ r (by omega)] at hr
      refine ⟨⟨hy.1, hr.1⟩, ?_⟩
      have hy0 : y ≠ 0 := by omega
      simp only [cost, wt, if_neg hy0]; omega
    · rintro ⟨h, hc⟩
      cases l with
      | nil => exact h.elim
      | cons y r =>
        simp only [cost] at hc
        obtain ⟨hy, hr⟩ := h
        have hy0 : y ≠ 0 := by omega
        have hw : wt y = y.natAbs := by simp only [wt, if_neg hy0]
        refine ⟨y.natAbs - 1, by omega, mem_pre.2 ⟨y, mem_odL.2 ⟨hy, by omega⟩, r, ?_, rfl⟩⟩
        rw [sdspec _ r (by omega)]
        exact ⟨hr, by omega⟩

theorem sd_spec (f n : Nat) (l : List Int) (hn : n ≤ f) :
    l ∈ sd f n ↔ isSide l ∧ cost l = n := by
  unfold sd isSide
  rw [List.mem_append, tl_spec f n l hn, spl_spec f n l hn]
  constructor
  · rintro (h | h)
    · exact ⟨Or.inl h.1, h.2⟩
    · exact ⟨Or.inr h.1, h.2⟩
  · rintro ⟨h | h, hc⟩
    · exact Or.inl ⟨h, hc⟩
    · exact Or.inr ⟨h, hc⟩

/-! ## duplicate-freeness -/

def hkey : List Int → Nat
  | [] => 0
  | y :: _ => y.natAbs - 1

theorem ntl_shape : ∀ f n (l : List Int), l ∈ ntl f n → ∃ y r, l = y :: r ∧ y % 2 = 0 := by
  intro f n l h
  cases f with
  | zero => exact absurd h (List.not_mem_nil _)
  | succ f =>
    rw [ntl_succ, List.mem_append, mem_rb] at h
    rcases h with ⟨c, _, h⟩ | h
    · obtain ⟨y, hy, r, _, rfl⟩ := mem_pre.1 h
      exact ⟨y, r, rfl, (mem_evL.1 hy).1⟩
    · split at h
      · obtain ⟨y, hy, r, _, rfl⟩ := mem_pre.1 h
        rw [List.mem_singleton] at hy; subst hy
        exact ⟨0, r, rfl, rfl⟩
      · exact absurd h (List.not_mem_nil _)

theorem spl_shape : ∀ f n (l : List Int), l ∈ spl f n → ∃ y r, l = y :: r ∧ y % 2 = 1 := by
  intro f n l h
  cases f with
  | zero => exact absurd h (List.not_mem_nil _)
  | succ f =>
    rw [spl_succ, mem_rb] at h
    obtain ⟨c, _, h⟩ := h
    obtain ⟨y, hy, r, _, rfl⟩ := mem_pre.1 h
    exact ⟨y, r, rfl, (mem_odL.1 hy).1⟩

theorem ntl_pw : ∀ f n, (ntl f n).Pairwise (· ≠ ·) := by
  intro f
  induction f with
  | zero => intro n; exact List.Pairwise.nil
  | succ f ih =>
    intro n
    have tlpw : ∀ m, (tl f m).Pairwise (· ≠ ·) := by
      intro m
      unfold tl
      rw [List.pairwise_append]
      refine ⟨by split <;> simp, ih m, fun a ha b hb e => ?_⟩
      split at ha
      · rw [List.mem_singleton] at ha; subst ha
        obtain ⟨y, r, hb', _⟩ := ntl_shape f m b hb
        rw [hb'] at e; exact List.noConfusion e
      · exact absurd ha (List.not_mem_nil _)
    rw [ntl_succ, List.pairwise_append]
    refine ⟨pw_rb hkey (fun c => pw_pre (pw_evL _) (tlpw _)) (fun c x hx => ?_) n, ?_, ?_⟩
    · obtain ⟨y, hy, r, _, rfl⟩ := mem_pre.1 hx
      have := (mem_evL.1 hy).2.2
      show y.natAbs - 1 = c; omega
    · split
      · exact pw_pre (List.pairwise_singleton _ _) (ih _)
      · exact List.Pairwise.nil
    · intro a ha b hb e
      obtain ⟨c, _, ha⟩ := mem_rb.1 ha
      obtain ⟨y, hy, r, _, rfl⟩ := mem_pre.1 ha
      split at hb
      · obtain ⟨y', hy', r', _, rfl⟩ := mem_pre.1 hb
        rw [List.mem_singleton] at hy'
        have := (mem_evL.1 hy).2.1
        exact this ((List.cons.inj e).1.trans hy')
      · exact absurd hb (List.not_mem_nil _)

theorem tl_pw (f m : Nat) : (tl f m).Pairwise (· ≠ ·) := by
  unfold tl
  rw [List.pairwise_append]
  refine ⟨by split <;> simp, ntl_pw f m, fun a ha b hb e => ?_⟩
  split at ha
  · rw [List.mem_singleton] at ha; subst ha
    obtain ⟨y, r, hb', _⟩ := ntl_shape f m b hb
    rw [hb'] at e; exact List.noConfusion e
  · exact absurd ha (List.not_mem_nil _)

theorem tl_shape (f m : Nat) (l : List Int) (h : l ∈ tl f m) :
    l = [] ∨ ∃ y r, l = y :: r ∧ y % 2 = 0 := by
  unfold tl at h
  rw [List.mem_append] at h
  rcases h with h | h
  · split at h
    · rw [List.mem_singleton] at h; exact Or.inl h
    · exact absurd h (List.not_mem_nil _)
  · exact Or.inr (ntl_shape f m l h)

theorem spl_pw : ∀ f n, (spl f n).Pairwise (· ≠ ·) := by
  intro f
  induction f with
  | zero => intro n; exact List.Pairwise.nil
  | succ f ih =>
    intro n
    have sdpw : ∀ m, (sd f m).Pairwise (· ≠ ·) := by
      intro m
      unfold sd
      rw [List.pairwise_append]
      refine ⟨tl_pw f m, ih m, fun a ha b hb e => ?_⟩
      obtain ⟨y, r, hb', hy⟩ := spl_shape f m b hb
      subst e
      rcases tl_shape f m a ha with h | ⟨y', r', h, hy'⟩
      · rw [h] at hb'; exact List.noConfusion hb'
      · rw [h] at hb'; have := (List.cons.inj hb').1; subst this; omega
    rw [spl_succ]
    refine pw_rb hkey (fun c => pw_pre (pw_odL _) (sdpw _)) (fun c x hx => ?_) n
    obtain ⟨y, hy, r, _, rfl⟩ := mem_pre.1 hx
    have := (mem_odL.1 hy).2
    show y.natAbs - 1 = c; omega

theorem sd_pw (f m : Nat) : (sd f m).Pairwise (· ≠ ·) := by
  unfold sd
  rw [List.pairwise_append]
  refine ⟨tl_pw f m, spl_pw f m, fun a ha b hb e => ?_⟩
  obtain ⟨y, r, hb', hy⟩ := spl_shape f m b hb
  subst e
  rcases tl_shape f m a ha with h | ⟨y', r', h, hy'⟩
  · rw [h] at hb'; exact List.noConfusion hb'
  · rw [h] at hb'; have := (List.cons.inj hb').1; subst this; omega

/-! ## fuel independence -/

theorem ntl_fuel : ∀ n f g, n ≤ f → n ≤ g → ntl f n = ntl g n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    have base : ∀ g, ntl g 0 = [] := by
      intro g; cases g with
      | zero => rfl
      | succ g => rfl
    intro f g hf hg
    by_cases h0 : n = 0
    · subst h0; rw [base, base]
    cases f with
    | zero => omega
    | succ f =>
      cases g with
      | zero => omega
      | succ g =>
        rw [ntl_succ, ntl_succ]
        have e1 : rb (fun c => pre (evL (c + 1)) (tl f (n - (c + 1)))) n =
            rb (fun c => pre (evL (c + 1)) (tl g (n - (c + 1)))) n := by
          apply rb_congr
          intro c hc
          unfold tl
          rw [ih (n - (c + 1)) (by omega) f g (by omega) (by omega)]
        rw [e1]
        by_cases h2 : 2 ≤ n
        · rw [if_pos h2, if_pos h2, ih (n - 2) (by omega) f g (by omega) (by omega)]
        · rw [if_neg h2, if_neg h2]

theorem tl_fuel (n f g : Nat) (hf : n ≤ f) (hg : n ≤ g) : tl f n = tl g n := by
  unfold tl; rw [ntl_fuel n f g hf hg]

theorem spl_fuel : ∀ n f g, n ≤ f → n ≤ g → spl f n = spl g n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro f g hf hg
    by_cases h0 : n = 0
    · subst h0
      cases f <;> cases g <;> rfl
    cases f with
    | zero => omega
    | succ f =>
      cases g with
      | zero => omega
      | succ g =>
        rw [spl_succ, spl_succ]
        apply rb_congr
        intro c hc
        unfold sd
        rw [tl_fuel _ f g (by omega) (by omega), ih (n - (c + 1)) (by omega) f g (by omega) (by omega)]

theorem sd_fuel (n f g : Nat) (hf : n ≤ f) (hg : n ≤ g) : sd f n = sd g n := by
  unfold sd; rw [tl_fuel n f g hf hg, spl_fuel n f g hf hg]

/-! ## counts and their recurrences -/

def tC (n : Nat) : Int := (tl n n).length
def ntC (n : Nat) : Int := (ntl n n).length
def SC (n : Nat) : Int := (sd n n).length
def PC (n : Nat) : Int := (spl n n).length

theorem rec1 (n : Nat) : tC n = (if n = 0 then 1 else 0) + ntC n := by
  unfold tC ntC tl
  rw [List.length_append]
  split <;> simp

theorem rec4 (n : Nat) : SC n = tC n + PC n := by
  unfold SC tC PC sd
  rw [List.length_append]; omega

theorem rec2 (n : Nat) : ntC n = conv Ep tC n + (if 2 ≤ n then ntC (n - 2) else 0) := by
  cases n with
  | zero => rw [conv_zero_at]; rfl
  | succ m =>
    have hC : conv Ep tC (m + 1) = fsum (fun i => Ep (i + 1) * tC (m + 1 - (i + 1))) (m + 1) := by
      unfold conv; rw [fsum_succ_left]
      have : Ep 0 = 0 := rfl
      rw [this, Int.zero_mul, Int.zero_add]
    have hR : ((rb (fun c => pre (evL (c + 1)) (tl m (m + 1 - (c + 1)))) (m + 1)).length : Int) =
        fsum (fun i => Ep (i + 1) * tC (m + 1 - (i + 1))) (m + 1) := by
      rw [length_rb]
      apply fsum_congr
      intro c hc
      rw [length_pre, Int.natCast_mul, len_evL]
      unfold tC
      rw [tl_fuel (m + 1 - (c + 1)) m (m + 1 - (c + 1)) (by omega) (by omega)]
    have hZ : (((if 2 ≤ m + 1 then pre [0] (ntl m (m + 1 - 2)) else []).length : Nat) : Int) =
        (if 2 ≤ m + 1 then ntC (m + 1 - 2) else 0) := by
      by_cases h2 : 2 ≤ m + 1
      · rw [if_pos h2, if_pos h2, length_pre]
        simp only [List.length_singleton, Nat.one_mul]
        unfold ntC
        rw [ntl_fuel (m + 1 - 2) m (m + 1 - 2) (by omega) (by omega)]
      · rw [if_neg h2, if_neg h2]; rfl
    show (((ntl (m + 1) (m + 1)).length : Nat) : Int) =
      conv Ep tC (m + 1) + (if 2 ≤ m + 1 then ntC (m + 1 - 2) else 0)
    rw [ntl_succ, List.length_append, hC]
    omega

theorem rec3 (n : Nat) : PC n = conv Od SC n := by
  cases n with
  | zero => rw [conv_zero_at]; rfl
  | succ m =>
    have hC : conv Od SC (m + 1) = fsum (fun i => Od (i + 1) * SC (m + 1 - (i + 1))) (m + 1) := by
      unfold conv; rw [fsum_succ_left]
      have : Od 0 = 0 := rfl
      rw [this, Int.zero_mul, Int.zero_add]
    rw [hC]
    unfold PC
    rw [spl_succ, length_rb]
    apply fsum_congr
    intro c hc
    rw [length_pre, Int.natCast_mul, len_odL]
    unfold SC
    rw [sd_fuel (m + 1 - (c + 1)) m (m + 1 - (c + 1)) (by omega) (by omega)]

/-! ## codes -/

def codes (n : Nat) : List (List Int × List Int) :=
  rb (fun i => prodL (sd i i) (tl (n - i) (n - i)) ++ prodL (tl i i) (spl (n - i) (n - i))) (n + 1)

theorem codes_spec (n : Nat) (p : List Int × List Int) :
    p ∈ codes n ↔ validCode p ∧ cost p.1 + cost p.2 = n := by
  unfold codes validCode
  rw [mem_rb]
  constructor
  · rintro ⟨i, hi, h⟩
    rw [List.mem_append, mem_prodL, mem_prodL] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [sd_spec i i _ (Nat.le_refl _)] at h1
      rw [tl_spec _ _ _ (Nat.le_refl _)] at h2
      exact ⟨Or.inl ⟨h1.1, h2.1⟩, by omega⟩
    · rw [tl_spec i i _ (Nat.le_refl _)] at h1
      rw [spl_spec _ _ _ (Nat.le_refl _)] at h2
      exact ⟨Or.inr ⟨h1.1, h2.1⟩, by omega⟩
  · rintro ⟨h | h, hc⟩
    · refine ⟨cost p.1, by omega, ?_⟩
      rw [List.mem_append, mem_prodL, mem_prodL]
      left
      rw [sd_spec _ _ _ (Nat.le_refl _), tl_spec _ _ _ (Nat.le_refl _)]
      exact ⟨⟨h.1, rfl⟩, h.2, by omega⟩
    · refine ⟨cost p.1, by omega, ?_⟩
      rw [List.mem_append, mem_prodL, mem_prodL]
      right
      rw [tl_spec _ _ _ (Nat.le_refl _), spl_spec _ _ _ (Nat.le_refl _)]
      exact ⟨⟨h.1, rfl⟩, h.2, by omega⟩

theorem codes_pw (n : Nat) : (codes n).Pairwise (· ≠ ·) := by
  unfold codes
  refine pw_rb (fun p => cost p.1) (fun i => ?_) (fun i p hp => ?_) (n + 1)
  · rw [List.pairwise_append]
    refine ⟨pw_prodL (sd_pw _ _) (tl_pw _ _), pw_prodL (tl_pw _ _) (spl_pw _ _),
      fun a ha b hb e => ?_⟩
    rw [mem_prodL] at ha hb
    subst e
    have h1 := ((tl_spec _ _ _ (Nat.le_refl _)).1 ha.2).1
    have h2 := ((spl_spec _ _ _ (Nat.le_refl _)).1 hb.2).1
    exact tail_not_sp h1 h2
  · rw [List.mem_append, mem_prodL, mem_prodL] at hp
    rcases hp with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact ((sd_spec _ _ _ (Nat.le_refl _)).1 h1).2
    · exact ((tl_spec _ _ _ (Nat.le_refl _)).1 h1).2

theorem count_codes (n : Nat) : ((codes n).length : Int) = conv SC tC n + conv tC PC n := by
  unfold codes conv
  rw [length_rb, ← fsum_add]
  apply fsum_congr
  intro i hi
  rw [List.length_append, length_prodL, length_prodL]
  unfold SC tC PC
  push_cast
  rfl

/-- `Den · #codes = Num` -/
theorem codes_series (n : Nat) :
    conv (pc Den) (fun m => ((codes m).length : Int)) n = pc Num n := by
  have e : (fun m => ((codes m).length : Int)) = fun m => conv SC tC m + conv tC PC m :=
    funext count_codes
  rw [e]
  exact series_identity tC ntC SC PC rec1 rec2 rec3 rec4 n

end GamEnum

#print axioms GamEnum.codes_spec
#print axioms GamEnum.codes_pw
#print axioms GamEnum.count_codes
#print axioms GamEnum.codes_series
