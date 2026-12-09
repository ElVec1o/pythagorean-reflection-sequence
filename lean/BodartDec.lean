/-
BodartDec.lean  --  Mathlib-free (Lean core v4.13.0).  Imports BodartDecZero, BodartConvSum.

**Proposition prop:dec** of lamplighter_q35.tex, coefficientwise:

    r_I(n) = 2 · [x^n] ( T(x)² · G(x) ) + Q_n,       G(x) = x/(1 − x − x²),

where (all counts are honest counts over explicit repetition-free lists)
  * T(a) = `Tc I a` = #{B ⊂ Z_{≥0} rigid : w(B) = a},  w(B) = |B| + 2 max(B ∪ {0});
  * G(c) = `Gc c`   = #{(p, M) : p ≥ 1, M ⊂ (0,p), |M| + p = c}, and (1 − x − x²)·G = x
    (`Gc_rat`), i.e. Σ_{p≥1} x^p (1+x)^{p−1} = x/(1−x−x²);
  * Q_n = `Q I n`   = #{(B₁,B₂) rigid : 0 ∈ B₁ ⟺ 0 ∈ B₂, κ(B₁,B₂) = 0, w(B₁)+w(B₂)−[0∈B₁] = n}
    with the paper's κ(B₁,B₂) = #{(i,j) ∈ B₁ × B₂ : i,j ≥ 1, i+j ∈ I} mod 2.
Main statement: `prop_dec`.  The p > 0 and p < 0 parts are `count_sign`, the p = 0 part
`count_zero`.  No hypothesis on I.
-/
import BodartDecZero
import BodartConvSum

namespace BodartDec
open BodartQ35 BodartBox BodartRecur BodartSig BodartTSeries BodartDecAsm BodartDecZero
  BodartListUtil BodartConvSum BodartRational BodartRatAlg

/-! ## The middle part (p, M) -/

/-- pairs (q, M) with 1 ≤ q ≤ n, M ⊂ [1, q−1] -/
def GL (n : Nat) : List (Nat × List Int) :=
  (List.range n).bind (fun q0 => (subs (ints 1 q0)).map (fun M => (q0 + 1, M)))

theorem mem_GL (n : Nat) (g : Nat × List Int) :
    g ∈ GL n ↔ 1 ≤ g.1 ∧ g.1 ≤ n ∧ g.2 ∈ subs (ints 1 (g.1 - 1)) := by
  unfold GL
  rw [List.mem_bind]
  constructor
  · rintro ⟨q0, hq0, hg⟩
    rw [List.mem_map] at hg
    obtain ⟨M, hM, rfl⟩ := hg
    have := List.mem_range.1 hq0
    refine ⟨by simp, by simp; omega, ?_⟩
    simpa using hM
  · rintro ⟨h1, h2, h3⟩
    refine ⟨g.1 - 1, List.mem_range.2 (by omega), List.mem_map.2 ⟨g.2, h3, ?_⟩⟩
    rw [show g.1 - 1 + 1 = g.1 by omega]

theorem GL_nodup (n : Nat) : (GL n).Nodup := by
  apply nodup_bind _ _ (List.nodup_range n)
  · intro q0 _
    exact nodup_map_on _ _ (nodup_subs _ (sorted_nodup (ints_sorted _ _)))
      (fun x _ y _ e => (Prod.mk.inj e).2)
  · intro q0 _ q0' _ hne x hx hx'
    rw [List.mem_map] at hx hx'
    obtain ⟨M, _, rfl⟩ := hx
    obtain ⟨M', _, e⟩ := hx'
    have := (Prod.mk.inj e).1
    exact hne (by omega)

theorem M_props {q : Nat} {M : List Int} (h : M ∈ subs (ints 1 (q - 1))) :
    Sorted M ∧ ∀ m ∈ M, 1 ≤ m ∧ m < q := by
  have hs := sublist_of_mem_subs h
  refine ⟨List.Pairwise.sublist hs (ints_sorted _ _), fun m hm => ?_⟩
  have := (mem_ints _ _ _).1 (hs.subset hm)
  omega

/-! ## p ≠ 0 -/

abbrev Tup : Type := List Int × ((Nat × List Int) × List Int)

def TL (n : Nat) : List Tup := prodL (allSets n) (prodL (GL n) (allSets n))

theorem TL_nodup (n : Nat) : (TL n).Nodup :=
  nodup_prodL _ _ (allSets_nodup n) (nodup_prodL _ _ (GL_nodup n) (allSets_nodup n))

def loOf (neg : Bool) (q : Nat) : Int := if neg then -(q : Int) else 0
def pOf (neg : Bool) (q : Nat) : Int := if neg then -(q : Int) else q

def asmT (neg : Bool) (τ : Tup) : List Int × Int :=
  (asm (loOf neg τ.2.1.1) τ.2.1.1 τ.1 τ.2.1.2 τ.2.2, pOf neg τ.2.1.1)

def condT (I : Int → Bool) (n : Nat) (τ : Tup) : Prop :=
  RigidSet I τ.1 ∧ RigidSet I τ.2.2 ∧ wN τ.1 + (τ.2.1.2.length + τ.2.1.1) + wN τ.2.2 = n

instance (I : Int → Bool) (n : Nat) (τ : Tup) : Decidable (condT I n τ) := by
  unfold condT; infer_instance

def sgnOK (neg : Bool) (p : Int) : Prop := if neg then p < 0 else 0 < p

instance (neg : Bool) (p : Int) : Decidable (sgnOK neg p) := by unfold sgnOK; infer_instance

theorem lo_facts (neg : Bool) (q : Nat) :
    min 0 (pOf neg q) = loOf neg q ∧ max 0 (pOf neg q) = loOf neg q + q ∧ absI (pOf neg q) = q := by
  unfold pOf loOf absI; cases neg <;> simp <;> omega

theorem tup_pieces {n : Nat} {τ : Tup} (h : τ ∈ TL n) :
    1 ≤ τ.2.1.1 ∧ Pieces τ.2.1.1 τ.1 τ.2.1.2 τ.2.2 := by
  unfold TL at h
  rw [mem_prodL, mem_prodL, mem_GL, mem_allSets, mem_allSets] at h
  obtain ⟨⟨s1, b1⟩, ⟨hq1, _, hM⟩, ⟨s2, b2⟩⟩ := h
  obtain ⟨hMs, hMr⟩ := M_props hM
  exact ⟨hq1, fun c hc => (b1 c hc).1, s1, hMs, hMr, fun c hc => (b2 c hc).1, s2⟩

theorem count_sign (I : Int → Bool) (n : Nat) (neg : Bool) :
    (box n).countP (fun x => decide (ell x.1 x.2 = n ∧ Rigid I x.1 x.2 ∧ sgnOK neg x.2)) =
      (TL n).countP (fun τ => decide (condT I n τ)) := by
  have hnd : ((TL n).map (asmT neg)).Nodup := by
    apply nodup_map_on _ _ (TL_nodup n)
    intro x hx y hy e
    obtain ⟨hq, hx'⟩ := tup_pieces hx
    obtain ⟨_, hy'⟩ := tup_pieces hy
    have e2 := (Prod.mk.inj e).2
    have hqq : x.2.1.1 = y.2.1.1 := by unfold pOf at e2; cases neg <;> simp at e2 <;> omega
    have e1 := (Prod.mk.inj e).1
    rw [hqq] at e1 hx' hq
    obtain ⟨a, b, c⟩ := asm_inj _ _ hq hx' hy' e1
    obtain ⟨x1, ⟨x2, x3⟩, x4⟩ := x
    obtain ⟨y1, ⟨y2, y3⟩, y4⟩ := y
    simp only at a b c hqq
    subst a b c hqq; rfl
  rw [count_unique _ (box_nodup n) hnd ?mem, List.countP_map]
  · apply List.countP_congr
    intro τ hτ
    obtain ⟨hq, hp⟩ := tup_pieces hτ
    obtain ⟨f1, f2, f3⟩ := lo_facts neg τ.2.1.1
    simp only [Function.comp, decide_eq_true_eq, asmT]
    rw [ell_asm _ _ _ f1 f2 f3 hp, rigid_asm I _ _ hq _ f1 f2 f3 hp]
    have hs : sgnOK neg (pOf neg τ.2.1.1) := by unfold sgnOK pOf; cases neg <;> simp <;> omega
    unfold condT
    constructor
    · rintro ⟨h1, ⟨h2, h3⟩, _⟩; exact ⟨h2, h3, by omega⟩
    · rintro ⟨h2, h3, h1⟩; exact ⟨by omega, ⟨h2, h3⟩, hs⟩
  case mem =>
    intro x hx
    obtain ⟨hell, _, hsg⟩ := of_decide_eq_true hx
    obtain ⟨A, p⟩ := x
    simp only at hell hsg
    constructor
    · intro hb
      have hs := box_sorted hb
      obtain ⟨hAb, hp1, hp2⟩ := ell_bound (show ell A p ≤ n by omega)
      let q : Nat := p.natAbs
      have hpq : pOf neg q = p := by unfold pOf sgnOK at *; cases neg <;> simp at hsg ⊢ <;> omega
      have hlo : loOf neg q = min 0 p := by unfold loOf; unfold sgnOK at hsg; cases neg <;> simp at hsg ⊢ <;> omega
      let lo := loOf neg q
      refine List.mem_map.2 ⟨(pc1 lo A, ((q, pc2 lo q A), pc3 lo q A)), ?_, ?_⟩
      · unfold TL
        rw [mem_prodL, mem_prodL, mem_GL, mem_allSets, mem_allSets]
        have hpcs := split_pieces lo q hs
        refine ⟨⟨hpcs.2.1, fun y hy => ⟨hpcs.1 y hy, ?_⟩⟩, ⟨?_, ?_, ?_⟩, ⟨hpcs.2.2.2.2.2, fun y hy => ⟨hpcs.2.2.2.2.1 y hy, ?_⟩⟩⟩
        · unfold pc1 at hy; rw [mem_refl, List.mem_filter] at hy
          have := (hAb _ hy.1).1; have := of_decide_eq_true hy.2
          show y ≤ n; simp only [lo] at *; rw [hlo] at *; omega
        · show 1 ≤ q; unfold sgnOK at hsg; cases neg <;> simp at hsg <;> simp [q] <;> omega
        · show q ≤ n; simp [q]; omega
        · show pc2 lo q A ∈ subs (ints 1 (q - 1))
          exact mem_subs_of_sublist (sublist_ints _ _ _ hpcs.2.2.1 (fun m hm => by
            have := hpcs.2.2.2.1 m hm; omega))
        · unfold pc3 at hy; rw [mem_map_add, List.mem_filter] at hy
          have := (hAb _ hy.1).2; have := of_decide_eq_true hy.2
          show y ≤ n
          have hlq : 0 ≤ lo + q := by simp only [lo]; rw [hlo]; unfold sgnOK at hsg; cases neg <;> simp at hsg <;> simp [q] <;> omega
          omega
      · show (asm (loOf neg q) q _ _ _, pOf neg q) = (A, p)
        rw [split_asm _ _ (by unfold sgnOK at hsg; cases neg <;> simp at hsg <;> simp [q] <;> omega) hs, hpq]
    · intro hL
      rw [List.mem_map] at hL
      obtain ⟨τ, hτ, e⟩ := hL
      have hs : Sorted A := by
        have := sorted_asm (loOf neg τ.2.1.1) τ.2.1.1 (tup_pieces hτ).1 (tup_pieces hτ).2
        unfold asmT at e; rw [(Prod.mk.inj e).1] at this; exact this
      exact box_complete hs (by omega)

/-! ## p = 0 -/

def PL (n : Nat) : List (List Int × List Int) :=
  (prodL (allSets n) (allSets n)).filter (fun x => decide ((0 : Int) ∈ x.1 ↔ (0 : Int) ∈ x.2))

def cond0 (I : Int → Bool) (n : Nat) (x : List Int × List Int) : Prop :=
  RigidSet I x.1 ∧ RigidSet I x.2 ∧ kappa I x.1 x.2 % 2 = 0 ∧
    wN x.1 + wN x.2 = n + (if (0 : Int) ∈ x.1 then 1 else 0)

instance (I : Int → Bool) (n : Nat) (x : List Int × List Int) : Decidable (cond0 I n x) := by
  unfold cond0; infer_instance

/-- Q_n of the paper -/
def Q (I : Int → Bool) (n : Nat) : Nat := (PL n).countP (fun x => decide (cond0 I n x))

theorem pl_pieces {n : Nat} {x : List Int × List Int} (h : x ∈ PL n) : Pieces0 x.1 x.2 := by
  unfold PL at h
  rw [List.mem_filter, mem_prodL, mem_allSets, mem_allSets] at h
  obtain ⟨⟨⟨s1, b1⟩, ⟨s2, b2⟩⟩, hz⟩ := h
  exact ⟨fun c hc => (b1 c hc).1, s1, fun c hc => (b2 c hc).1, s2, of_decide_eq_true hz⟩

theorem count_zero (I : Int → Bool) (n : Nat) :
    (box n).countP (fun x => decide (ell x.1 x.2 = n ∧ Rigid I x.1 x.2 ∧ x.2 = 0)) = Q I n := by
  have hnd : ((PL n).map (fun x => (asm0 x.1 x.2, (0 : Int)))).Nodup := by
    apply nodup_map_on _ _ (List.Pairwise.sublist (List.filter_sublist _)
      (nodup_prodL _ _ (allSets_nodup n) (allSets_nodup n)))
    intro x hx y hy e
    obtain ⟨a, b⟩ := asm0_inj (pl_pieces hx) (pl_pieces hy) (Prod.mk.inj e).1
    obtain ⟨x1, x2⟩ := x; obtain ⟨y1, y2⟩ := y
    simp only at a b; subst a b; rfl
  unfold Q
  rw [count_unique _ (box_nodup n) hnd ?mem, List.countP_map]
  · apply List.countP_congr
    intro x hx
    have hp := pl_pieces hx
    simp only [Function.comp, decide_eq_true_eq]
    rw [rigid_asm0 I hp]
    have he := ell_asm0 hp
    unfold cond0
    constructor
    · rintro ⟨h1, ⟨h2, h3, h4⟩, _⟩
      refine ⟨h2, h3, h4, ?_⟩
      by_cases hz : (0 : Int) ∈ x.1
      · rw [if_pos hz] at he ⊢; omega
      · rw [if_neg hz] at he ⊢; omega
    · rintro ⟨h2, h3, h4, h1⟩
      refine ⟨?_, ⟨h2, h3, h4⟩, trivial⟩
      by_cases hz : (0 : Int) ∈ x.1
      · rw [if_pos hz] at he h1; omega
      · rw [if_neg hz] at he h1; omega
  case mem =>
    intro x hx
    obtain ⟨hell, _, hp0⟩ := of_decide_eq_true hx
    obtain ⟨A, p⟩ := x
    simp only at hell hp0
    subst hp0
    constructor
    · intro hb
      have hs := box_sorted hb
      obtain ⟨hAb, _, _⟩ := ell_bound (show ell A 0 ≤ n by omega)
      refine List.mem_map.2 ⟨(pcL A, pcR A), ?_, by simp only; rw [split0_asm hs]⟩
      unfold PL
      rw [List.mem_filter, mem_prodL, mem_allSets, mem_allSets]
      have hp := split0_pieces hs
      refine ⟨⟨⟨hp.2.1, fun y hy => ⟨hp.1 y hy, ?_⟩⟩, ⟨hp.2.2.2.1, fun y hy => ⟨hp.2.2.1 y hy, ?_⟩⟩⟩,
        decide_eq_true hp.2.2.2.2⟩
      · unfold pcL at hy; rw [mem_refl, List.mem_filter] at hy
        have := (hAb _ hy.1).1; omega
      · unfold pcR at hy; rw [List.mem_filter] at hy
        exact (hAb _ hy.1).2
    · intro hL
      rw [List.mem_map] at hL
      obtain ⟨y, hy, e⟩ := hL
      have hs := sorted_asm0 (pl_pieces hy)
      rw [(Prod.mk.inj e).1] at hs
      exact box_complete hs (by omega)

/-! ## Splitting r_I by the sign of p -/

theorem r_split (I : Int → Bool) (n : Nat) :
    r I n = (TL n).countP (fun τ => decide (condT I n τ)) +
      (TL n).countP (fun τ => decide (condT I n τ)) + Q I n := by
  have key : r I n = (box n).countP (fun x => decide (ell x.1 x.2 = n ∧ Rigid I x.1 x.2 ∧ sgnOK false x.2)) +
      (box n).countP (fun x => decide (ell x.1 x.2 = n ∧ Rigid I x.1 x.2 ∧ sgnOK true x.2)) +
      (box n).countP (fun x => decide (ell x.1 x.2 = n ∧ Rigid I x.1 x.2 ∧ x.2 = 0)) := ?_
  · rw [key, count_sign I n false, count_sign I n true, count_zero I n]
  unfold r
  induction (box n) with
  | nil => rfl
  | cons x l ih =>
    simp only [List.countP_cons]
    rw [ih]
    have : ¬ (0 < x.2 ∧ x.2 < 0) := fun h => by omega
    by_cases h : ell x.1 x.2 = n ∧ Rigid I x.1 x.2
    · rcases Int.lt_trichotomy x.2 0 with hp | hp | hp
      · simp [h, sgnOK, hp, show ¬ (0 < x.2) by omega, show x.2 ≠ 0 by omega]; omega
      · simp [h, sgnOK, hp]; omega
      · simp [h, sgnOK, hp, show ¬ (x.2 < 0) by omega, show x.2 ≠ 0 by omega]; omega
    · have h1 : ¬ (ell x.1 x.2 = n ∧ Rigid I x.1 x.2 ∧ sgnOK false x.2) := fun hh => h ⟨hh.1, hh.2.1⟩
      have h2 : ¬ (ell x.1 x.2 = n ∧ Rigid I x.1 x.2 ∧ sgnOK true x.2) := fun hh => h ⟨hh.1, hh.2.1⟩
      have h3 : ¬ (ell x.1 x.2 = n ∧ Rigid I x.1 x.2 ∧ x.2 = 0) := fun hh => h ⟨hh.1, hh.2.1⟩
      have h4 : ¬ (ell x.1 x.2 = (n : Int) ∧ Rigid I x.1 x.2) := h
      simp only [decide_eq_false h1, decide_eq_false h2, decide_eq_false h3, decide_eq_false h4]
      simp

/-! ## The series T and G -/

def rigB (I : Int → Bool) (B : List Int) : Bool := decide (RigidSet I B)

/-- T(a) = #{B rigid : w(B) = a} -/
def Tc (I : Int → Bool) (a : Nat) : Int := cntL (allSets a) (rigB I) wN a

def wG (g : Nat × List Int) : Nat := g.2.length + g.1

/-- G(c) = #{(p, M) : |M| + p = c} -/
def Gc (c : Nat) : Int := cntL (GL c) (fun _ => true) wG c

theorem hA_le_wN (B : List Int) (x : Int) (hx : x ∈ B) : x ≤ wN B := by
  have := le_hA hx; have := toNat_hA B; unfold wN; omega

theorem countP_lsum_and {α : Type} (L : List α) (P : α → Bool) (w : α → Nat) (a : Nat) :
    ((L.countP (fun x => decide (P x = true ∧ w x = a)) : Nat) : Int) =
      lsum (fun x => if P x = true ∧ w x = a then 1 else 0) L := by
  rw [countP_lsum]
  apply lsum_congr
  intro x _
  by_cases h : P x = true ∧ w x = a
  · rw [decide_eq_true h, if_pos h]; rfl
  · rw [decide_eq_false h, if_neg h]; rfl

theorem Tc_eq (I : Int → Bool) (N a : Nat) (h : a ≤ N) : cntL (allSets N) (rigB I) wN a = Tc I a := by
  unfold Tc cntL
  rw [← countP_lsum_and, ← countP_lsum_and]
  congr 1
  apply count_unique _ (allSets_nodup N) (allSets_nodup a)
  intro B hB
  have hw := (of_decide_eq_true hB).2
  rw [mem_allSets, mem_allSets]
  constructor
  · rintro ⟨hs, hb⟩; exact ⟨hs, fun x hx => ⟨(hb x hx).1, by have := hA_le_wN B x hx; omega⟩⟩
  · rintro ⟨hs, hb⟩; exact ⟨hs, fun x hx => ⟨(hb x hx).1, by have := (hb x hx).2; omega⟩⟩

theorem Gc_eq (N c : Nat) (h : c ≤ N) : cntL (GL N) (fun _ => true) wG c = Gc c := by
  unfold Gc cntL
  rw [← countP_lsum_and, ← countP_lsum_and]
  congr 1
  apply count_unique _ (GL_nodup N) (GL_nodup c)
  intro g hg
  have hw := (of_decide_eq_true hg).2
  unfold wG at hw
  rw [mem_GL, mem_GL]
  constructor
  · rintro ⟨h1, _, h3⟩; exact ⟨h1, by omega, h3⟩
  · rintro ⟨h1, _, h3⟩; exact ⟨h1, by omega, h3⟩

/-! ## The convolution -/

theorem lsum_prodL {α β : Type} (f : α × β → Int) (L₁ : List α) (L₂ : List β) :
    lsum f (prodL L₁ L₂) = lsum (fun a => lsum (fun b => f (a, b)) L₂) L₁ := by
  unfold prodL
  rw [lsum_bind]
  apply lsum_congr
  intro a _
  rw [lsum_map]

theorem count_TL (I : Int → Bool) (n : Nat) :
    (((TL n).countP (fun τ => decide (condT I n τ)) : Nat) : Int) = conv (Tc I) (conv Gc (Tc I)) n := by
  rw [countP_lsum]
  unfold TL
  rw [lsum_prodL]
  have e1 : ∀ B₁ ∈ allSets n, lsum (fun y => if decide (condT I n (B₁, y)) = true then (1 : Int) else 0)
      (prodL (GL n) (allSets n)) =
      lsum (fun y => if (rigB I B₁ && rigB I y.2) = true ∧ wN B₁ + (wG y.1 + wN y.2) = n then 1 else 0)
        (prodL (GL n) (allSets n)) := by
    intro B₁ _
    apply lsum_congr
    intro y _
    unfold condT rigB wG
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    by_cases h : (RigidSet I B₁ ∧ RigidSet I y.2) ∧ wN B₁ + (y.1.2.length + y.1.1 + wN y.2) = n
    · rw [if_pos ⟨h.1.1, h.1.2, by omega⟩, if_pos h]
    · rw [if_neg (fun hh => h ⟨⟨hh.1, hh.2.1⟩, by omega⟩), if_neg h]
  rw [lsum_congr e1, conv2]
  apply conv_congr_le
  · intro i hi; exact Tc_eq I n i hi
  · intro m hm
    unfold cntL
    rw [lsum_prodL]
    have e2 : ∀ g ∈ GL n, lsum (fun B₂ => if rigB I (g, B₂).2 = true ∧ wG (g, B₂).1 + wN (g, B₂).2 = m then (1 : Int) else 0)
        (allSets n) = lsum (fun B₂ => if ((fun _ => true) g && rigB I B₂) = true ∧ wG g + wN B₂ = m then 1 else 0)
        (allSets n) := by
      intro g _
      apply lsum_congr
      intro B₂ _
      simp only [Bool.true_and]
    rw [lsum_congr e2, conv2]
    apply conv_congr_le
    · intro i hi; exact Gc_eq n i (by omega)
    · intro i hi; exact Tc_eq I n i (by omega)

/-- **Proposition prop:dec**, coefficientwise: r_I(n) = 2 [x^n] T² G + Q_n. -/
theorem prop_dec (I : Int → Bool) (n : Nat) :
    (r I n : Int) = 2 * conv (conv (Tc I) (Tc I)) Gc n + (Q I n : Int) := by
  rw [r_split]
  have h := count_TL I n
  have e : conv (Tc I) (conv Gc (Tc I)) n = conv (conv (Tc I) (Tc I)) Gc n := by
    rw [conv_congr_right (Tc I) (fun m => conv_comm Gc (Tc I) m), ← conv_assoc]
  rw [e] at h
  rw [Int.ofNat_add, Int.ofNat_add, h]
  omega

/-! ## G = x/(1 − x − x²) -/

/-- g(q0, c) = #{M ⊂ [1,q0] : |M| + q0 + 1 = c} -/
def gp (q0 c : Nat) : Int :=
  (((subs (ints 1 q0)).countP (fun M => decide (M.length + (q0 + 1) = c)) : Nat) : Int)

theorem Gc_fsum (c : Nat) : Gc c = fsum (fun q0 => gp q0 c) c := by
  unfold Gc GL cntL
  rw [lsum_bind, ← lsum_range]
  apply lsum_congr
  intro q0 _
  unfold gp
  rw [lsum_map, countP_lsum]
  apply lsum_congr
  intro M _
  simp only [wG, Bool.true_and, true_and]
  by_cases h : M.length + (q0 + 1) = c
  · rw [if_pos h, decide_eq_true h]; rfl
  · rw [if_neg h, decide_eq_false h]; rfl

theorem subs_ints_succ (q0 : Nat) :
    subs (ints 1 (q0 + 1)) = (subs (ints 1 q0)).map (List.map (· + 1)) ++
      ((subs (ints 1 q0)).map (List.map (· + 1))).map (1 :: ·) := by
  show subs (1 :: ints (1 + 1) q0) = _
  rw [ints_succ_lo q0 1]
  show subs ((ints 1 q0).map (· + 1)) ++ (subs ((ints 1 q0).map (· + 1))).map (1 :: ·) = _
  rw [subs_map]

theorem gp_succ (q0 c : Nat) : gp (q0 + 1) (c + 2) = gp q0 (c + 1) + gp q0 c := by
  unfold gp
  rw [subs_ints_succ, List.countP_append, List.countP_map, List.countP_map, List.countP_map,
    Int.ofNat_add]
  congr 2
  · apply List.countP_congr
    intro M _
    simp only [Function.comp, List.length_map, decide_eq_true_eq]
    omega
  · apply List.countP_congr
    intro M _
    simp only [Function.comp, List.length_map, List.length_cons, decide_eq_true_eq]
    omega

theorem gp_zero_left (c : Nat) : gp 0 c = if c = 1 then 1 else 0 := by
  unfold gp
  show (([[]] : List (List Int)).countP _ : Int) = _
  by_cases h : c = 1
  · subst h; rfl
  · rw [if_neg h]
    have h' : ¬ (([] : List Int).length + (0 + 1) = c) := by simp; omega
    simp only [List.countP_cons, List.countP_nil, decide_eq_false h', Bool.false_eq_true, if_false]
    all_goals rfl

theorem gp_small (q0 c : Nat) (h : c ≤ q0) : gp q0 c = 0 := by
  unfold gp
  rw [List.countP_eq_zero.2]
  · rfl
  · intro M _ hM; have := of_decide_eq_true hM; omega

theorem Gc_rec (c : Nat) : Gc (c + 2) = Gc (c + 1) + Gc c := by
  rw [Gc_fsum, Gc_fsum, Gc_fsum, fsum_succ_left, gp_zero_left, if_neg (by omega), Int.zero_add]
  rw [fsum_congr (fun q0 _ => gp_succ q0 c), fsum_add]
  congr 1
  rw [fsum_split_last, gp_small c c (Nat.le_refl c), Int.add_zero]

/-- (1 − x − x²) · G = x -/
def Vfib : Nat → Int := fun n => if n = 0 then 1 else if n ≤ 2 then -1 else 0

theorem Gc_rat : ∀ n, conv Vfib Gc n = mono 1 n := by
  have hV : ∀ k, Vfib k = mono 0 k - mono 1 k - mono 2 k := by
    intro k; unfold Vfib mono
    by_cases h0 : k = 0
    · subst h0; rfl
    · by_cases h1 : k = 1
      · subst h1; rfl
      · by_cases h2 : k = 2
        · subst h2; rfl
        · simp [h0, h1, h2]; omega
  intro n
  rw [conv_congr_left Gc hV, conv_sub_left, conv_sub_left, conv_mono_left, conv_mono_left,
    conv_mono_left]
  have g0 : Gc 0 = 0 := rfl
  have g1 : Gc 1 = 1 := by rw [Gc_fsum]; simp [fsum, gp_zero_left]
  match n with
  | 0 => simp [g0, mono]
  | 1 => simp [g1, g0, mono]
  | c + 2 =>
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
    rw [show c + 2 - 0 = c + 2 by omega, show c + 2 - 1 = c + 1 by omega,
      show c + 2 - 2 = c by omega, Gc_rec]
    simp only [mono]
    rw [if_neg (by omega)]
    omega

theorem Gc_isRat : IsRatDeg Gc 2 :=
  ⟨mono 1, Vfib, by decide, fun k hk => by simp [mono]; omega,
    fun k hk => by simp [Vfib]; omega, Gc_rat⟩

end BodartDec
