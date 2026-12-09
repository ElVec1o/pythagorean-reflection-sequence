/-
BodartSigState.lean  --  Mathlib-free (Lean core v4.13.0).  Imports BodartRecur, BodartRegular,
BodartListUtil.

Theorem thm:B of lamplighter_q35.tex, steps (i)–(iii), as one finite-state description of
rigid sets.  Fix K ≥ 0, P ≥ 1 with I(d+P) = I(d) for d > K.  For a finite B ⊂ Z_{≥0} let

  * Sv(B)(j) = #{c ∈ B : c + 1 + j ∈ I} mod 2            (j < K+P)   -- the automaton of (i)
  * rig(B)  = [B rigid]
  * win(B)(i) = [i ∈ B]                                    (i ≤ K)     -- B ∩ [0,K], step (ii)
  * Np(B)(r) = #{c ∈ B : c > K, c − K − 1 ≡ r (mod P)} mod 2 (r < P)   -- the n_r of step (ii)

and `stateOf B` the tuple of these.  Every B ⊂ Z_{≥0} is built from ∅ by the moves
B ↦ B+1 and B ↦ {0} ∪ (B+1) (`sh false`, `sh true`), and

  * `stateOf_sh`  : stateOf (sh b C) = delta (stateOf C) b  -- a deterministic automaton;
  * `rig`         : the rigidity flag of stateOf B is [B rigid];
  * `kap_correct` : κ'(B₁,B₂) = #{(i,j) ∈ B₁ × B₂ : j ≥ 1, i + j ∈ I} mod 2 is a function
                    `Kap` of (stateOf B₁, stateOf B₂)  (step (iii));
  * `states`      : an explicit repetition-free list containing every state.
-/
import BodartRecur
import BodartRegular
import BodartListUtil

namespace BodartSig
open BodartQ35 BodartBox BodartRecur BodartRegular BodartListUtil

instance finFunDecEq (n : Nat) : DecidableEq (Fin n → Bool) := fun f g =>
  decidable_of_iff (∀ i, f i = g i) ⟨funext, fun h _ => h ▸ rfl⟩

/-- the two moves: sh false C = C + 1, sh true C = {0} ∪ (C + 1) -/
def sh (b : Bool) (C : List Int) : List Int := if b then 0 :: shift C else shift C

def Nonneg (B : List Int) : Prop := ∀ c ∈ B, 0 ≤ c

def Sv (I : Int → Bool) (B : List Int) (j : Nat) : Bool := par (ssum (fun c => ind (I (c + 1 + j))) B)

def Np (K P : Nat) (B : List Int) (r : Nat) : Bool :=
  par (ssum (fun c => ind (decide ((K : Int) < c ∧ (c - K - 1) % (P : Int) = r))) B)

abbrev St (K P : Nat) : Type := (Fin (K + P) → Bool) × Bool × (Fin (K + 1) → Bool) × (Fin P → Bool)

instance (K P : Nat) : DecidableEq (St K P) := inferInstance

def stateOf (I : Int → Bool) (K P : Nat) (B : List Int) : St K P :=
  (fun j => Sv I B j.val, decide (RigidSet I B), fun i => decide ((i.val : Int) ∈ B),
   fun r => Np K P B r.val)

def prv (P r : Nat) : Nat := if r = 0 then P - 1 else r - 1

theorem prv_lt {P r : Nat} (h : r < P) : prv P r < P := by unfold prv; split <;> omega

def delta (I : Int → Bool) (K P : Nat) (hP : 0 < P) (s : St K P) (b : Bool) : St K P :=
  (fun j => xor (b && I ((j.val : Int) + 1))
      (if h : j.val + 1 < K + P then s.1 ⟨j.val + 1, h⟩ else s.1 ⟨K, by omega⟩),
   s.2.1 && !(b && s.1 ⟨0, by omega⟩),
   fun i => if h : i.val = 0 then b else s.2.2.1 ⟨i.val - 1, by have := i.isLt; omega⟩,
   fun r => xor (s.2.2.2 ⟨prv P r.val, prv_lt r.isLt⟩) (s.2.2.1 ⟨K, by omega⟩ && decide (r.val = 0)))

/-! ## Elementary facts about the moves -/

theorem ssum_shift (f : Int → Nat) (C : List Int) : ssum f (shift C) = ssum (fun c => f (c + 1)) C :=
  ssum_map f (· + 1) C

theorem ssum_sh (f : Int → Nat) (b : Bool) (C : List Int) :
    ssum f (sh b C) = (if b then f 0 else 0) + ssum (fun c => f (c + 1)) C := by
  cases b
  · show ssum f (shift C) = 0 + _; rw [ssum_shift, Nat.zero_add]
  · show f 0 + ssum f (shift C) = f 0 + _; rw [ssum_shift]

theorem par_ite (b : Bool) (m n : Nat) :
    par ((if b then m else 0) + n) = xor (b && par m) (par n) := by
  rw [par_add]; cases b <;> simp [par]

theorem mem_sh {b : Bool} {C : List Int} (hC : Nonneg C) (x : Int) :
    x ∈ sh b C ↔ (x = 0 ∧ b = true) ∨ (1 ≤ x ∧ x - 1 ∈ C) := by
  have hs : x ∈ shift C ↔ 1 ≤ x ∧ x - 1 ∈ C := by
    unfold shift
    rw [List.mem_map]
    constructor
    · rintro ⟨c, hc, rfl⟩
      have := hC c hc
      refine ⟨by omega, ?_⟩
      rw [show c + 1 - 1 = c by omega]; exact hc
    · rintro ⟨_, h⟩; exact ⟨x - 1, h, by omega⟩
  cases b
  · show x ∈ shift C ↔ _
    rw [hs]; simp
  · show x ∈ 0 :: shift C ↔ _
    rw [List.mem_cons, hs]
    constructor
    · rintro (h | h)
      · exact Or.inl ⟨h, rfl⟩
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h.1
      · exact Or.inr h

theorem nonneg_sh (b : Bool) {C : List Int} (hC : Nonneg C) : Nonneg (sh b C) := by
  intro x hx
  rcases (mem_sh hC x).1 hx with h | h <;> omega

theorem sorted_sh (b : Bool) {C : List Int} (hC : Nonneg C) (hs : Sorted C) : Sorted (sh b C) := by
  have h1 : Sorted (shift C) := by
    unfold shift Sorted
    rw [List.pairwise_map]
    exact List.Pairwise.imp (fun h => by omega) hs
  cases b
  · exact h1
  · show Sorted (0 :: shift C)
    rw [sorted_cons]
    refine ⟨fun y hy => ?_, h1⟩
    have := (mem_sh (b := false) hC y).1 hy
    rcases this with h | h
    · exact absurd h.2 (by decide)
    · omega

/-! ## The update laws -/

theorem Sv_sh (I : Int → Bool) (b : Bool) (C : List Int) (j : Nat) :
    Sv I (sh b C) j = xor (b && I ((j : Int) + 1)) (Sv I C (j + 1)) := by
  unfold Sv
  rw [ssum_sh, par_ite]
  have e1 : ind (I (0 + 1 + (j : Int))) = ind (I ((j : Int) + 1)) := by congr 2; omega
  have e2 : ssum (fun c => ind (I (c + 1 + 1 + (j : Int)))) C =
      ssum (fun c => ind (I (c + 1 + ((j + 1 : Nat) : Int)))) C :=
    ssum_congr (fun c _ => by congr 2; omega)
  rw [e1, e2, par_ind]

theorem Sv_period (I : Int → Bool) (K P : Nat) (hper : ∀ d : Int, (K : Int) < d → I (d + P) = I d)
    {C : List Int} (hC : Nonneg C) (j : Nat) (hj : K ≤ j) : Sv I C (j + P) = Sv I C j := by
  unfold Sv
  congr 1
  apply ssum_congr
  intro c hc
  have := hC c hc
  rw [show c + 1 + ((j + P : Nat) : Int) = (c + 1 + j) + P by omega, hper _ (by omega)]

theorem par_eq_false_iff (n : Nat) : par n = false ↔ n % 2 = 0 := by
  unfold par
  constructor
  · intro h
    have : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases this with h1 | h1
    · exact h1
    · rw [h1] at h; exact absurd h (by decide)
  · intro h; rw [h]; rfl

theorem rigid_sh (I : Int → Bool) (b : Bool) {C : List Int} (hC : Nonneg C) :
    RigidSet I (sh b C) ↔ RigidSet I C ∧ (b && Sv I C 0) = false := by
  cases b
  · show RigidSet I (shift C) ↔ _
    rw [rigid_shift]; simp
  · show RigidSet I (0 :: shift C) ↔ _
    rw [rigid_zero_shift I C hC]
    have e : lam I C = ssum (fun c => ind (I (c + 1 + ((0 : Nat) : Int)))) C :=
      ssum_congr (fun c _ => by congr 2; omega)
    simp only [Bool.true_and, Sv, e, par_eq_false_iff]

/-- the parity counter for the residue classes -/
theorem emod_bounds (x : Int) (P : Nat) (hP : 0 < P) : 0 ≤ x % (P : Int) ∧ x % (P : Int) < P :=
  ⟨Int.emod_nonneg x (by omega), Int.emod_lt_of_pos x (by omega)⟩

theorem emod_succ (x : Int) (P : Nat) (hP : 0 < P) (r : Nat) (hr : r < P) :
    (x + 1) % (P : Int) = r ↔ x % (P : Int) = (prv P r : Nat) := by
  have hb := emod_bounds x P hP
  have e : (x + 1) % (P : Int) = (x % (P : Int) + 1) % (P : Int) :=
    (Int.emod_add_emod x (P : Int) 1).symm
  rw [e]
  by_cases hy : x % (P : Int) + 1 < P
  · rw [Int.emod_eq_of_lt (by omega) hy]
    unfold prv; split <;> omega
  · have hy' : x % (P : Int) + 1 = P := by omega
    rw [hy', Int.emod_self]
    unfold prv; split <;> omega

theorem Np_sh (K P : Nat) (hP : 0 < P) (b : Bool) {C : List Int} (hC : Nonneg C) (hs : Sorted C)
    (r : Nat) (hr : r < P) :
    Np K P (sh b C) r = xor (Np K P C (prv P r)) (decide ((K : Int) ∈ C) && decide (r = 0)) := by
  unfold Np
  rw [ssum_sh]
  have h0 : (if b then ind (decide ((K : Int) < 0 ∧ (0 - K - 1) % (P : Int) = r)) else 0) = 0 := by
    cases b
    · rfl
    · rw [if_pos rfl]
      have hA : ¬ ((K : Int) < 0 ∧ (0 - K - 1) % (P : Int) = (r : Int)) :=
        fun h => by have := h.1; omega
      rw [decide_eq_false hA]; rfl
  rw [h0, Nat.zero_add]
  -- split each term
  have hterm : ∀ c ∈ C, ind (decide ((K : Int) < c + 1 ∧ (c + 1 - K - 1) % (P : Int) = r)) =
      ind (decide ((K : Int) < c ∧ (c - K - 1) % (P : Int) = (prv P r : Nat))) +
      ind (decide (c = (K : Int)) && decide (r = 0)) := by
    intro c hc
    by_cases h1 : (K : Int) < c
    · have e := emod_succ (c - K - 1) P hP r hr
      rw [show c - K - 1 + 1 = c + 1 - K - 1 by omega] at e
      rw [decide_eq_false (show ¬ c = (K : Int) by omega), Bool.false_and]
      by_cases h2 : (c - K - 1) % (P : Int) = (prv P r : Nat)
      · rw [decide_eq_true ⟨by omega, e.2 h2⟩, decide_eq_true ⟨h1, h2⟩]; rfl
      · rw [decide_eq_false (fun h => h2 (e.1 h.2)), decide_eq_false (fun h => h2 h.2)]; rfl
    · have hA' : ¬ ((K : Int) < c ∧ (c - K - 1) % (P : Int) = (prv P r : Nat)) := fun h => h1 h.1
      rw [decide_eq_false hA']
      by_cases h3 : c = (K : Int)
      · subst h3
        have hz : ((K : Int) + 1 - K - 1) % (P : Int) = 0 := by
          rw [show (K : Int) + 1 - K - 1 = 0 by omega]; exact Int.zero_emod _
        by_cases hr0 : r = 0
        · have hA : (K : Int) < K + 1 ∧ ((K : Int) + 1 - K - 1) % (P : Int) = (r : Int) :=
            ⟨by omega, by rw [hz, hr0]; rfl⟩
          rw [decide_eq_true hA, decide_eq_true (rfl : (K : Int) = K), decide_eq_true hr0]; rfl
        · have hA : ¬ ((K : Int) < K + 1 ∧ ((K : Int) + 1 - K - 1) % (P : Int) = (r : Int)) :=
            fun h => hr0 (by have h2 := h.2; rw [hz] at h2; omega)
          rw [decide_eq_false hA, decide_eq_false hr0, Bool.and_false]; rfl
      · have hA : ¬ ((K : Int) < c + 1 ∧ (c + 1 - K - 1) % (P : Int) = (r : Int)) :=
          fun h => h3 (by have := h.1; omega)
        rw [decide_eq_false hA, decide_eq_false h3]; rfl
  rw [ssum_congr hterm, ssum_add, par_add]
  congr 1
  -- the K-term
  have hsingle : ∀ (D : List Int), Sorted D → (q : Bool) →
      ssum (fun c => ind (decide (c = (K : Int)) && q)) D = ind (decide ((K : Int) ∈ D) && q) := by
    intro D hD q
    induction D with
    | nil => cases q <;> rfl
    | cons x xs ih =>
      have hD' := sorted_cons.1 hD
      simp only [ssum]
      rw [ih hD'.2]
      by_cases hx : x = (K : Int)
      · have hn : ((K : Int) ∉ xs) := fun h => by have := hD'.1 _ h; omega
        have hm : (K : Int) ∈ x :: xs := by rw [hx]; exact List.mem_cons_self _ _
        rw [decide_eq_true hx, decide_eq_true hm, decide_eq_false hn]
        cases q <;> rfl
      · rw [decide_eq_false hx, Bool.false_and]
        have : ((K : Int) ∈ x :: xs) ↔ ((K : Int) ∈ xs) := by
          rw [List.mem_cons]; constructor
          · rintro (h | h)
            · exact absurd h.symm hx
            · exact h
          · exact Or.inr
        rw [decide_eq_decide.2 this]; exact Nat.zero_add _
  rw [hsingle C hs, par_ind]

theorem stateOf_sh (I : Int → Bool) (K P : Nat) (hP : 0 < P)
    (hper : ∀ d : Int, (K : Int) < d → I (d + P) = I d) (b : Bool) {C : List Int}
    (hC : Nonneg C) (hs : Sorted C) :
    stateOf I K P (sh b C) = delta I K P hP (stateOf I K P C) b := by
  unfold stateOf delta
  simp only
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext j
    show Sv I (sh b C) j.val = _
    rw [Sv_sh]
    congr 1
    split
    · rfl
    · have : j.val + 1 = K + P := by have := j.isLt; omega
      show Sv I C (j.val + 1) = Sv I C K
      rw [this, Sv_period I K P hper hC K (Nat.le_refl K)]
  · show decide (RigidSet I (sh b C)) = (decide (RigidSet I C) && !(b && Sv I C 0))
    by_cases hR : RigidSet I C
    · rw [decide_eq_true hR, Bool.true_and]
      cases hbs : (b && Sv I C 0)
      · rw [decide_eq_true ((rigid_sh I b hC).2 ⟨hR, hbs⟩)]; rfl
      · rw [decide_eq_false (fun h => by have := ((rigid_sh I b hC).1 h).2; rw [hbs] at this; exact absurd this (by decide))]; rfl
    · rw [decide_eq_false hR, decide_eq_false (fun h => hR ((rigid_sh I b hC).1 h).1)]; rfl
  · funext i
    show decide ((i.val : Int) ∈ sh b C) =
      (if h : i.val = 0 then b else decide ((((i.val - 1 : Nat)) : Int) ∈ C))
    by_cases h : i.val = 0
    · rw [dif_pos h, h]
      have : ((0 : Nat) : Int) ∈ sh b C ↔ b = true := by
        rw [mem_sh hC]; constructor
        · rintro (h | h)
          · exact h.2
          · omega
        · intro h; exact Or.inl ⟨rfl, h⟩
      cases b
      · exact decide_eq_false (fun h => absurd (this.1 h) (by decide))
      · exact decide_eq_true (this.2 rfl)
    · rw [dif_neg h]
      apply decide_eq_decide.2
      rw [mem_sh hC]
      constructor
      · rintro (h' | h')
        · omega
        · rw [show ((i.val - 1 : Nat) : Int) = (i.val : Int) - 1 by omega]; exact h'.2
      · intro h'; right
        exact ⟨by omega, by rw [show (i.val : Int) - 1 = ((i.val - 1 : Nat) : Int) by omega]; exact h'⟩
  · funext r
    show Np K P (sh b C) r.val = _
    rw [Np_sh K P hP b hC hs r.val r.isLt]

/-! ## Rigidity flag and the empty set -/

theorem rig (I : Int → Bool) (K P : Nat) (B : List Int) :
    (stateOf I K P B).2.1 = decide (RigidSet I B) := rfl

def init (K P : Nat) : St K P := (fun _ => false, true, fun _ => false, fun _ => false)

theorem stateOf_nil (I : Int → Bool) (K P : Nat) : stateOf I K P [] = init K P := by
  unfold stateOf init
  have hR : RigidSet I [] := fun i hi => absurd hi (List.not_mem_nil _)
  rw [decide_eq_true hR]
  rfl

/-! ## The list of all states -/

theorem fcons_inj {n : Nat} {b b' : Bool} {f f' : Fin n → Bool} (h : fcons b f = fcons b' f') :
    b = b' ∧ f = f' := by
  constructor
  · have := congrFun h ⟨0, by omega⟩
    simpa [fcons] using this
  · funext i
    have := congrFun h ⟨i.val + 1, by omega⟩
    simpa [fcons] using this

theorem allFns_nodup : ∀ n : Nat, (allFns n).Nodup
  | 0 => by simp [allFns]
  | n + 1 => by
    apply nodup_bind _ _ (allFns_nodup n)
    · intro f _
      rw [List.nodup_cons, List.mem_singleton]
      refine ⟨fun h => absurd (fcons_inj h).1 (by decide), List.nodup_cons.2 ⟨List.not_mem_nil _, List.nodup_nil⟩⟩
    · intro f _ f' _ hne x hx hx'
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx hx'
      rcases hx with rfl | rfl <;> rcases hx' with h | h <;> exact hne (fcons_inj h).2

def states (K P : Nat) : List (St K P) :=
  prodL (allFns (K + P)) (prodL [false, true] (prodL (allFns (K + 1)) (allFns P)))

theorem mem_states (K P : Nat) (s : St K P) : s ∈ states K P := by
  unfold states
  rw [mem_prodL, mem_prodL, mem_prodL]
  refine ⟨mem_allFns _ _, ?_, mem_allFns _ _, mem_allFns _ _⟩
  cases s.2.1 <;> simp

theorem states_nodup (K P : Nat) : (states K P).Nodup :=
  nodup_prodL _ _ (allFns_nodup _)
    (nodup_prodL _ _ (by decide) (nodup_prodL _ _ (allFns_nodup _) (allFns_nodup _)))

end BodartSig
