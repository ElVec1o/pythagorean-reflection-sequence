/-
BodartTSeries.lean  --  Mathlib-free (Lean core v4.13.0).

Theorem thm:B of lamplighter_q35.tex, step (ii): for eventually periodic I (I(d+P) = I(d) for
d > K, P ≥ 1) and every automaton state t, the series

    Tst_t(x) = Σ { x^{w(B)} : B ⊂ Z_{≥0} finite, stateOf B = t },   w(B) = |B| + 2 max(B ∪ {0}),

is rational, with an explicit degree bound `degT K P` (`Tst_rat`).  By BodartSigState the state
determines rigidity, B ∩ [0,K], the parities n_r and (with a second state) κ; so this contains
the rationality of the paper's signature series T_s.

The count: sets with maximum M are `setsMax M` (BodartRecur); `Fst t n` counts the nonempty
ones, `Tst t n` adds the empty set.  `allSets N` is a repetition-free list of all B ⊂ [0,N]
(`mem_allSets`, `allSets_nodup`) and `count_allSets` identifies the coefficients of Tst with
counts over it.
-/
import BodartSigState
import BodartAutoSeries

namespace BodartTSeries
open BodartQ35 BodartBox BodartRecur BodartRegular BodartSig BodartListUtil BodartRational
  BodartRatAlg BodartAuto

variable (I : Int → Bool) (K P : Nat)

/-- #{B : max B = M, stateOf B = t, 2M + |B| = n} -/
def cntM (M : Nat) (t : St K P) (n : Nat) : Int :=
  ((setsMax M).countP (fun B => decide (stateOf I K P B = t ∧ 2 * M + B.length = n)) : Int)

/-- nonempty sets in state t, by weight -/
def Fst (t : St K P) (n : Nat) : Int := fsum (fun M => cntM I K P M t n) (n + 1)

/-- all sets in state t, by weight w(B) -/
def Tst (t : St K P) (n : Nat) : Int := (if t = init K P ∧ n = 0 then 1 else 0) + Fst I K P t n

/-! ## List lemmas -/

theorem getD_mem {α : Type} : ∀ (S : List α) (d : α) (j : Nat), j < S.length → S.getD j d ∈ S
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | x :: S, d, 0, _ => List.mem_cons_self _ _
  | x :: S, d, j + 1, h => List.mem_cons_of_mem _ (getD_mem S d j (by simp at h; omega))

theorem exists_index {α : Type} : ∀ (S : List α) (d : α) (x : α), x ∈ S → ∃ i, i < S.length ∧ S.getD i d = x
  | [], _, _, h => absurd h (List.not_mem_nil _)
  | y :: S, d, x, h => by
    rcases List.mem_cons.1 h with e | e
    · exact ⟨0, by simp, e.symm⟩
    · obtain ⟨i, hi, hx⟩ := exists_index S d x e
      exact ⟨i + 1, by simp; omega, hx⟩

/-- in a repetition-free list each member occurs at exactly one index -/
theorem index_count {α : Type} [DecidableEq α] : ∀ (S : List α) (d x : α), S.Nodup → x ∈ S →
    fsum (fun j => if S.getD j d = x then (1 : Int) else 0) S.length = 1
  | [], _, _, _, h => absurd h (List.not_mem_nil _)
  | y :: S, d, x, hn, h => by
    rw [List.nodup_cons] at hn
    show fsum _ (S.length + 1) = 1
    rw [fsum_succ_left]
    show (if y = x then (1 : Int) else 0) + fsum (fun j => if S.getD j d = x then (1 : Int) else 0) S.length = 1
    by_cases hy : y = x
    · rw [if_pos hy, fsum_zero]
      · rfl
      · intro k hk
        rw [if_neg (fun (e : S.getD k d = x) => hn.1 (by rw [hy, ← e]; exact getD_mem S d k hk))]
    · rcases List.mem_cons.1 h with e | e
      · exact absurd e.symm hy
      · rw [if_neg hy, index_count S d x hn.2 e]; rfl

theorem lsum_fsum {β : Type} (F : β → Nat → Int) (l : List β) : ∀ N : Nat,
    lsum (fun x => fsum (fun j => F x j) N) l = fsum (fun j => lsum (fun x => F x j) l) N
  | 0 => by simp only [fsum]; exact lsum_zero l
  | N + 1 => by simp only [fsum]; rw [lsum_add, lsum_fsum F l N]

theorem fsum_ext_zero (g : Nat → Int) (N : Nat) : ∀ d : Nat, (∀ k, N ≤ k → k < N + d → g k = 0) →
    fsum g (N + d) = fsum g N
  | 0, _ => rfl
  | d + 1, h => by
    show fsum g (N + d) + g (N + d) = _
    rw [fsum_ext_zero g N d (fun k h1 h2 => h k h1 (by omega)), h (N + d) (by omega) (by omega)]
    omega

/-! ## The recursion -/

theorem setsMax_zero : setsMax 0 = [[0]] := by decide

theorem mem_setsMax_props {M : Nat} {B : List Int} (h : B ∈ setsMax M) : Nonneg B ∧ Sorted B := by
  have := (mem_setsMax M B).1 h
  exact ⟨fun c hc => (this.2.1 c hc).1, this.1⟩

theorem length_sh (b : Bool) (C : List Int) : (sh b C).length = C.length + (if b then 1 else 0) := by
  cases b
  · show (shift C).length = _; simp [shift]
  · show (0 :: shift C).length = _; simp [shift]

def wt (b : Bool) : Nat := if b then 3 else 2

def S0 : List (St K P) := states K P

/-- grouping a count by the state of the set -/
theorem group (hP : 0 < P) (L : List (List Int)) (t : St K P) (b : Bool) (Q : List Int → Bool) :
    (L.countP (fun C => decide (delta I K P hP (stateOf I K P C) b = t) && Q C) : Int) =
      fsum (fun j => if delta I K P hP ((S0 K P).getD j (init K P)) b = t then
        (L.countP (fun C => decide (stateOf I K P C = (S0 K P).getD j (init K P)) && Q C) : Int) else 0)
        (S0 K P).length := by
  rw [countP_lsum]
  have e : ∀ C ∈ L, (if (decide (delta I K P hP (stateOf I K P C) b = t) && Q C) = true then (1 : Int) else 0) =
      fsum (fun j => if delta I K P hP ((S0 K P).getD j (init K P)) b = t then
        (if (decide (stateOf I K P C = (S0 K P).getD j (init K P)) && Q C) = true then 1 else 0) else 0)
        (S0 K P).length := by
    intro C _
    have hc := index_count (S0 K P) (init K P) (stateOf I K P C) (states_nodup K P) (mem_states K P _)
    refine Eq.trans (Int.mul_one _).symm (Eq.trans (congrArg (HMul.hMul _) hc.symm) ?_)
    rw [← fsum_mul_left]
    apply fsum_congr
    intro j _
    by_cases hj : (S0 K P).getD j (init K P) = stateOf I K P C
    · rw [hj, if_pos rfl]
      simp
      by_cases h1 : BodartSig.delta I K P hP (stateOf I K P C) b = t
      · by_cases h2 : Q C = true <;> simp [h1, h2]
      · simp [h1]
    · rw [if_neg hj, Int.mul_zero]
      have : decide (stateOf I K P C = (S0 K P).getD j (init K P)) = false :=
        decide_eq_false (fun h => hj h.symm)
      rw [this]
      simp
  rw [lsum_congr e, lsum_fsum]
  apply fsum_congr
  intro j _
  by_cases h : delta I K P hP ((S0 K P).getD j (init K P)) b = t
  · simp only [if_pos h]
    rw [countP_lsum]
  · simp only [if_neg h]
    exact lsum_zero L

theorem cntM_zero_of_lt (M : Nat) (t : St K P) (n : Nat) (h : n < 2 * M) : cntM I K P M t n = 0 := by
  unfold cntM
  rw [List.countP_eq_zero.2]
  · rfl
  · intro B _ hB
    have := (of_decide_eq_true hB).2
    omega

theorem cntM_succ (hP : 0 < P) (hper : ∀ d : Int, (K : Int) < d → I (d + P) = I d)
    (M : Nat) (t : St K P) (n : Nat) :
    cntM I K P (M + 1) t n =
      fsum (fun j => trm (S0 K P) (init K P) (delta I K P hP) wt (cntM I K P M) t false j n +
        trm (S0 K P) (init K P) (delta I K P hP) wt (cntM I K P M) t true j n) (S0 K P).length := by
  have hb : ∀ b : Bool, ((setsMax M).countP (fun C => decide (stateOf I K P (sh b C) = t ∧
      2 * (M + 1) + (sh b C).length = n)) : Int) =
      fsum (fun j => trm (S0 K P) (init K P) (delta I K P hP) wt (cntM I K P M) t b j n) (S0 K P).length := by
    intro b
    have e1 : (setsMax M).countP (fun C => decide (stateOf I K P (sh b C) = t ∧
        2 * (M + 1) + (sh b C).length = n)) =
        (setsMax M).countP (fun C => decide (delta I K P hP (stateOf I K P C) b = t) &&
          decide (wt b ≤ n ∧ 2 * M + C.length = n - wt b)) := by
      apply List.countP_congr
      intro C hC
      obtain ⟨hn, hs⟩ := mem_setsMax_props hC
      rw [stateOf_sh I K P hP hper b hn hs, length_sh]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      unfold wt
      cases b <;> simp <;> omega
    rw [e1, group I K P hP]
    apply fsum_congr
    intro j _
    unfold trm cntM
    by_cases h : delta I K P hP ((S0 K P).getD j (init K P)) b = t
    · rw [if_pos h]
      by_cases hw : wt b ≤ n
      · rw [if_pos ⟨h, hw⟩]
        congr 1
        apply List.countP_congr
        intro C _
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩; exact ⟨h1, hw, h3⟩
      · rw [if_neg (fun hh => hw hh.2)]
        rw [List.countP_eq_zero.2]
        · rfl
        · intro C _ hC
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hC
          exact hw hC.2.1
    · rw [if_neg h, if_neg (fun hh => h hh.1)]
  have hsplit : cntM I K P (M + 1) t n =
      (((setsMax M).countP (fun C => decide (stateOf I K P (sh false C) = t ∧
        2 * (M + 1) + (sh false C).length = n)) : Nat) : Int) +
      (((setsMax M).countP (fun C => decide (stateOf I K P (sh true C) = t ∧
        2 * (M + 1) + (sh true C).length = n)) : Nat) : Int) := by
    unfold cntM
    rw [setsMax_succ, List.countP_append, List.countP_map, List.countP_map, Int.ofNat_add]
    rfl
  rw [hsplit, hb false, hb true, ← fsum_add]

theorem fsum_swap (G : Nat → Nat → Int) (J : Nat) : ∀ N : Nat,
    fsum (fun M => fsum (fun j => G M j) J) N = fsum (fun j => fsum (fun M => G M j) N) J
  | 0 => by simp only [fsum]; exact (fsum_zero _ J (fun _ _ => rfl)).symm
  | N + 1 => by simp only [fsum]; rw [fsum_swap G J N, fsum_add]

theorem trm_sum (hP : 0 < P) (t : St K P) (b : Bool) (j n : Nat) :
    fsum (fun M => trm (S0 K P) (init K P) (delta I K P hP) wt (cntM I K P M) t b j n) n =
      trm (S0 K P) (init K P) (delta I K P hP) wt (Fst I K P) t b j n := by
  unfold trm
  by_cases h : delta I K P hP ((S0 K P).getD j (init K P)) b = t ∧ wt b ≤ n
  · simp only [if_pos h]
    unfold Fst
    have hw : 2 ≤ wt b := by unfold wt; cases b <;> decide
    have := fsum_ext_zero (fun M => cntM I K P M ((S0 K P).getD j (init K P)) (n - wt b))
      (n - wt b + 1) (n - (n - wt b + 1)) (fun k h1 _ => cntM_zero_of_lt I K P _ _ _ (by omega))
    rw [show n - wt b + 1 + (n - (n - wt b + 1)) = n by omega] at this
    exact this
  · simp only [if_neg h]
    exact fsum_zero _ n (fun _ _ => rfl)

theorem Fst_rec (hP : 0 < P) (hper : ∀ d : Int, (K : Int) < d → I (d + P) = I d)
    (t : St K P) (n : Nat) :
    Fst I K P t n = (if stateOf I K P [0] = t ∧ n = 1 then 1 else 0) +
      fsum (fun j => trm (S0 K P) (init K P) (delta I K P hP) wt (Fst I K P) t false j n +
        trm (S0 K P) (init K P) (delta I K P hP) wt (Fst I K P) t true j n) (S0 K P).length := by
  unfold Fst
  rw [fsum_succ_left]
  have h0 : cntM I K P 0 t n = if stateOf I K P [0] = t ∧ n = 1 then 1 else 0 := by
    unfold cntM
    rw [setsMax_zero]
    by_cases h : stateOf I K P [0] = t ∧ n = 1
    · rw [if_pos h]; simp [h.1, h.2]
    · rw [if_neg h]
      simp only [List.countP_cons, List.countP_nil]
      rw [decide_eq_false (fun hh => h ⟨hh.1, by simp at hh; omega⟩)]
      rfl
  rw [h0]
  congr 1
  rw [fsum_congr (fun M _ => cntM_succ I K P hP hper M t n), fsum_swap]
  apply fsum_congr
  intro j _
  rw [fsum_add]
  rw [trm_sum I K P hP t false j n, trm_sum I K P hP t true j n]
  rfl


/-! ## Rationality -/

def degT (K P : Nat) : Nat := bnd (S0 K P).length (1 + (wt false + wt true))

theorem Fst_rat (hP : 0 < P) (hper : ∀ d : Int, (K : Int) < d → I (d + P) = I d) (t : St K P) :
    IsRatDeg (Fst I K P t) (degT K P) := by
  have hwt : ∀ b, 1 ≤ wt b := fun b => by unfold wt; cases b <;> decide
  have H := auto_rat (S0 K P) (init K P) (delta I K P hP) wt hwt (Fst I K P)
    (fun t n => if stateOf I K P [0] = t ∧ n = 1 then 1 else 0) 1
    (fun i _ => isRatDeg_poly _ _ (fun k hk => by simp only; rw [if_neg (fun h => by have := h.2; omega)]))
    (fun i _ n => Fst_rec I K P hP hper _ n)
  obtain ⟨i, hi, rfl⟩ := exists_index (S0 K P) (init K P) t (mem_states K P t)
  exact H i hi

theorem Tst_rat (hP : 0 < P) (hper : ∀ d : Int, (K : Int) < d → I (d + P) = I d) (t : St K P) :
    IsRatDeg (Tst I K P t) (degT K P) := by
  have h0 : IsRatDeg (fun n => if t = init K P ∧ n = 0 then (1 : Int) else 0) 0 :=
    isRatDeg_poly _ _ (fun k hk => by rw [if_neg (fun h => by have := h.2; omega)])
  have := isRatDeg_add h0 (Fst_rat I K P hP hper t)
  rw [Nat.zero_add] at this
  exact this

/-! ## All finite subsets of [0,N] -/

def allSets (N : Nat) : List (List Int) := [] :: (List.range (N + 1)).bind setsMax

theorem hA_of_setsMax {M : Nat} {B : List Int} (h : B ∈ setsMax M) : hA B = M := by
  obtain ⟨_, hb, hM⟩ := (mem_setsMax M B).1 h
  have h1 := le_hA hM
  have h2 : hA B ≤ M := hA_le (by omega) (fun y hy => (hb y hy).2)
  omega

theorem mem_allSets (N : Nat) (B : List Int) :
    B ∈ allSets N ↔ Sorted B ∧ ∀ x ∈ B, 0 ≤ x ∧ x ≤ N := by
  unfold allSets
  rw [List.mem_cons, List.mem_bind]
  constructor
  · rintro (rfl | ⟨M, hM, hB⟩)
    · exact ⟨List.Pairwise.nil, fun x hx => absurd hx (List.not_mem_nil _)⟩
    · obtain ⟨hs, hb, _⟩ := (mem_setsMax M B).1 hB
      have := List.mem_range.1 hM
      exact ⟨hs, fun x hx => ⟨(hb x hx).1, by have := (hb x hx).2; omega⟩⟩
  · rintro ⟨hs, hb⟩
    cases B with
    | nil => exact Or.inl rfl
    | cons y ys =>
      right
      have hy := hb y (List.mem_cons_self _ _)
      have hge : 0 ≤ hA (y :: ys) := hA_nonneg _
      obtain ⟨M, hM⟩ := Int.eq_ofNat_of_zero_le hge
      have hmem : (M : Int) ∈ y :: ys := by
        rcases hA_cases (y :: ys) with h | h
        · have h1 := le_hA (List.mem_cons_self y ys)
          have : y = 0 := by omega
          rw [← hM, h, ← this]; exact List.mem_cons_self _ _
        · rw [← hM]; exact h
      have hMN : M ≤ N := by have := (hb _ hmem).2; omega
      refine ⟨M, List.mem_range.2 (by omega), (mem_setsMax M _).2 ⟨hs, fun x hx => ⟨(hb x hx).1, ?_⟩, hmem⟩⟩
      have := le_hA hx; omega

theorem allSets_nodup (N : Nat) : (allSets N).Nodup := by
  unfold allSets
  rw [List.nodup_cons]
  constructor
  · intro h
    rw [List.mem_bind] at h
    obtain ⟨M, _, hM⟩ := h
    have := ((mem_setsMax M []).1 hM).2.2
    exact absurd this (List.not_mem_nil _)
  · apply nodup_bind _ _ (List.nodup_range _)
    · intro M _; exact setsMax_nodup M
    · intro M _ M' _ hne B hB hB'
      have := hA_of_setsMax hB
      have := hA_of_setsMax hB'
      exact hne (by omega)

/-- w(B) = |B| + 2 max(B ∪ {0}) -/
def wN (B : List Int) : Nat := B.length + 2 * (hA B).toNat

theorem lsum_range (f : Nat → Int) : ∀ n, lsum f (List.range n) = fsum f n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, lsum_append, lsum_range f n]
    simp only [lsum, fsum]; omega

theorem count_allSets (t : St K P) (N a : Nat) (ha : a ≤ N) :
    lsum (fun B => if stateOf I K P B = t ∧ wN B = a then (1 : Int) else 0) (allSets N) = Tst I K P t a := by
  unfold allSets Tst Fst
  simp only [lsum]
  rw [lsum_bind, lsum_range]
  congr 1
  · rw [stateOf_nil]
    by_cases h : init K P = t ∧ a = 0
    · rw [if_pos ⟨h.1, by simp [wN, hA]; omega⟩, if_pos ⟨h.1.symm, h.2⟩]
    · rw [if_neg (fun hh => h ⟨hh.1, by have := hh.2; simp [wN, hA] at this; omega⟩),
        if_neg (fun hh => h ⟨hh.1.symm, hh.2⟩)]
  · have e : ∀ M, lsum (fun B => if stateOf I K P B = t ∧ wN B = a then (1 : Int) else 0) (setsMax M) =
        cntM I K P M t a := by
      intro M
      unfold cntM
      rw [countP_lsum]
      apply lsum_congr
      intro B hB
      have hw : wN B = 2 * M + B.length := by
        unfold wN; rw [hA_of_setsMax hB]; simp; omega
      rw [hw]
      by_cases h : stateOf I K P B = t ∧ 2 * M + B.length = a
      · rw [if_pos h, decide_eq_true h]; rfl
      · rw [if_neg h, decide_eq_false h]; rfl
    rw [fsum_congr (fun M _ => e M)]
    by_cases hle : a + 1 ≤ N + 1
    · have := fsum_ext_zero (fun M => cntM I K P M t a) (a + 1) (N + 1 - (a + 1))
        (fun k h1 _ => cntM_zero_of_lt I K P _ _ _ (by omega))
      rw [show a + 1 + (N + 1 - (a + 1)) = N + 1 by omega] at this
      exact this
    · omega

end BodartTSeries
