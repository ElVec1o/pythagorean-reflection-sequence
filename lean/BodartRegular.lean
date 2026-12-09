/-
BodartRegular.lean  --  Mathlib-free (Lean core v4.13.0).  Imports BodartQ35.

lamplighter_q35.tex, Proposition `prop:lang`: the language of rigid subsets of Z_{≥0}
(B encoded by the bit word b_0 b_1 ... b_m, b_i = [i ∈ B]) is regular iff I is eventually
periodic.

A deterministic finite automaton (`DFA`) has a state type σ together with a finite list of
states containing every state (so σ is finite).  `runL` reads b_0 first, `runR` reads b_m
first (an automaton for the reversed language; a language is regular iff its reversal is).

Proved:
  * `regular_of_periodic` ("if", step (i) of Theorem B): for eventually periodic I the
    automaton of `BodartQ35.rigid_automaton` is a DFA in this sense (its 2^(K+P+1) states are
    listed explicitly) and recognises the rigid sets, reading b_m first.
  * `periodic_of_regularL`, `periodic_of_regularR` ("only if"), for either reading direction
    and under the weakest hypothesis: the DFA need only be correct on the canonical encodings
    (words ending in 1).  Proof: {0,d} is rigid iff d ∉ I, and the states reached on 1 0^k are
    eventually periodic by the pigeonhole principle (proved here for lists).
  * `rigid_language_iff`: the equivalence.
"Eventually periodic" is on the positive integers (∃ K, P ≥ 1, ∀ d > K, I(d+P) = I(d)), which
for I = -I is eventual periodicity of I ⊂ Z in both directions.
-/
import BodartQ35

namespace BodartRegular
open BodartQ35

structure DFA (σ : Type) where
  init : σ
  next : σ → Bool → σ
  acc : σ → Bool
  states : List σ
  complete : ∀ s : σ, s ∈ states

/-- run reading b_0 first -/
def DFA.runL {σ : Type} (M : DFA σ) (w : List Bool) : σ := w.foldl M.next M.init

/-- run reading b_m first -/
def DFA.runR {σ : Type} (M : DFA σ) (w : List Bool) : σ := w.foldr (fun b s => M.next s b) M.init

def EventuallyPeriodic (I : Int → Bool) : Prop :=
  ∃ K P : Nat, 0 < P ∧ ∀ d : Int, (K : Int) < d → I (d + P) = I d

/-! ## Finiteness of the automaton of Theorem B (i) -/

def fcons {n : Nat} (b : Bool) (f : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun i => if h : i.val = 0 then b else f ⟨i.val - 1, by have := i.isLt; omega⟩

def ftail {n : Nat} (f : Fin (n + 1) → Bool) : Fin n → Bool :=
  fun i => f ⟨i.val + 1, by have := i.isLt; omega⟩

/-- all functions Fin n → Bool -/
def allFns : (n : Nat) → List (Fin n → Bool)
  | 0 => [fun i => absurd i.isLt (Nat.not_lt_zero _)]
  | n + 1 => (allFns n).bind (fun f => [fcons false f, fcons true f])

theorem mem_allFns : ∀ (n : Nat) (f : Fin n → Bool), f ∈ allFns n
  | 0, f => by
    simp only [allFns, List.mem_singleton]
    funext i; exact absurd i.isLt (Nat.not_lt_zero _)
  | n + 1, f => by
    simp only [allFns, List.mem_bind]
    refine ⟨ftail f, mem_allFns n _, ?_⟩
    have e : fcons (f ⟨0, by omega⟩) (ftail f) = f := by
      funext i
      unfold fcons ftail
      split
      · rename_i h; congr 1; exact Fin.ext h.symm
      · rename_i h; congr 1; apply Fin.ext; simp; omega
    cases h0 : f ⟨0, by omega⟩
    · rw [h0] at e; simp [e]
    · rw [h0] at e; simp [e]

/-- the automaton of `BodartQ35.rigid_automaton` as a DFA -/
def rigidDFA (I : Int → Bool) (K P : Nat) (hP : 0 < P) : DFA (State K P) where
  init := initState K P
  next := delta I K P hP
  acc := fun s => s.2
  states := (allFns (K + P)).bind (fun f => [(f, false), (f, true)])
  complete := fun s => by
    simp only [List.mem_bind]
    refine ⟨s.1, mem_allFns _ _, ?_⟩
    cases h : s.2
    · simp [← h]
    · simp [← h]

theorem regular_of_periodic (I : Int → Bool) (hI : EventuallyPeriodic I) :
    ∃ (σ : Type) (M : DFA σ), ∀ w : List Bool, M.acc (M.runR w) = true ↔ RigidSet I (toSet w) := by
  obtain ⟨K, P, hP, hper⟩ := hI
  refine ⟨State K P, rigidDFA I K P hP, fun w => ?_⟩
  exact rigid_automaton I K P hP hper w

/-! ## Pigeonhole for lists -/

theorem pigeonhole {σ : Type} : ∀ (S : List σ) (g : Nat → σ), (∀ k, k ≤ S.length → g k ∈ S) →
    ∃ i j : Nat, i < j ∧ j ≤ S.length ∧ g i = g j
  | [], g, h => absurd (h 0 (Nat.le_refl 0)) (by simp)
  | s :: S, g, h => by
    by_cases h2 : ∃ i j : Nat, i < j ∧ j ≤ S.length + 1 ∧ g i = s ∧ g j = s
    · obtain ⟨i, j, hij, hj, hi, hj'⟩ := h2
      exact ⟨i, j, hij, by simpa using hj, hi.trans hj'.symm⟩
    · by_cases h3 : ∃ k : Nat, k ≤ S.length + 1 ∧ g k = s
      · obtain ⟨k0, hk0, hgk0⟩ := h3
        let g' : Nat → σ := fun k => if k < k0 then g k else g (k + 1)
        have hg' : ∀ k, k ≤ S.length → g' k ∈ S := by
          intro k hk
          have hmem : ∀ k', k' ≤ S.length + 1 → k' ≠ k0 → g k' ∈ S := by
            intro k' hk' hne
            have := h k' (by simpa using hk')
            rcases List.mem_cons.1 this with e | e
            · exfalso
              rcases Nat.lt_or_gt_of_ne hne with hl | hl
              · exact h2 ⟨k', k0, hl, hk0, e, hgk0⟩
              · exact h2 ⟨k0, k', hl, hk', hgk0, e⟩
            · exact e
          simp only [g']
          split
          · exact hmem k (by omega) (by omega)
          · exact hmem (k + 1) (by omega) (by omega)
        obtain ⟨i, j, hij, hj, he⟩ := pigeonhole S g' hg'
        simp only [g'] at he
        refine ⟨if i < k0 then i else i + 1, if j < k0 then j else j + 1, ?_, ?_, ?_⟩
        · split <;> split <;> omega
        · simp only [List.length_cons]; split <;> omega
        · split <;> split <;> simp_all
      · have hg : ∀ k, k ≤ S.length → g k ∈ S := by
          intro k hk
          have := h k (by simp; omega)
          rcases List.mem_cons.1 this with e | e
          · exact absurd ⟨k, by omega, e⟩ h3
          · exact e
        obtain ⟨i, j, hij, hj, he⟩ := pigeonhole S g hg
        exact ⟨i, j, hij, by simp; omega, he⟩

/-! ## "Only if" -/

/-- the word 1 0^(d-1) 1, encoding {0, d} -/
def pairWord (d : Nat) : List Bool := [true] ++ List.replicate (d - 1) false ++ [true]

theorem posList_tail : ∀ (m : Nat) (k : Int),
    posList k (List.replicate m false ++ [true]) = [k + m]
  | 0, k => by simp [posList]
  | m + 1, k => by
    show posList (k + 1) (List.replicate m false ++ [true]) = _
    rw [posList_tail m (k + 1)]
    have : k + 1 + (m : Int) = k + ((m + 1 : Nat) : Int) := by omega
    rw [this]

theorem toSet_pairWord (d : Nat) (hd : 1 ≤ d) : toSet (pairWord d) = [0, (d : Int)] := by
  show posList 0 (true :: (List.replicate (d - 1) false ++ [true])) = _
  simp only [posList, if_true]
  rw [posList_tail]
  congr 2; omega

theorem rigid_pair (I : Int → Bool) (d : Nat) (hd : 1 ≤ d) :
    RigidSet I (toSet (pairWord d)) ↔ I d = false := by
  rw [toSet_pairWord d hd]
  have h0 : CR I [0, (d : Int)] 0 = ind (I d) := by
    simp [CR, ssum, ind, show (0 : Int) < d by omega]
  have h1 : CR I [0, (d : Int)] d = 0 := by
    simp [CR, ssum, ind, show ¬ (d : Int) < 0 by omega]
  constructor
  · intro h
    have := h 0 (by simp)
    rw [h0] at this
    cases hI : I d <;> simp_all [ind]
  · intro h i hi
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi
    · subst hi; rw [h0, h]; rfl
    · subst hi; rw [h1]

def iterF {σ : Type} (M : DFA σ) : Nat → σ → σ
  | 0, s => s
  | k + 1, s => M.next (iterF M k s) false

theorem rep_succ_eq (k : Nat) : List.replicate (k + 1) false = List.replicate k false ++ [false] := by
  show _ = List.replicate k false ++ List.replicate 1 false
  rw [List.append_replicate_replicate]

theorem foldl_rep {σ : Type} (M : DFA σ) : ∀ (k : Nat) (s : σ),
    (List.replicate k false).foldl M.next s = iterF M k s
  | 0, _ => rfl
  | k + 1, s => by
    rw [rep_succ_eq, List.foldl_append, foldl_rep M k s]; rfl

theorem foldr_rep {σ : Type} (M : DFA σ) : ∀ (k : Nat) (s : σ),
    (List.replicate k false).foldr (fun b s => M.next s b) s = iterF M k s
  | 0, _ => rfl
  | k + 1, s => by
    show M.next ((List.replicate k false).foldr (fun b s => M.next s b) s) false = _
    rw [foldr_rep M k s]; rfl

theorem iterF_add {σ : Type} (M : DFA σ) (s : σ) : ∀ a b : Nat,
    iterF M (a + b) s = iterF M b (iterF M a s)
  | _, 0 => rfl
  | a, b + 1 => by
    show M.next (iterF M (a + b) s) false = M.next (iterF M b (iterF M a s)) false
    rw [iterF_add M s a b]

/-- core: if the acceptance of 1 0^(d-1) 1 is a function of the state reached on 1 0^(d-1),
    for states of a finite automaton, then I is eventually periodic -/
theorem periodic_core {σ : Type} (M : DFA σ) (I : Int → Bool) (s1 : σ)
    (hacc : ∀ d : Nat, 1 ≤ d → (M.acc (M.next (iterF M (d - 1) s1) true) = true ↔ I d = false)) :
    EventuallyPeriodic I := by
  obtain ⟨i, j, hij, _, he⟩ := pigeonhole M.states (fun k => iterF M k s1)
    (fun k _ => M.complete _)
  refine ⟨i, j - i, by omega, fun d hd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n : Nat, d = (n : Int) := ⟨d.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
  have hn : i < n := by omega
  have hstate : iterF M (n + (j - i) - 1) s1 = iterF M (n - 1) s1 := by
    have e1 : n + (j - i) - 1 = j + (n - 1 - i) := by omega
    have e2 : n - 1 = i + (n - 1 - i) := by omega
    rw [e1, iterF_add, ← he, ← iterF_add, ← e2]
  have a1 := hacc (n + (j - i)) (by omega)
  have a2 := hacc n (by omega)
  rw [hstate] at a1
  have ecast : ((n + (j - i) : Nat) : Int) = (n : Int) + ((j - i : Nat) : Int) := by omega
  rw [ecast] at a1
  cases h1 : I ((n : Int) + ((j - i : Nat) : Int)) <;> cases h2 : I (n : Int) <;> simp_all

/-- **Prop. lang, "only if"** (automaton reading b_0 first, correct on canonical words) -/
theorem periodic_of_regularL (I : Int → Bool) {σ : Type} (M : DFA σ)
    (hM : ∀ w : List Bool, (∃ u, w = u ++ [true]) →
      (M.acc (M.runL w) = true ↔ RigidSet I (toSet w))) : EventuallyPeriodic I := by
  refine periodic_core M I (M.next M.init true) (fun d hd => ?_)
  have h := hM (pairWord d) ⟨[true] ++ List.replicate (d - 1) false, rfl⟩
  rw [rigid_pair I d hd] at h
  rw [← h]
  unfold DFA.runL pairWord
  rw [List.foldl_append, List.foldl_append, foldl_rep]
  rfl

/-- **Prop. lang, "only if"** (automaton reading b_m first, correct on canonical words) -/
theorem periodic_of_regularR (I : Int → Bool) {σ : Type} (M : DFA σ)
    (hM : ∀ w : List Bool, (∃ u, w = u ++ [true]) →
      (M.acc (M.runR w) = true ↔ RigidSet I (toSet w))) : EventuallyPeriodic I := by
  refine periodic_core M I (M.next M.init true) (fun d hd => ?_)
  have h := hM (pairWord d) ⟨[true] ++ List.replicate (d - 1) false, rfl⟩
  rw [rigid_pair I d hd] at h
  rw [← h]
  unfold DFA.runR pairWord
  rw [List.foldr_append, List.foldr_append, foldr_rep]
  rfl

/-- **Proposition `prop:lang`.** The language of rigid subsets of Z_{≥0} is recognised by a
    finite automaton iff I is eventually periodic. -/
theorem rigid_language_iff (I : Int → Bool) :
    (∃ (σ : Type) (M : DFA σ), ∀ w : List Bool, M.acc (M.runR w) = true ↔ RigidSet I (toSet w))
      ↔ EventuallyPeriodic I := by
  constructor
  · rintro ⟨σ, M, hM⟩
    exact periodic_of_regularR I M (fun w _ => hM w)
  · exact regular_of_periodic I

end BodartRegular
