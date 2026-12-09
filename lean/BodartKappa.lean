/-
BodartKappa.lean  --  Mathlib-free (Lean core v4.13.0).  Imports BodartSigState.

Theorem thm:B of lamplighter_q35.tex, step (iii): "κ factors through signatures".
With K, P as in BodartSigState (I(d+P) = I(d) for d > K) and finite B₁, B₂ ⊂ Z_{≥0},

    κ'(B₁,B₂) = #{(i,j) ∈ B₁ × B₂ : j ≥ 1, i + j ∈ I}  mod 2

is a function `Kap` of the two automaton states (`kap_correct`).  (κ' differs from the paper's
κ, which also requires i ≥ 1, by the term [0 ∈ B₁]·c_R^{B₂}(0); for rigid B₂ the two have the
same parity, see BodartDecZero.kappa_par.)
-/
import BodartSigState

namespace BodartKappa
open BodartQ35 BodartBox BodartRecur BodartRegular BodartSig

/-! ## Boolean (mod 2) sums -/

def xs (g : Int → Bool) : List Int → Bool
  | [] => false
  | x :: l => xor (g x) (xs g l)

def bfold (g : Nat → Bool) : Nat → Bool
  | 0 => false
  | n + 1 => xor (bfold g n) (g n)

theorem par_ssum (f : Int → Nat) : ∀ B : List Int, par (ssum f B) = xs (fun c => par (f c)) B
  | [] => rfl
  | x :: l => by simp only [ssum, xs]; rw [par_add, par_ssum f l]

theorem xor4 (a b c d : Bool) : xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem xs_xor (g h : Int → Bool) : ∀ B : List Int,
    xs (fun c => xor (g c) (h c)) B = xor (xs g B) (xs h B)
  | [] => rfl
  | x :: l => by simp only [xs]; rw [xs_xor g h l, xor4]

theorem xs_and (g : Int → Bool) (v : Bool) : ∀ B : List Int, xs (fun c => g c && v) B = (xs g B && v)
  | [] => by simp [xs]
  | x :: l => by
    simp only [xs]; rw [xs_and g v l]
    cases g x <;> cases xs g l <;> cases v <;> rfl

theorem xs_congr {g h : Int → Bool} : ∀ {B : List Int}, (∀ c ∈ B, g c = h c) → xs g B = xs h B
  | [], _ => rfl
  | x :: l, H => by
    simp only [xs]
    rw [H x (List.mem_cons_self _ _), xs_congr (fun c hc => H c (List.mem_cons_of_mem _ hc))]

theorem xs_bfold (G : Int → Nat → Bool) (B : List Int) : ∀ N : Nat,
    xs (fun c => bfold (G c) N) B = bfold (fun m => xs (fun c => G c m) B) N
  | 0 => by
    induction B with
    | nil => rfl
    | cons x l ih => simp only [xs, bfold] at *; rw [ih]; rfl
  | N + 1 => by
    simp only [bfold]
    rw [xs_xor, xs_bfold G B N]

theorem bfold_congr {g h : Nat → Bool} : ∀ {N : Nat}, (∀ m, m < N → g m = h m) → bfold g N = bfold h N
  | 0, _ => rfl
  | N + 1, H => by
    simp only [bfold]
    rw [bfold_congr (fun m hm => H m (by omega)), H N (by omega)]

theorem bfold_false (N : Nat) : bfold (fun _ => false) N = false := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [bfold, ih]; rfl

theorem bfold_single (a : Nat) (v : Bool) : ∀ N : Nat,
    bfold (fun m => decide (m = a) && v) N = (decide (a < N) && v)
  | 0 => by simp [bfold]
  | N + 1 => by
    simp only [bfold]
    rw [bfold_single a v N]
    by_cases h1 : a < N
    · rw [decide_eq_true h1, decide_eq_false (show ¬ N = a by omega),
        decide_eq_true (show a < N + 1 by omega)]
      cases v <;> rfl
    · by_cases h2 : N = a
      · subst h2
        rw [decide_eq_false h1, decide_eq_true rfl, decide_eq_true (Nat.lt_succ_self _)]
        cases v <;> rfl
      · rw [decide_eq_false h1, decide_eq_false h2, decide_eq_false (show ¬ a < N + 1 by omega)]
        rfl

theorem xs_single (a : Int) (v : Bool) : ∀ (B : List Int), Sorted B →
    xs (fun c => decide (c = a) && v) B = (decide (a ∈ B) && v)
  | [], _ => by simp [xs]
  | x :: l, hs => by
    have hs' := sorted_cons.1 hs
    simp only [xs]
    rw [xs_single a v l hs'.2]
    by_cases hx : x = a
    · subst hx
      have hn : x ∉ l := fun h => by have := hs'.1 x h; omega
      rw [decide_eq_true rfl, decide_eq_true (List.mem_cons_self _ _), decide_eq_false hn]
      cases v <;> rfl
    · have : (a ∈ x :: l) ↔ (a ∈ l) := by
        rw [List.mem_cons]; constructor
        · rintro (h | h)
          · exact absurd h.symm hx
          · exact h
        · exact Or.inr
      rw [decide_eq_false hx, decide_eq_decide.2 this]
      cases (decide (a ∈ l)) <;> cases v <;> rfl

/-! ## κ' and its factorisation -/

/-- κ'(B₁,B₂) = #{(i,j) ∈ B₁ × B₂ : j ≥ 1, i + j ∈ I} -/
def kappa' (I : Int → Bool) (B₁ B₂ : List Int) : Nat :=
  ssum (fun j => if 1 ≤ j then ssum (fun i => ind (I (i + j))) B₁ else 0) B₂

/-- the parity of κ' read off the two states -/
def Kap (K P : Nat) (s₁ s₂ : St K P) : Bool :=
  xor (bfold (fun m => if h : m < K then s₂.2.2.1 ⟨m + 1, by omega⟩ && s₁.1 ⟨m, by omega⟩ else false) K)
      (bfold (fun r => if h : r < P then s₂.2.2.2 ⟨r, h⟩ && s₁.1 ⟨K + r, by omega⟩ else false) P)

theorem kap_correct (I : Int → Bool) (K P : Nat) (hP : 0 < P)
    (hper : ∀ d : Int, (K : Int) < d → I (d + P) = I d)
    (B₁ B₂ : List Int) (h₁ : Nonneg B₁) (h₂ : Nonneg B₂) (hs₂ : Sorted B₂) :
    par (kappa' I B₁ B₂) = Kap K P (stateOf I K P B₁) (stateOf I K P B₂) := by
  let hp : Int → Bool := fun j => par (ssum (fun i => ind (I (i + j))) B₁)
  -- step 1: to Boolean sums
  have s1 : par (kappa' I B₁ B₂) = xs (fun j => if 1 ≤ j then hp j else false) B₂ := by
    unfold kappa'
    rw [par_ssum]
    apply xs_congr
    intro j _
    split <;> rfl
  -- periodicity of hp
  have hpP : ∀ j : Int, (K : Int) < j → hp (j + P) = hp j := by
    intro j hj
    show par (ssum _ B₁) = par (ssum _ B₁)
    congr 1
    apply ssum_congr
    intro i hi
    have := h₁ i hi
    rw [show i + (j + P) = (i + j) + P by omega, hper _ (by omega)]
  have hpQ : ∀ (r : Int) (q : Nat), 0 ≤ r → hp ((K : Int) + 1 + r + ((q * P : Nat) : Int)) = hp ((K : Int) + 1 + r) := by
    intro r q hr
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show ((((q + 1) * P : Nat)) : Int) = ((q * P : Nat) : Int) + P by rw [Nat.succ_mul]; omega,
        show (K : Int) + 1 + r + (((q * P : Nat) : Int) + P) = ((K : Int) + 1 + r + ((q * P : Nat) : Int)) + P by omega,
        hpP _ (by omega), ih]
  -- step 2: split each term
  have s2 : ∀ j ∈ B₂, (if 1 ≤ j then hp j else false) =
      xor (bfold (fun m => decide (j = (m : Int) + 1) && hp ((m : Int) + 1)) K)
        (bfold (fun r => decide ((K : Int) < j ∧ (j - K - 1) % (P : Int) = (r : Int)) && hp ((K : Int) + 1 + r)) P) := by
    intro j hj
    have hj0 := h₂ j hj
    by_cases hjK : (K : Int) < j
    · -- the residue part
      have hA : bfold (fun m => decide (j = (m : Int) + 1) && hp ((m : Int) + 1)) K = false := by
        rw [bfold_congr (h := fun _ => false) (fun m hm => by
          rw [decide_eq_false (show ¬ j = (m : Int) + 1 by omega)]; rfl), bfold_false]
      rw [hA, Bool.false_xor, if_pos (by omega)]
      have hb := emod_bounds (j - K - 1) P hP
      obtain ⟨r0, hr0⟩ := Int.eq_ofNat_of_zero_le hb.1
      have hdiv := Int.emod_add_ediv (j - K - 1) P
      obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le (Int.ediv_nonneg (show 0 ≤ j - K - 1 by omega) (show (0 : Int) ≤ P by omega))
      have hjeq : j = (K : Int) + 1 + (r0 : Int) + ((q * P : Nat) : Int) := by
        rw [hr0, hq] at hdiv
        have : ((q * P : Nat) : Int) = (P : Int) * (q : Int) := by rw [Int.mul_comm]; rfl
        omega
      rw [bfold_congr (h := fun r => decide (r = r0) && hp ((K : Int) + 1 + r)) (fun r hr => by
        show _ = (decide (r = r0) && hp ((K : Int) + 1 + r))
        by_cases e : r = r0
        · subst e; rw [decide_eq_true ⟨hjK, hr0⟩, decide_eq_true rfl]
        · rw [decide_eq_false (fun h => e (by have := h.2; rw [hr0] at this; omega)), decide_eq_false e])]
      rw [bfold_congr (h := fun r => decide (r = r0) && hp ((K : Int) + 1 + (r0 : Int))) (fun r hr => by
        show _ = (decide (r = r0) && hp ((K : Int) + 1 + r0))
        by_cases e : r = r0
        · subst e; rfl
        · rw [decide_eq_false e]; rfl)]
      rw [bfold_single, decide_eq_true (show r0 < P by omega), Bool.true_and, hjeq, hpQ _ _ (by omega)]
    · have hB : bfold (fun r => decide ((K : Int) < j ∧ (j - K - 1) % (P : Int) = (r : Int)) && hp ((K : Int) + 1 + r)) P = false := by
        rw [bfold_congr (h := fun _ => false) (fun m hm => by
          rw [decide_eq_false (fun h => hjK h.1)]; rfl), bfold_false]
      rw [hB, Bool.xor_false]
      by_cases h1 : 1 ≤ j
      · rw [if_pos h1]
        obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j - 1 by omega)
        rw [bfold_congr (h := fun m => decide (m = a) && hp j) (fun m hm => by
          show _ = (decide (m = a) && hp j)
          by_cases e : m = a
          · subst e; rw [decide_eq_true (by omega), decide_eq_true rfl,
              show (m : Int) + 1 = j by omega]
          · rw [decide_eq_false (show ¬ j = (m : Int) + 1 by omega), decide_eq_false e]; rfl)]
        rw [bfold_single, decide_eq_true (show a < K by omega), Bool.true_and]
      · rw [if_neg h1, bfold_congr (h := fun _ => false) (fun m hm => by
          rw [decide_eq_false (show ¬ j = (m : Int) + 1 by omega)]; rfl), bfold_false]
  rw [s1, xs_congr s2, xs_xor, xs_bfold, xs_bfold]
  unfold Kap
  congr 1
  · apply bfold_congr
    intro m hm
    rw [dif_pos hm, xs_single _ _ B₂ hs₂]
    show _ = (decide ((((m + 1 : Nat)) : Int) ∈ B₂) && Sv I B₁ m)
    have e1 : hp ((m : Int) + 1) = Sv I B₁ m := by
      show par _ = par _
      congr 1; apply ssum_congr; intro i _
      rw [show i + ((m : Int) + 1) = i + 1 + (m : Int) by omega]
    have e2 : ((m : Int) + 1 ∈ B₂) ↔ ((((m + 1 : Nat)) : Int) ∈ B₂) := by
      rw [show (((m + 1 : Nat)) : Int) = (m : Int) + 1 by omega]
    rw [e1, decide_eq_decide.2 e2]
  · apply bfold_congr
    intro r hr
    rw [dif_pos hr, xs_and]
    show _ = (Np K P B₂ r && Sv I B₁ (K + r))
    congr 1
    · unfold Np
      rw [par_ssum]
      apply xs_congr
      intro c _
      rw [par_ind]
    · show par _ = par _
      congr 1
      apply ssum_congr
      intro i _
      rw [show i + ((K : Int) + 1 + (r : Int)) = i + 1 + ((K + r : Nat) : Int) by omega]

end BodartKappa
