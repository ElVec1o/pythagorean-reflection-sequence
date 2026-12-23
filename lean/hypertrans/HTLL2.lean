import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# HTLL2: ±1 paths, their endpoints and edge sets, and the append recursion of path sums

A path of length `n` is `γ : Fin n → Bool` (`true` = step `+1`).  The step from `P` up crosses the edge `P`, the step from
`P` down crosses the edge `P - 1`.  `edgs n γ` is the set of edges crossed.  `PS n K Φ = ∑_{γ : 0 → K} Φ(E(γ))`.
-/

namespace LL

noncomputable section

def step (b : Bool) : ℤ := if b then 1 else -1

def edgOf (P : ℤ) (b : Bool) : ℤ := if b then P else P - 1

def endp : (n : ℕ) → (Fin n → Bool) → ℤ
  | 0, _ => 0
  | n + 1, γ => endp n (Fin.init γ) + step (γ (Fin.last n))

def edgs : (n : ℕ) → (Fin n → Bool) → Finset ℤ
  | 0, _ => ∅
  | n + 1, γ => insert (edgOf (endp n (Fin.init γ)) (γ (Fin.last n))) (edgs n (Fin.init γ))

@[simp] lemma endp_snoc (n : ℕ) (γ : Fin n → Bool) (b : Bool) :
    endp (n + 1) (Fin.snoc γ b : Fin (n + 1) → Bool) = endp n γ + step b := by
  simp [endp]

@[simp] lemma edgs_snoc (n : ℕ) (γ : Fin n → Bool) (b : Bool) :
    edgs (n + 1) (Fin.snoc γ b : Fin (n + 1) → Bool) = insert (edgOf (endp n γ) b) (edgs n γ) := by
  simp [edgs]

/-- sum over words of length `n+1` as a sum over the last letter and the first `n` letters. -/
lemma sum_snoc {X M : Type*} [Fintype X] [AddCommMonoid M] (n : ℕ) (g : (Fin (n + 1) → X) → M) :
    ∑ w : Fin (n + 1) → X, g w = ∑ x : X, ∑ w : Fin n → X, g (Fin.snoc w x) := by
  rw [← Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (n + 1) => X)) (fun p => g (Fin.snocEquiv _ p)) g
    (fun p => rfl)]
  rw [Fintype.sum_prod_type]
  rfl

/-- `∑ over paths from 0 to K of Φ (edge set)`. -/
def PS (n : ℕ) (K : ℤ) (Φ : Finset ℤ → ℚ) : ℚ :=
  ∑ γ : Fin n → Bool, if endp n γ = K then Φ (edgs n γ) else 0

lemma PS_zero (K : ℤ) (Φ : Finset ℤ → ℚ) : PS 0 K Φ = if K = 0 then Φ ∅ else 0 := by
  simp [PS, endp, edgs, eq_comm]

/-- Append recursion. -/
theorem PS_succ (n : ℕ) (K : ℤ) (Φ : Finset ℤ → ℚ) :
    PS (n + 1) K Φ = ∑ b : Bool, PS n (K - step b) (fun E => Φ (insert (edgOf (K - step b) b) E)) := by
  unfold PS
  rw [sum_snoc]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun γ _ => ?_
  rw [endp_snoc, edgs_snoc]
  by_cases h : endp n γ = K - step b
  · have : endp n γ + step b = K := by omega
    simp [h, this]
  · have : ¬ endp n γ + step b = K := by omega
    simp [h, this]

/-! ### edge sets are intervals -/

lemma insert_up (lo hi P : ℤ) (h1 : lo ≤ P) (h2 : P ≤ hi) :
    insert P (Finset.Ico lo hi) = Finset.Ico lo (max hi (P + 1)) := by
  ext i; simp only [Finset.mem_insert, Finset.mem_Ico]; omega

lemma insert_down (lo hi P : ℤ) (h1 : lo ≤ P) (h2 : P ≤ hi) :
    insert (P - 1) (Finset.Ico lo hi) = Finset.Ico (min lo (P - 1)) hi := by
  ext i; simp only [Finset.mem_insert, Finset.mem_Ico]; omega

theorem edgs_interval (n : ℕ) (γ : Fin n → Bool) :
    ∃ lo hi : ℤ, edgs n γ = Finset.Ico lo hi ∧ lo ≤ min 0 (endp n γ) ∧ max 0 (endp n γ) ≤ hi := by
  induction n with
  | zero => exact ⟨0, 0, by simp [edgs], by simp [endp], by simp [endp]⟩
  | succ n ih =>
    have hγ : γ = Fin.snoc (Fin.init γ) (γ (Fin.last n)) := (Fin.snoc_init_self γ).symm
    obtain ⟨lo, hi, hE, hl, hh⟩ := ih (Fin.init γ)
    rw [hγ, edgs_snoc, endp_snoc, hE]
    generalize γ (Fin.last n) = b
    generalize endp n (Fin.init γ) = P at *
    cases b
    · simp only [edgOf, step, Bool.false_eq_true, if_false]
      refine ⟨min lo (P - 1), hi, insert_down lo hi P (by omega) (by omega), by omega, by omega⟩
    · simp only [edgOf, step, if_true]
      refine ⟨lo, max hi (P + 1), insert_up lo hi P (by omega) (by omega), by omega, by omega⟩

theorem card_edgs_le (n : ℕ) (γ : Fin n → Bool) : (edgs n γ).card ≤ n := by
  induction n with
  | zero => simp [edgs]
  | succ n ih =>
    have := ih (Fin.init γ)
    simp only [edgs]
    exact (Finset.card_insert_le _ _).trans (by omega)

end

end LL

#print axioms LL.PS_succ
#print axioms LL.edgs_interval
#print axioms LL.card_edgs_le
