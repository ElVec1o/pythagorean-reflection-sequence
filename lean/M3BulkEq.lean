/-
M3BulkEq.lean  --  Mathlib-free (Lean core v4.13.0).  Imports M3PS.

paper2b app:M3prime, eq:app-bulk and Lemma M3:lem:conv(b) (uniqueness part):

    P_b = 2 q^b ( q^b + Σ_{a ≥ 1} K_g(a,b) P_a ),   K_g(a,b) = q^{max(a,b)} + q^{a+b} g,
    g = Σ_{L ≥ 1} q^L y^{L-1},   q = x^2,   b ≥ 1.

`Psi P b` is the right-hand side, expanded by distributivity (q^i q^j = q^{i+j}):

    2 x^{4b}  +  Σ_{a≥1} 2 x^{2b + 2max(a,b)} P_a  +  Σ_{a≥1} Σ_{L≥1} 2 x^{4b + 2a + 2L} y^{L-1} P_a .

Every product here is by a monomial (`mulMono`, equal to the Cauchy product with a monomial,
`M3PS.mul_mono`), and every infinite sum is a summable family (`psi_summable`), so `tsum` is its
x-adic sum (`M3PS.tsum_eq`).

Proved: `bulk_unique`: two families satisfying eq:app-bulk for all b ≥ 1 agree for all b ≥ 1.
(Existence, ord P_b ≥ 4b and 2 | P_b are proved in M3BulkCount, where the solution is
constructed as the chain count of lem:bulk.)
-/
import M3PS

namespace M3

def zeroPS : PS := fun _ _ => 0

/-- Σ_{a≥1} 2 q^{b+max(a,b)} P_a -/
def bulkT2 (P : Nat → PS) (b : Nat) : PS :=
  tsum (fun a => if a = 0 then zeroPS else mulMono (2 * b + 2 * max a b) 0 2 (P a))

/-- Σ_{L≥1} 2 q^{a+2b} q^L y^{L-1} P_a -/
def bulkT3a (P : Nat → PS) (b a : Nat) : PS :=
  tsum (fun L => if L = 0 then zeroPS else mulMono (4 * b + 2 * a + 2 * L) (L - 1) 2 (P a))

/-- Σ_{a≥1} 2 q^b q^{a+b} g P_a -/
def bulkT3 (P : Nat → PS) (b : Nat) : PS :=
  tsum (fun a => if a = 0 then zeroPS else bulkT3a P b a)

/-- the right side of eq:app-bulk -/
def Psi (P : Nat → PS) (b : Nat) : PS :=
  add (mono (4 * b) 0 2) (add (bulkT2 P b) (bulkT3 P b))

/-- P solves eq:app-bulk -/
def IsBulkSol (P : Nat → PS) : Prop := ∀ b, 1 ≤ b → P b = Psi P b

theorem ordGe_zero (f : PS) : OrdGe f 0 := fun _ _ h => absurd h (by omega)

/-- the three families in `Psi` are summable, so each `tsum` is a genuine x-adic sum -/
theorem psi_summable (P : Nat → PS) (b : Nat) :
    Summable (fun a => if a = 0 then zeroPS else mulMono (2 * b + 2 * max a b) 0 2 (P a)) ∧
    (∀ a, Summable (fun L => if L = 0 then zeroPS else
        mulMono (4 * b + 2 * a + 2 * L) (L - 1) 2 (P a))) ∧
    Summable (fun a => if a = 0 then zeroPS else bulkT3a P b a) := by
  refine ⟨fun a => ?_, fun a L => ?_, fun a => ?_⟩
  · by_cases h : a = 0
    · simp [h, OrdGe, zeroPS]
    · simp only [h, if_false]
      intro n m hn
      exact mulMono_ord _ _ _ _ 0 (ordGe_zero _) n m (by omega)
  · by_cases h : L = 0
    · simp [h, OrdGe, zeroPS]
    · simp only [h, if_false]
      intro n m hn
      exact mulMono_ord _ _ _ _ 0 (ordGe_zero _) n m (by omega)
  · by_cases h : a = 0
    · simp [h, OrdGe, zeroPS]
    · simp only [h, if_false]
      apply tsum_ord
      intro L n m hn
      by_cases hL : L = 0
      · simp [hL, zeroPS]
      · simp only [hL, if_false]
        exact mulMono_ord _ _ _ _ 0 (ordGe_zero _) n m (by omega)

/-- `Psi P b` at x^n only sees the coefficients of P below x^n -/
theorem psi_local (P P' : Nat → PS) (b n m : Nat)
    (h : ∀ a, 1 ≤ a → ∀ n', n' < n → ∀ m', P a n' m' = P' a n' m') :
    Psi P b n m = Psi P' b n m := by
  have hmm : ∀ (s c : Nat) (a : Nat), 1 ≤ a → 1 ≤ s →
      mulMono s c 2 (P a) n m = mulMono s c 2 (P' a) n m := by
    intro s c a ha hs
    simp only [mulMono]
    split
    · rw [h a ha (n - s) (by omega)]
    · rfl
  simp only [Psi, add, bulkT2, bulkT3, bulkT3a, tsum]
  congr 1; congr 1
  · apply fsum_congr; intro a _
    by_cases ha : a = 0
    · simp [ha]
    · simp only [ha, if_false]; exact hmm _ _ a (by omega) (by omega)
  · apply fsum_congr; intro a _
    by_cases ha : a = 0
    · simp [ha]
    · simp only [ha, if_false]
      apply fsum_congr; intro L _
      by_cases hL : L = 0
      · simp [hL]
      · simp only [hL, if_false]; exact hmm _ _ a (by omega) (by omega)

/-- **lem:conv(b), uniqueness.** -/
theorem bulk_unique (P P' : Nat → PS) (hP : IsBulkSol P) (hP' : IsBulkSol P') :
    ∀ b, 1 ≤ b → P b = P' b := by
  have key : ∀ n, ∀ b, 1 ≤ b → ∀ n', n' < n → ∀ m, P b n' m = P' b n' m := by
    intro n
    induction n with
    | zero => intro b _ n' hn'; omega
    | succ n ih =>
      intro b hb n' hn' m
      by_cases hlt : n' < n
      · exact ih b hb n' hlt m
      · have e : n' = n := by omega
        subst e
        rw [hP b hb, hP' b hb]
        exact psi_local P P' b n' m (fun a ha k hk m' => ih a ha k hk m')
  intro b hb
  funext n m
  exact key (n + 1) b hb n (by omega) m

end M3
