/-
BodartConvSum.lean  --  Mathlib-free (Lean core v4.13.0).  Imports BodartRatAlg, BodartListUtil.

Counting pairs by total weight is a Cauchy product: if c_i(a) = #{x ∈ L_i : P_i x, w_i x = a}
then #{(x,y) ∈ L₁ × L₂ : P₁ x, P₂ y, w₁ x + w₂ y = m} = (c₁ * c₂)(m)   (`conv2`).
-/
import BodartRatAlg
import BodartListUtil

namespace BodartConvSum
open BodartRational BodartRatAlg BodartListUtil

/-- c(a) = #{x ∈ L : P x, w x = a} -/
def cntL {α : Type} (L : List α) (P : α → Bool) (w : α → Nat) (a : Nat) : Int :=
  lsum (fun x => if P x = true ∧ w x = a then 1 else 0) L

theorem fiber {α : Type} (L : List α) (P : α → Bool) (w : α → Nat) (g : Nat → Int) (N : Nat)
    (hg : ∀ a, N ≤ a → g a = 0) :
    lsum (fun x => if P x = true then g (w x) else 0) L = fsum (fun a => g a * cntL L P w a) N := by
  induction L with
  | nil => unfold cntL; simp only [lsum]; exact (fsum_zero _ N (fun _ _ => by simp)).symm
  | cons x l ih =>
    unfold cntL at ih ⊢
    simp only [lsum]
    rw [ih]
    have e : ∀ a, g a * ((if P x = true ∧ w x = a then (1 : Int) else 0) +
        lsum (fun x => if P x = true ∧ w x = a then 1 else 0) l) =
        (if a = w x then (if P x = true then g (w x) else 0) else 0) +
        g a * lsum (fun x => if P x = true ∧ w x = a then 1 else 0) l := by
      intro a
      rw [Int.mul_add]
      congr 1
      by_cases ha : a = w x
      · subst ha
        by_cases hp : P x = true
        · simp [hp]
        · simp [hp]
      · rw [if_neg (fun h => ha h.2.symm), if_neg ha, Int.mul_zero]
    rw [fsum_congr (fun a _ => e a), fsum_add, fsum_single]
    congr 1
    by_cases hN : w x < N
    · rw [if_pos hN]
    · rw [if_neg hN]
      by_cases hp : P x = true
      · rw [if_pos hp, hg _ (by omega)]
      · rw [if_neg hp]

theorem conv2 {α β : Type} (L₁ : List α) (L₂ : List β) (P₁ : α → Bool) (P₂ : β → Bool)
    (w₁ : α → Nat) (w₂ : β → Nat) (m : Nat) :
    lsum (fun x => lsum (fun y => if (P₁ x && P₂ y) = true ∧ w₁ x + w₂ y = m then 1 else 0) L₂) L₁ =
      conv (cntL L₁ P₁ w₁) (cntL L₂ P₂ w₂) m := by
  have inner : ∀ x, lsum (fun y => if (P₁ x && P₂ y) = true ∧ w₁ x + w₂ y = m then (1 : Int) else 0) L₂ =
      if P₁ x = true then (if w₁ x ≤ m then cntL L₂ P₂ w₂ (m - w₁ x) else 0) else 0 := by
    intro x
    by_cases hp : P₁ x = true
    · rw [if_pos hp]
      by_cases hw : w₁ x ≤ m
      · rw [if_pos hw]
        unfold cntL
        apply lsum_congr
        intro y _
        rw [hp, Bool.true_and]
        by_cases h : P₂ y = true ∧ w₂ y = m - w₁ x
        · rw [if_pos ⟨h.1, by omega⟩, if_pos h]
        · rw [if_neg (fun hh => h ⟨hh.1, by omega⟩), if_neg h]
      · rw [if_neg hw]
        exact (lsum_congr (fun y _ => by rw [if_neg (fun hh => hw (by omega))])).trans (lsum_zero L₂)
    · rw [if_neg hp]
      have : P₁ x = false := by cases h : P₁ x <;> simp_all
      exact (lsum_congr (fun y _ => by rw [this, Bool.false_and, if_neg (fun hh => absurd hh.1 (by decide))])).trans
        (lsum_zero L₂)
  rw [lsum_congr (fun x _ => inner x)]
  rw [fiber L₁ P₁ w₁ (fun a => if a ≤ m then cntL L₂ P₂ w₂ (m - a) else 0) (m + 1)
    (fun a ha => if_neg (show ¬ a ≤ m by omega))]
  unfold conv
  apply fsum_congr
  intro a ha
  rw [if_pos (by omega), Int.mul_comm]

/-- conv only reads coefficients up to n -/
theorem conv_congr_le (f f' g g' : Nat → Int) (n : Nat) (hf : ∀ i, i ≤ n → f i = f' i)
    (hg : ∀ i, i ≤ n → g i = g' i) : conv f g n = conv f' g' n := by
  unfold conv
  apply fsum_congr
  intro i hi
  rw [hf i (by omega), hg (n - i) (by omega)]

end BodartConvSum
