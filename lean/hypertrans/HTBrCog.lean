import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# HTBrCog: cogrowth of a finite family, and adding copies of new letters

`cogF s n` is the number of words of length `n` in the family `s` (repetitions allowed: a generating multiset) with product 1.
Adding `N` copies of further elements does not change it modulo `N`.
-/

namespace HK

open Finset

variable {Γ : Type*} [Group Γ] {ι κ : Type*}

/-- The number of words of length `n` with product `g`. -/
noncomputable def cntW (s : ι → Γ) (n : ℕ) (g : Γ) : ℕ :=
  Nat.card {w : Fin n → ι // (List.ofFn fun i => s (w i)).prod = g}

/-- The number of words of length `n` with product 1. -/
noncomputable def cogF (s : ι → Γ) (n : ℕ) : ℕ :=
  Nat.card {w : Fin n → ι // (List.ofFn fun i => s (w i)).prod = 1}

open Classical in
theorem cntW_zero (s : ι → Γ) (g : Γ) : cntW s 0 g = if 1 = g then 1 else 0 := by
  unfold cntW
  simp only [List.ofFn_zero, List.prod_nil]
  split_ifs with h
  · rw [Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩, ⟨⟨Fin.elim0, h⟩⟩⟩
  · have : IsEmpty {w : Fin 0 → ι // 1 = g} := ⟨fun w => h w.2⟩
    exact Nat.card_of_isEmpty

theorem cntW_succ [Fintype ι] (s : ι → Γ) (n : ℕ) (g : Γ) :
    cntW s (n + 1) g = ∑ i, cntW s n ((s i)⁻¹ * g) := by
  unfold cntW
  rw [← Nat.card_sigma]
  refine Nat.card_congr (Equiv.trans ?_ (Equiv.subtypeProdEquivSigmaSubtype
    fun (i : ι) (w : Fin n → ι) => (List.ofFn fun j => s (w j)).prod = (s i)⁻¹ * g))
  refine ((Fin.consEquiv fun _ => ι).symm).subtypeEquiv fun w => ?_
  rw [List.ofFn_succ, List.prod_cons, eq_inv_mul_iff_mul_eq]
  rfl

/-- `N` copies of new letters do not matter modulo `N`. -/
theorem cntW_copies [Fintype ι] [Fintype κ] (s : ι → Γ) (u : κ → Γ) (N n : ℕ) : ∀ g : Γ,
    cntW (Sum.elim s fun p : Fin N × κ => u p.2) n g ≡ cntW s n g [MOD N] := by
  induction n with
  | zero => intro g; rw [cntW_zero, cntW_zero]
  | succ n ih =>
    intro g
    rw [cntW_succ, cntW_succ, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [Sum.elim_inl, Sum.elim_inr, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    have h1 : ∀ t : Finset ι, ∑ i ∈ t, cntW (Sum.elim s fun p : Fin N × κ => u p.2) n ((s i)⁻¹ * g) ≡
        ∑ i ∈ t, cntW s n ((s i)⁻¹ * g) [MOD N] := by
      classical
      intro t
      induction t using Finset.induction_on with
      | empty => rfl
      | insert a t ha iht => rw [sum_insert ha, sum_insert ha]; exact (ih _).add iht
    have h2 : N * ∑ k, cntW (Sum.elim s fun p : Fin N × κ => u p.2) n ((u k)⁻¹ * g) ≡ 0 [MOD N] :=
      Nat.modEq_zero_iff_dvd.2 (Dvd.intro _ rfl)
    exact (h1 univ).add h2

theorem cogF_copies [Fintype ι] [Fintype κ] (s : ι → Γ) (u : κ → Γ) (N n : ℕ) :
    cogF (Sum.elim s fun p : Fin N × κ => u p.2) n ≡ cogF s n [MOD N] := cntW_copies s u N n 1

/-- An injective homomorphism does not change the cogrowth. -/
theorem cogF_map {Δ : Type*} [Group Δ] (φ : Γ →* Δ) (hφ : Function.Injective φ) (s : ι → Γ) (n : ℕ) :
    cogF (fun i => φ (s i)) n = cogF s n := by
  unfold cogF
  refine Nat.card_congr (Equiv.subtypeEquivRight fun w => ?_)
  have : (List.ofFn fun i => φ (s (w i))).prod = φ (List.ofFn fun i => s (w i)).prod := by
    rw [map_list_prod, List.map_ofFn]; rfl
  rw [this, map_eq_one_iff φ hφ]

end HK
#print axioms HK.cogF_copies
#print axioms HK.cogF_map
