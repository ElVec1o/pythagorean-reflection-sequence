import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# HTW18: Kronecker's theorem, in the form used (Lemma 8.1 of the hand write-up, weaker hypothesis)

`exists_embedding_norm_lt_one`: if `a ≠ 0` is not a root of unity and `a⁻¹` is integral over `ℤ`, then some
embedding `φ : ℚ(a) → ℂ` has `0 < ‖φ a‖ < 1`.  That `a` itself is integral is not needed.  Input: Kronecker's
theorem, Mathlib's `NumberField.Embeddings.pow_eq_one_of_norm_le_one`, applied to `a⁻¹`.

Only Mathlib is imported.
-/

namespace HT.W

open scoped IntermediateField

noncomputable section

/-- **Kronecker consequence.**  `a ≠ 0`, not a root of unity, `a⁻¹` an algebraic integer: some conjugate of `a`
lies in the punctured open unit disc. -/
theorem exists_embedding_norm_lt_one {K : Type} [Field K] [CharZero K] (a : K) (h0 : a ≠ 0)
    (ha' : IsIntegral ℤ a⁻¹) (hru : ∀ n : ℕ, 0 < n → a ^ n ≠ 1) :
    ∃ φ : ℚ⟮a⟯ →+* ℂ, φ (IntermediateField.AdjoinSimple.gen ℚ a) ≠ 0 ∧
      ‖φ (IntermediateField.AdjoinSimple.gen ℚ a)‖ < 1 := by
  have hb : IsAlgebraic ℚ a⁻¹ := (ha'.tower_top (A := ℚ)).isAlgebraic
  have halg : IsAlgebraic ℚ a := by simpa using hb.inv
  haveI : FiniteDimensional ℚ ℚ⟮a⟯ := IntermediateField.adjoin.finiteDimensional halg.isIntegral
  haveI : NumberField ℚ⟮a⟯ := ⟨⟩
  set g : ℚ⟮a⟯ := IntermediateField.AdjoinSimple.gen ℚ a with hg
  have hga : algebraMap ℚ⟮a⟯ K g = a := IntermediateField.AdjoinSimple.algebraMap_gen ℚ a
  have hg0 : g ≠ 0 := by
    intro h
    rw [h, map_zero] at hga
    exact h0 hga.symm
  have hgi : IsIntegral ℤ g⁻¹ := by
    rw [← isIntegral_algebraMap_iff (algebraMap ℚ⟮a⟯ K).injective, map_inv₀, hga]
    exact ha'
  by_contra hcon
  push Not at hcon
  have hall : ∀ φ : ℚ⟮a⟯ →+* ℂ, ‖φ g⁻¹‖ ≤ 1 := by
    intro φ
    have h1 := hcon φ ((map_ne_zero φ).2 hg0)
    rw [map_inv₀, norm_inv]
    exact inv_le_one_of_one_le₀ h1
  obtain ⟨n, hn, h⟩ :=
    NumberField.Embeddings.pow_eq_one_of_norm_le_one ℚ⟮a⟯ ℂ (inv_ne_zero hg0) hgi hall
  apply hru n hn
  have h2 : g ^ n = 1 := by
    rw [inv_pow, inv_eq_one] at h
    exact h
  rw [← hga, ← map_pow, h2, map_one]

end

end HT.W

#print axioms HT.W.exists_embedding_norm_lt_one
