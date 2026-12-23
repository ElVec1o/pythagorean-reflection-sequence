import HTAL1
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# HTAL2: `∏ (1 - a q^n)` for `a` a `2^k`-th root of a rational `b ∉ {0, 1, -1}`

Hypothesis: `minpoly ℚ a = X^(2^k) - C b` (that is, `X^(2^k) - b` is irreducible over `ℚ` and `a` is a root).
Examples: `√2`, `2^(1/4)`, `√(1/3)`.  Proof: descent `a^(2^k) = b, a^(2^(k-1)), ..., a` by `prodS_ht_of_sq`; the
conjugation `a^(2^j) -> -a^(2^j)` comes from a Galois element of `AlgebraicClosure ℚ` sending `a` to `ω a`, `ω`
a primitive `2^(j+1)`-th root of unity.  No valuations, no places.
-/

namespace HT.UN

open Polynomial

noncomputable section

abbrev QB := AlgebraicClosure ℚ

theorem prodS_ht_pow2_QB (k : ℕ) (c : QB) (b : ℚ) (hb0 : b ≠ 0) (hb1 : b ≠ 1) (hb2 : b ≠ -1)
    (hmin : minpoly ℚ c = X ^ (2 ^ k) - C b) : HT.Hypertranscendental (HT.prodS c) := by
  have hc : c ^ (2 ^ k) = (b : QB) := by
    have h := minpoly.aeval ℚ c
    rw [hmin] at h
    simpa [sub_eq_zero] using h
  haveI : Algebra.IsAlgebraic ℚ QB := by convert AlgebraicClosure.isAlgebraic ℚ
  haveI : IsAlgClosure ℚ QB := ⟨inferInstance, inferInstance⟩
  haveI : Normal ℚ QB := IsAlgClosure.normal ℚ QB
  have hint : IsAlgebraic ℚ c := Algebra.IsAlgebraic.isAlgebraic c
  -- descending claim
  have key : ∀ i : ℕ, i ≤ k → HT.Hypertranscendental (HT.prodS (c ^ (2 ^ (k - i)))) := by
    intro i
    induction i with
    | zero =>
      intro _
      simp only [Nat.sub_zero, hc]
      exact prodS_ht' (L := QB) _ (Or.inl ⟨b, rfl, hb0, hb1, hb2⟩)
    | succ i ih =>
      intro hi
      have ih' := ih (by omega)
      set j := k - (i + 1) with hj
      have hjk : k - i = j + 1 := by omega
      rw [hjk, pow_succ, pow_mul] at ih'
      -- conjugation c^(2^j) -> -c^(2^j)
      haveI : NeZero ((2 ^ (j + 1) : ℕ) : QB) := ⟨Nat.cast_ne_zero.2 (by positivity)⟩
      obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot QB (2 ^ (j + 1))
      have hωk : ω ^ (2 ^ k) = 1 := by
        obtain ⟨m, hm⟩ : 2 ^ (j + 1) ∣ 2 ^ k := pow_dvd_pow 2 (by omega)
        rw [hm, pow_mul, hω.pow_eq_one, one_pow]
      have hroot : (aeval (ω * c)) (minpoly ℚ c) = 0 := by
        rw [hmin]
        simp [mul_pow, hωk, hc]
      obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' hint hroot
      have hneg : ω ^ (2 ^ j) = -1 := by
        have h1 : (ω ^ (2 ^ j)) ^ 2 = 1 := by rw [← pow_mul, ← pow_succ, hω.pow_eq_one]
        have h2 : ω ^ (2 ^ j) ≠ 1 := hω.pow_ne_one_of_pos_of_lt (by positivity)
          (Nat.pow_lt_pow_right (by norm_num) (by omega))
        rcases (mul_self_eq_one_iff (a := ω ^ (2 ^ j))).1 (by rwa [← sq]) with h | h
        · exact absurd h h2
        · exact h
      refine prodS_ht_of_sq (σ : QB →+* QB) (c ^ (2 ^ j)) ?_ ih'
      change σ (c ^ (2 ^ j)) = _
      rw [map_pow, hσ, mul_pow, hneg]; ring
  have := key k le_rfl
  simpa using this

/-- **Theorem.**  Let `K` be a field of characteristic zero, `a ∈ K`, `b` rational and different from `0, 1, -1`,
`minpoly ℚ a = X^(2^k) - C b`.  Then `∏ (1 - a q^n)` satisfies no algebraic differential equation over `K(q)`
(in the encoding of `Hypertranscendental`: no nonzero polynomial with coefficients in `K[q]`). -/
theorem prodS_ht_pow2 {K : Type} [Field K] [CharZero K] (k : ℕ) (a : K) (b : ℚ) (hb0 : b ≠ 0)
    (hb1 : b ≠ 1) (hb2 : b ≠ -1) (hmin : minpoly ℚ a = X ^ (2 ^ k) - C b) :
    HT.Hypertranscendental (HT.prodS a) := by
  have hint : IsAlgebraic ℚ a := by
    refine ⟨X ^ (2 ^ k) - C b, ?_, ?_⟩
    · exact X_pow_sub_C_ne_zero (by positivity) b
    · have h := minpoly.aeval ℚ a
      rwa [hmin] at h
  let F := IntermediateField.adjoin ℚ ({a} : Set K)
  haveI : Algebra.IsAlgebraic ℚ F := IntermediateField.isAlgebraic_adjoin (by simpa using hint.isIntegral)
  let τ : F →ₐ[ℚ] QB := IsAlgClosed.lift
  let g : F := ⟨a, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton a)⟩
  have hg : (algebraMap F K) g = a := rfl
  have hmin' : minpoly ℚ (τ g) = X ^ (2 ^ k) - C b := by
    rw [minpoly.algHom_eq τ τ.toRingHom.injective, ← hmin]
    exact (minpoly.algebraMap_eq (algebraMap F K).injective g).symm
  have h1 := prodS_ht_pow2_QB k (τ g) b hb0 hb1 hb2 hmin'
  have h2 : HT.Hypertranscendental (HT.prodS g) := by
    refine HT.Hypertranscendental.of_map (i := (τ : F →+* QB)) τ.toRingHom.injective ?_
    rw [map_prodS]
    exact h1
  have h3 := h2.extend (L := K)
  rwa [map_prodS, hg] at h3

end

end HT.UN

#print axioms HT.UN.prodS_ht_pow2
