import HTAL3

/-!
# HTAL4: Lambert series at `2^k`-th roots of rationals

Same descent and transfer as `HTAL2.prodS_ht_pow2`, with `HT.lambert` and `lambert_ht_of_sq`.
-/

namespace HT.UN

open Polynomial

noncomputable section

theorem lambert_ht_pow2_QB (k : ℕ) (c : QB) (b : ℚ) (hb0 : b ≠ 0) (hb1 : b ≠ 1) (hb2 : b ≠ -1)
    (hmin : minpoly ℚ c = X ^ (2 ^ k) - C b) : HT.Hypertranscendental (HT.lambert c) := by
  have hc : c ^ (2 ^ k) = (b : QB) := by
    have h := minpoly.aeval ℚ c
    rw [hmin] at h
    simpa [sub_eq_zero] using h
  haveI : Algebra.IsAlgebraic ℚ QB := by convert AlgebraicClosure.isAlgebraic ℚ
  haveI : IsAlgClosure ℚ QB := ⟨inferInstance, inferInstance⟩
  haveI : Normal ℚ QB := IsAlgClosure.normal ℚ QB
  have hint : IsAlgebraic ℚ c := Algebra.IsAlgebraic.isAlgebraic c
  have key : ∀ i : ℕ, i ≤ k → HT.Hypertranscendental (HT.lambert (c ^ (2 ^ (k - i)))) := by
    intro i
    induction i with
    | zero =>
      intro _
      simp only [Nat.sub_zero, hc]
      exact lambert_ht' (L := QB) _ (Or.inl ⟨b, rfl, hb0, hb1, hb2⟩)
    | succ i ih =>
      intro hi
      have ih' := ih (by omega)
      set j := k - (i + 1) with hj
      have hjk : k - i = j + 1 := by omega
      rw [hjk, pow_succ, pow_mul] at ih'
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
      refine lambert_ht_of_sq (σ : QB →+* QB) (c ^ (2 ^ j)) ?_ ih'
      change σ (c ^ (2 ^ j)) = _
      rw [map_pow, hσ, mul_pow, hneg]; ring
  have := key k le_rfl
  simpa using this

/-- **Theorem (Lambert series, radical parameters).**  `K` of characteristic zero, `a ∈ K` with
`minpoly ℚ a = X^(2^k) - C b`, `b` rational, `b ∉ {0, 1, -1}`: `∑_{k≥1} a^k q^k/(1-q^k)` satisfies no algebraic
differential equation over `K(q)` (polynomial coefficients in `K[q]`). -/
theorem lambert_ht_pow2 {K : Type} [Field K] [CharZero K] (k : ℕ) (a : K) (b : ℚ) (hb0 : b ≠ 0)
    (hb1 : b ≠ 1) (hb2 : b ≠ -1) (hmin : minpoly ℚ a = X ^ (2 ^ k) - C b) :
    HT.Hypertranscendental (HT.lambert a) := by
  have hint : IsAlgebraic ℚ a := by
    refine ⟨X ^ (2 ^ k) - C b, X_pow_sub_C_ne_zero (by positivity) b, ?_⟩
    have h := minpoly.aeval ℚ a
    rwa [hmin] at h
  let F := IntermediateField.adjoin ℚ ({a} : Set K)
  haveI : Algebra.IsAlgebraic ℚ F :=
    IntermediateField.isAlgebraic_adjoin (by simpa using hint.isIntegral)
  let τ : F →ₐ[ℚ] QB := IsAlgClosed.lift
  let g : F := ⟨a, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton a)⟩
  have hg : (algebraMap F K) g = a := rfl
  have hmin' : minpoly ℚ (τ g) = X ^ (2 ^ k) - C b := by
    rw [minpoly.algHom_eq τ τ.toRingHom.injective, ← hmin]
    exact (minpoly.algebraMap_eq (algebraMap F K).injective g).symm
  have h1 := lambert_ht_pow2_QB k (τ g) b hb0 hb1 hb2 hmin'
  have h2 : HT.Hypertranscendental (HT.lambert g) := by
    refine HT.Hypertranscendental.of_map (i := (τ : F →+* QB)) τ.toRingHom.injective ?_
    rw [HT.map_lambert]
    exact h1
  have h3 := h2.extend (L := K)
  rwa [HT.map_lambert, hg] at h3

end

end HT.UN

#print axioms HT.UN.lambert_ht_pow2
#print axioms HT.UN.prodS_ht_pow2
