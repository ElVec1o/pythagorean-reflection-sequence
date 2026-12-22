import HTUVPlace
import HTField

/-!
# `2H_0` is hypertranscendental over every field of characteristic 0
-/

namespace HT

open Polynomial

noncomputable section

/-- A nonzero constant factor does not matter. -/
lemma Hypertranscendental.of_smul {K : Type} [Field K] {f g : PowerSeries K} {r : K} (hr : r ≠ 0)
    (h : Hypertranscendental f) (hg : PowerSeries.C r * g = f) : Hypertranscendental g := by
  intro P hP h0
  let φ : K → MvPolynomial ℕ K[X] →+* MvPolynomial ℕ K[X] := fun s =>
    MvPolynomial.eval₂Hom MvPolynomial.C fun j => MvPolynomial.C (C s) * MvPolynomial.X j
  have hφ : ∀ s, s * r = 1 → ∀ Q, φ r (φ s Q) = Q := by
    intro s hs Q
    have : (φ r).comp (φ s) = RingHom.id _ := by
      apply MvPolynomial.ringHom_ext
      · intro p; simp [φ]
      · intro j
        simp only [φ, RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_mul,
          MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, RingHom.id_apply]
        rw [← mul_assoc, ← MvPolynomial.C_mul, ← C_mul, hs, C_1, MvPolynomial.C_1, one_mul]
    exact congrArg (fun F : MvPolynomial ℕ K[X] →+* MvPolynomial ℕ K[X] => F Q) this
  have hdq : ∀ j, dq^[j] f = PowerSeries.C r * dq^[j] g := by
    intro j
    induction j with
    | zero => exact hg.symm
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      ext n
      simp [PowerSeries.coeff_derivative]
  refine h (φ r⁻¹ P) (fun h1 => hP ?_) ?_
  · rw [← hφ r⁻¹ (inv_mul_cancel₀ hr) P, h1, map_zero]
  · have : (MvPolynomial.eval₂Hom (Polynomial.coeToPowerSeries.ringHom) fun j => dq^[j] f).comp (φ r⁻¹) =
        MvPolynomial.eval₂Hom (Polynomial.coeToPowerSeries.ringHom) fun j => dq^[j] g := by
      apply MvPolynomial.ringHom_ext
      · intro p; simp [φ]
      · intro j
        simp only [φ, RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_mul,
          MvPolynomial.eval₂_C, MvPolynomial.eval₂_X]
        rw [hdq]
        change ((C r⁻¹ : K[X]) : PowerSeries K) * _ = _
        rw [Polynomial.coe_C, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hr, map_one, one_mul]
    have h2 := congrArg (fun F : MvPolynomial ℕ K[X] →+* PowerSeries K => F P) this
    exact h2.trans h0

/-- `2H_0`, over every field of characteristic 0. -/
theorem PhiS_hypertranscendental (𝓕 : Forms) {L : Type} [Field L] [CharZero L] :
    Hypertranscendental (PhiS 𝓕 L) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let k := AlgebraicClosure (ZMod 2)
  let W := WittVector 2 k
  have : CharZero W := witt_charZero 2 k
  have : CharZero (FractionRing W) := charZero_of_injective_algebraMap
    (IsFractionRing.injective W (FractionRing W))
  obtain ⟨B, hB⟩ := exists_place_witt 2 k
  have h3 := Hypertranscendental.transfer (O := W) (K := FractionRing W) (F := ℚ) (L := L)
    (f := PhiS 𝓕 W) (f₀ := PhiS 𝓕 ℚ) (by rw [map_PhiS, map_PhiS]) (PhiS_place 𝓕 B (by simpa using hB))
  rwa [map_PhiS] at h3

end

end HT
#print axioms HT.PhiS_hypertranscendental
