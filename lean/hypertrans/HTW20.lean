import HTW16
import HTW17
import HTW18
import HTW19

/-!
# HTW20: Corollary W1 and the archimedean part of Corollary W2

All statements use the project's `HT.Hypertranscendental`; `HT.prodS a = ∏_{n≥1} (1 - a qⁿ)`,
`HT.lambert a = ∑_{k≥1} aᵏ qᵏ/(1-qᵏ)`, `serR κ a = ∑_{k≥1} aᵏ qᵏ/(1-qᵏ)^(κ+1)` (`HTW17`).

* `lambert_ht_disc`, `prodS_ht_disc` (**Corollary W1**), `prodS_inv_ht_disc`: complex `a`, `0 < ‖a‖ < 1`.
* `serR_ht_of_inv_integral`, `lambert_ht_of_inv_integral`, `prodS_ht_of_inv_integral`,
  `prodS_inv_ht_of_inv_integral`: any field `K` of characteristic 0, `a ≠ 0` not a root of unity with `a⁻¹`
  integral over `ℤ`.  This contains **Corollary W2, Case 2** (algebraic units of infinite order): `prodS_ht_unit`,
  `lambert_ht_unit`.
* `serW_ratFunc`: Theorem W with coefficients in `ℂ(q)` (`Hypertranscendental.ratFunc`).

Memory: this file imports the analysis files behind `HTW14` together with `HTCriterion`; see `NOTES_W2.md`.
-/

namespace HT.W

open Polynomial LaurentSeries

noncomputable section

/-! ### `0 < ‖a‖ < 1` -/

/-- Theorem W for `serR` (`= serW` over `ℂ`). -/
theorem serR_ht_disc (κ : ℕ) (a : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1) :
    HT.Hypertranscendental (serR κ a) :=
  serW_hypertranscendental κ a ha0 ha

/-- Theorem W, `D = 1`, for the project's Lambert series `HT.lambert a = ∑ₙ (∑_{d ∣ n} a^d) qⁿ`. -/
theorem lambert_ht_disc (a : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1) :
    HT.Hypertranscendental (HT.lambert a) := by
  rw [← serR_zero]
  exact serR_ht_disc 0 a ha0 ha

/-- **Corollary W1.**  For complex `a` with `0 < ‖a‖ < 1` the product `∏_{n≥1} (1 - a qⁿ)` satisfies no algebraic
differential equation over `ℂ[q]`. -/
theorem prodS_ht_disc (a : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1) :
    HT.Hypertranscendental (HT.prodS a) :=
  prodS_ht_of_serR (serR_ht_disc 1 a ha0 ha)

/-- Corollary W1 for the inverse product `∏_{n≥1} (1 - a qⁿ)⁻¹`. -/
theorem prodS_inv_ht_disc (a : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1) :
    HT.Hypertranscendental (HT.prodS a)⁻¹ :=
  prodS_inv_ht_of_serR (serR_ht_disc 1 a ha0 ha)

/-- Theorem W over `ℂ(q)`: `𝓚` is any field of fractions of `ℂ[q]`, embedded in `ℂ((q))` by `φ`. -/
theorem serW_ratFunc (κ : ℕ) (a : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1) {𝓚 : Type*} [Field 𝓚]
    [Algebra ℂ[X] 𝓚] [IsFractionRing ℂ[X] 𝓚] (φ : 𝓚 →+* ℂ⸨X⸩)
    (hφ : ∀ p : ℂ[X], φ (algebraMap ℂ[X] 𝓚 p) = HahnSeries.ofPowerSeries ℤ ℂ (p : PowerSeries ℂ))
    (P : MvPolynomial ℕ 𝓚) (hP : P ≠ 0) :
    MvPolynomial.eval₂ φ (fun j => D^[j] (HahnSeries.ofPowerSeries ℤ ℂ (serW κ a))) P ≠ 0 :=
  (serW_hypertranscendental κ a ha0 ha).ratFunc φ hφ P hP

/-! ### `a⁻¹` an algebraic integer, `a` not a root of unity; any field of characteristic 0 -/

section Twist

variable {K : Type} [Field K] [CharZero K]

/-- Theorem W after the Galois twist: every `κ`, every `a ≠ 0` that is not a root of unity and whose inverse is
integral over `ℤ`. -/
theorem serR_ht_of_inv_integral (κ : ℕ) (a : K) (h0 : a ≠ 0) (ha' : IsIntegral ℤ a⁻¹)
    (hru : ∀ n : ℕ, 0 < n → a ^ n ≠ 1) : HT.Hypertranscendental (serR κ a) := by
  obtain ⟨φ, hφ0, hφ1⟩ := exists_embedding_norm_lt_one a h0 ha' hru
  have h := of_embedding (fun {R} _ b => serR κ b) (fun i b => map_serR i κ b) (K := K) _ φ
    (serR_ht_disc κ _ hφ0 hφ1)
  rwa [IntermediateField.AdjoinSimple.algebraMap_gen ℚ a] at h

theorem lambert_ht_of_inv_integral (a : K) (h0 : a ≠ 0) (ha' : IsIntegral ℤ a⁻¹)
    (hru : ∀ n : ℕ, 0 < n → a ^ n ≠ 1) : HT.Hypertranscendental (HT.lambert a) := by
  rw [← serR_zero]
  exact serR_ht_of_inv_integral 0 a h0 ha' hru

theorem prodS_ht_of_inv_integral (a : K) (h0 : a ≠ 0) (ha' : IsIntegral ℤ a⁻¹)
    (hru : ∀ n : ℕ, 0 < n → a ^ n ≠ 1) : HT.Hypertranscendental (HT.prodS a) :=
  prodS_ht_of_serR (serR_ht_of_inv_integral 1 a h0 ha' hru)

theorem prodS_inv_ht_of_inv_integral (a : K) (h0 : a ≠ 0) (ha' : IsIntegral ℤ a⁻¹)
    (hru : ∀ n : ℕ, 0 < n → a ^ n ≠ 1) : HT.Hypertranscendental (HT.prodS a)⁻¹ :=
  prodS_inv_ht_of_serR (serR_ht_of_inv_integral 1 a h0 ha' hru)

/-- **Corollary W2, Case 2** for the product: `a` an algebraic unit that is not a root of unity. -/
theorem prodS_ht_unit (a : K) (h0 : a ≠ 0) (_ha : IsIntegral ℤ a) (ha' : IsIntegral ℤ a⁻¹)
    (hru : ∀ n : ℕ, 0 < n → a ^ n ≠ 1) : HT.Hypertranscendental (HT.prodS a) :=
  prodS_ht_of_inv_integral a h0 ha' hru

/-- **Corollary W2, Case 2** for the Lambert series. -/
theorem lambert_ht_unit (a : K) (h0 : a ≠ 0) (_ha : IsIntegral ℤ a) (ha' : IsIntegral ℤ a⁻¹)
    (hru : ∀ n : ℕ, 0 < n → a ^ n ≠ 1) : HT.Hypertranscendental (HT.lambert a) :=
  lambert_ht_of_inv_integral a h0 ha' hru

end Twist

end

end HT.W

#print axioms HT.W.lambert_ht_disc
#print axioms HT.W.prodS_ht_disc
#print axioms HT.W.prodS_inv_ht_disc
#print axioms HT.W.serW_ratFunc
#print axioms HT.W.serR_ht_of_inv_integral
#print axioms HT.W.lambert_ht_of_inv_integral
#print axioms HT.W.prodS_ht_of_inv_integral
#print axioms HT.W.prodS_inv_ht_of_inv_integral
#print axioms HT.W.prodS_ht_unit
#print axioms HT.W.lambert_ht_unit
