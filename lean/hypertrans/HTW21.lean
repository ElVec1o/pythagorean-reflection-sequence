import HTW20
import HTPL7

/-!
# HTW21: Corollary W2

For every field `K` of characteristic 0 (in particular `K = ℂ`) and every `a ∈ K`, `a ≠ 0`, that is not a root of
unity, the series

  `HT.prodS a = ∏_{n≥1} (1 - a qⁿ)`,  its inverse,  `HT.lambert a = ∑_{k≥1} aᵏ qᵏ/(1-qᵏ)`  and
  `serR 1 a = ∑_{k≥1} aᵏ qᵏ/(1-qᵏ)²`

satisfy no algebraic differential equation over `K[q]` (`HT.Hypertranscendental`).

Three cases, as in the hand write-up:
1. `a` transcendental over `ℚ`: `HT.UN.prodS_ht'`, `HT.UN.prodS_inv_ht'`, `HT.UN.lambert_ht'` (p-adic criterion
   after specialisation; earlier files).
2. `a` algebraic with `a⁻¹` integral over `ℤ` (this contains the algebraic units): Theorem W, Kronecker's theorem
   and the Galois twist (`HTW14`, `HTW18`, `HTW19`, `HTW20`).
3. `a` algebraic with `a⁻¹` not integral over `ℤ`: p-adic criterion, `HT.PL.prodS_ht_alg`,
   `HT.PL.prodS_inv_ht_alg`, `HT.PL.lambert_ht_alg` (earlier files).

Not covered, and not claimed: `a` a root of unity (for the product `a = 1` and `a = -1` are differentially
algebraic, `HT.UN.DA_prodS_one`, `HT.UN.DA_prodS_neg_one`; `a = 0` gives the constant series `1` resp. `0`).
-/

namespace HT.W

noncomputable section

variable {K : Type} [Field K] [CharZero K]

/-- **Corollary W2, product.**  `∏_{n≥1} (1 - a qⁿ)` is hypertranscendental for every `a ≠ 0` that is not a root
of unity. -/
theorem prodS_ht_all (a : K) (h0 : a ≠ 0) (hru : ∀ n : ℕ, 0 < n → a ^ n ≠ 1) :
    HT.Hypertranscendental (HT.prodS a) := by
  by_cases hi : IsIntegral ℤ a⁻¹
  · exact prodS_ht_of_inv_integral a h0 hi hru
  · by_cases halg : IsAlgebraic ℚ a
    · exact HT.PL.prodS_ht_alg a ⟨halg, fun h => hi h.2⟩
    · exact HT.UN.prodS_ht' a (Or.inr halg)

/-- **Corollary W2, inverse product.** -/
theorem prodS_inv_ht_all (a : K) (h0 : a ≠ 0) (hru : ∀ n : ℕ, 0 < n → a ^ n ≠ 1) :
    HT.Hypertranscendental (HT.prodS a)⁻¹ :=
  HT.UN.inv_ht_of_ht (prodS_ht_all a h0 hru) (by rw [HT.UN.const_prodS]; exact one_ne_zero)

/-- **Corollary W2, Lambert series.**  `∑_{k≥1} aᵏ qᵏ/(1-qᵏ) = ∑ₙ (∑_{d ∣ n} a^d) qⁿ` is hypertranscendental for
every `a ≠ 0` that is not a root of unity. -/
theorem lambert_ht_all (a : K) (h0 : a ≠ 0) (hru : ∀ n : ℕ, 0 < n → a ^ n ≠ 1) :
    HT.Hypertranscendental (HT.lambert a) := by
  by_cases hi : IsIntegral ℤ a⁻¹
  · exact lambert_ht_of_inv_integral a h0 hi hru
  · by_cases halg : IsAlgebraic ℚ a
    · exact HT.PL.lambert_ht_alg a ⟨halg, fun h => hi h.2⟩
    · exact HT.UN.lambert_ht' a (Or.inr halg)

/-- The series `∑_{k≥1} aᵏ qᵏ/(1-qᵏ)²` (the logarithmic derivative of the product, up to sign), same range. -/
theorem serR_one_ht_all (a : K) (h0 : a ≠ 0) (hru : ∀ n : ℕ, 0 < n → a ^ n ≠ 1) :
    HT.Hypertranscendental (serR 1 a) :=
  serR_ht_of_prodS (prodS_ht_all a h0 hru)

/-- **Corollary W2 over `ℂ`**, one statement. -/
theorem corollaryW2 (a : ℂ) (h0 : a ≠ 0) (hru : ∀ n : ℕ, 0 < n → a ^ n ≠ 1) :
    HT.Hypertranscendental (HT.prodS a) ∧ HT.Hypertranscendental (HT.prodS a)⁻¹ ∧
      HT.Hypertranscendental (HT.lambert a) :=
  ⟨prodS_ht_all a h0 hru, prodS_inv_ht_all a h0 hru, lambert_ht_all a h0 hru⟩

end

end HT.W

#print axioms HT.W.prodS_ht_all
#print axioms HT.W.prodS_inv_ht_all
#print axioms HT.W.lambert_ht_all
#print axioms HT.W.serR_one_ht_all
#print axioms HT.W.corollaryW2
