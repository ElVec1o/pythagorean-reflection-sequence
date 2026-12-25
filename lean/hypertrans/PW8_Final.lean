import PW8a_Analytic
import PW8b_Descent
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# PW8: `∏_{n≥1} (1 - ζ qⁿ)` is hypertranscendental for every root of unity `ζ ≠ ±1`

* `gS_hyperT` (PW8a): `theoremA` applied with `κ = 2`, `N = Nlat c`, `Np τ = Nlat c (-τ)`, `H = Hf c`, for any odd `c ≠ 0`.
* `serR_ht_complex`: `serR 1 a` for a primitive `m`-th root of unity `a ∈ ℂ`, `m ≥ 3` (the even part is `DA_Xs`).
* `serR_ht_rootOfUnity`, `prodS_ht_rootOfUnity`, `prodS_inv_ht_rootOfUnity`: over any field of characteristic `0`.

Split into PW8a (analysis), PW8b (descent) and this file to keep the memory of each build low; see NOTES_M1.md.
-/

namespace HT.R.PW

open Complex HT.W HT.R
open scoped Real

noncomputable section

theorem ca_ne {a : ℂ} {m : ℕ} (ha : IsPrimitiveRoot a m) (hm : 3 ≤ m) : ca a m ≠ 0 := by
  intro h
  have h1 : ca a m ((1 : ℕ) : ZMod m) = 0 := congrFun h _
  rw [ca_nat ha.pow_eq_one, pow_one, pow_one] at h1
  have ha0 : a ≠ 0 := ha.ne_zero (by omega)
  have h2 : a ^ 2 = 1 := by
    have h3 : a * a⁻¹ = 1 := mul_inv_cancel₀ ha0
    linear_combination a * h1 + h3
  have h4 := Nat.le_of_dvd two_pos (ha.dvd_of_pow_eq_one 2 h2)
  omega

/-! ### From `g` to `serR 1 a` over `ℂ` -/

/-- `∑ (a^k - a^{-k}) l q^{kl} = serR 1 a - serR 1 a⁻¹`. -/
theorem gS_ca {a : ℂ} {m : ℕ} [NeZero m] (h : a ^ m = 1) :
    gS (ca a m) = serR 1 a - serR 1 a⁻¹ := by
  rw [← dsum_diff a]
  ext n
  unfold gS HT.UN.dsum
  rw [coeff_dS, PowerSeries.coeff_mk]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold gF
  rw [ca_nat h]

/-- `serR 1 a = ∑ aᵏ qᵏ/(1-qᵏ)²` for a complex root of unity of order `≥ 3`. -/
theorem serR_ht_complex {a : ℂ} {m : ℕ} (ha : IsPrimitiveRoot a m) (hm : 3 ≤ m) :
    HT.Hypertranscendental (serR 1 a) := by
  haveI : NeZero m := ⟨by omega⟩
  have ha0 : a ≠ 0 := ha.ne_zero (by omega)
  have ha1 : a ≠ 1 := by
    intro h
    have h4 := Nat.le_of_dvd one_pos (ha.dvd_of_pow_eq_one 1 (by rw [h, one_pow]))
    omega
  have hg : HT.Hypertranscendental (gS (ca a m)) :=
    gS_hyperT (ca a m) (ca_odd ha.pow_eq_one) (ca_ne ha hm)
  rw [gS_ca ha.pow_eq_one] at hg
  exact serR_ht_of_diff ha0 ha1 hg

/-! ### Any field of characteristic `0` -/

section AnyField

variable {K : Type} [Field K] [CharZero K]

/-- `∑_{k≥1} aᵏ qᵏ/(1-qᵏ)²` is hypertranscendental for every root of unity `a` of order `≥ 3`. -/
theorem serR_ht_rootOfUnity {a : K} {m : ℕ} (ha : IsPrimitiveRoot a m) (hm : 3 ≤ m) :
    HT.Hypertranscendental (serR 1 a) :=
  serR_ht_descend ha hm fun _ hb => serR_ht_complex hb hm

/-- **The product theorem.**  If `a` is a root of unity of order `m ≥ 3` (that is, `a ≠ ±1`) in a field of
characteristic `0`, then `∏_{n≥1} (1 - a qⁿ)` satisfies no algebraic differential equation. -/
theorem prodS_ht_rootOfUnity {a : K} {m : ℕ} (ha : IsPrimitiveRoot a m) (hm : 3 ≤ m) :
    HT.Hypertranscendental (HT.prodS a) :=
  prodS_ht_of_serR (serR_ht_rootOfUnity ha hm)

/-- The inverse product. -/
theorem prodS_inv_ht_rootOfUnity {a : K} {m : ℕ} (ha : IsPrimitiveRoot a m) (hm : 3 ≤ m) :
    HT.Hypertranscendental (HT.prodS a)⁻¹ :=
  prodS_inv_ht_of_serR (serR_ht_rootOfUnity ha hm)

end AnyField

end

end HT.R.PW

#print axioms HT.R.PW.serR_ht_rootOfUnity
#print axioms HT.R.PW.prodS_ht_rootOfUnity
#print axioms HT.R.PW.prodS_inv_ht_rootOfUnity
