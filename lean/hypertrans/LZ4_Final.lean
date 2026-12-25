import LZ2_Period
import LZ3_Galois

/-!
# LZ4: `∑_{k≥1} ζ^k q^k/(1-q^k)` is differentially transcendental for every root of unity `ζ`

`HT.lambert a = ∑_n (∑_{d ∣ n} a^d) qⁿ`.  Every order `m ≥ 1` is covered: `a = 1` (`∑ d(n) qⁿ`), `a = -1`, and all
others, in any field of characteristic `0`.
-/

namespace HT.R.LZ

noncomputable section

/-- `∑_{η of order m} lambert η = ∑_{e d = m} μ(e) d G(q^d)`. -/
theorem sum_lambert {m : ℕ} (hm : 1 ≤ m) : ∑ η ∈ primitiveRoots m ℂ, HT.lambert η = fS m := by
  ext n
  rw [coeff_fS hm, map_sum]
  exact Finset.sum_congr rfl fun η _ => by rw [HT.lambert, PowerSeries.coeff_mk]

variable {K : Type} [Field K] [CharZero K]

/-- **Lambert series at roots of unity.**  If `a` is a root of unity of exact order `m ≥ 1` in a field of characteristic
`0`, then `∑_{k≥1} a^k q^k/(1-q^k)` satisfies no algebraic differential equation. -/
theorem lambert_ht_rootOfUnity {a : K} {m : ℕ} (hm : 1 ≤ m) (ha : IsPrimitiveRoot a m) :
    HT.Hypertranscendental (HT.lambert a) := by
  refine lambert_ht_of_sum (L := ℂ) hm ha ?_
  rw [sum_lambert hm]
  exact fS_hyperT hm

/-- The same with the order left implicit: `a ^ n = 1` for some `n ≥ 1`. -/
theorem lambert_ht_of_pow_eq_one {a : K} {n : ℕ} (hn : 1 ≤ n) (ha : a ^ n = 1) :
    HT.Hypertranscendental (HT.lambert a) :=
  lambert_ht_rootOfUnity (orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, ha⟩))
    (IsPrimitiveRoot.orderOf a)

/-- `ζ = -1`: `∑_{k≥1} (-1)^k q^k/(1-q^k)`. -/
theorem lambert_neg_one_ht : HT.Hypertranscendental (HT.lambert (-1 : K)) :=
  lambert_ht_of_pow_eq_one (n := 2) one_le_two (by norm_num)

end

end HT.R.LZ

#print axioms HT.R.LZ.lambert_ht_rootOfUnity
#print axioms HT.R.LZ.lambert_ht_of_pow_eq_one
#print axioms HT.R.LZ.lambert_neg_one_ht
