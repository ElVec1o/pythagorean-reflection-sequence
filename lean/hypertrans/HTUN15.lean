import HTUN14

/-!
# HTUN15: class-number families for an arbitrary integer base `Q ≥ 2`

Corollary 3.7(ii) of the paper is stated for `a_i = b^{e_i}` with `v(b) > 0` and strictly increasing
exponents; every integer `Q ≥ 2` is such a `b` (take the `p`-adic valuation, `p ∣ Q`).  HTUN14 used it only
for a prime `p` and `e_i = i+1`.  Here: any integer `Q ≥ 2`, any strictly increasing exponents `e_i ≥ 1`,
and the multipliers `m ∈ {1, ∏(1-q^n), ∏(1+q^n)}`.  (The three products count conjugacy classes only when
`Q` is a prime power; that identification is not part of this file.)
-/

namespace HT.UN

noncomputable section

variable {L : Type} [Field L] [CharZero L]

/-- `m / ∏(1 - Q^{e_i} q^n)` are differentially independent for every integer `Q ≥ 2`
and strictly increasing exponents `e_i ≥ 1`. -/
theorem class_products_indep_exp (Q : ℕ) (hQ : 2 ≤ Q) (r : ℕ) (e : Fin r → ℕ)
    (he : ∀ i, 1 ≤ e i) (hs : StrictMono e) (m : PowerSeries L)
    (hm : m = 1 ∨ m = HT.prodS 1 ∨ m = HT.prodS (-1)) :
    HT.DiffIndep fun i : Fin r => m * (HT.prodS ((Q : L) ^ e i))⁻¹ := by
  have hg : HT.GoodParam ((Q : ℤ) : L) :=
    HT.goodParam_int (Q : ℤ) (by omega) (by omega) (by omega)
  have hind := HT.prodS_inv_pow_indep ((Q : ℤ) : L) hg e he hs
  simp only [Int.cast_natCast] at hind
  rcases hm with rfl | rfl | rfl
  · simpa using hind
  · exact DiffIndep.mul_DA hind (DA_prodS_one) (prodS_ne_zero _)
  · exact DiffIndep.mul_DA hind (DA_prodS_neg_one) (prodS_ne_zero _)

/-- Same, with exponents `1, 2, …, r` (the families `Q, Q², Q³, …`). -/
theorem class_products_indep_int (Q : ℕ) (hQ : 2 ≤ Q) (r : ℕ) (m : PowerSeries L)
    (hm : m = 1 ∨ m = HT.prodS 1 ∨ m = HT.prodS (-1)) :
    HT.DiffIndep fun i : Fin r => m * (HT.prodS ((Q : L) ^ ((i : ℕ) + 1)))⁻¹ :=
  class_products_indep_exp Q hQ r (fun i => (i : ℕ) + 1) (fun i => by simp)
    (fun i j h => by simpa using h) m hm

end

end HT.UN

#print axioms HT.UN.class_products_indep_exp
#print axioms HT.UN.class_products_indep_int
