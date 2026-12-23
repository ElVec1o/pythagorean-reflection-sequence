import HTUN8
import HTW1

/-!
# HTW17: the series of Theorem W over any ring; its link with `HT.lambert` and `HT.prodS`

`serR κ a = ∑_{k≥1} aᵏ qᵏ/(1-qᵏ)^(κ+1)` over a commutative ring (`serW κ a` for `R = ℂ`, by `rfl`).

* `serR_zero`: `serR 0 a = HT.lambert a`.
* `serR_one`: `serR 1 a = ∑_{k,n≥1} n aᵏ q^{kn}`, and `Dq_prodS'`: `q P_a' = -(serR 1 a) P_a` for
  `P_a = HT.prodS a = ∏_{n≥1} (1 - a qⁿ)` (logarithmic derivative; `HT.UN.Dq_prodS`).
* `prodS_ht_iff`: over a field of characteristic 0, `P_a` is hypertranscendental if and only if `serR 1 a` is.
  (Corollary W1 of the hand write-up is the direction "if".)

No analysis is imported here.
-/

namespace HT.W

open PowerSeries

noncomputable section

section Ring

variable {R : Type*} [CommRing R]

/-- The coefficient of `q^n` in `∑_{k≥1} a^k q^k/(1-q^k)^(κ+1)`, over any commutative ring. -/
def coefR (κ : ℕ) (a : R) (n : ℕ) : R :=
  ∑ d ∈ n.divisors, (((n / d - 1 + κ).choose κ : ℕ) : R) * a ^ d

/-- `∑_{k≥1} a^k q^k/(1-q^k)^(κ+1)` as a formal power series over any commutative ring. -/
def serR (κ : ℕ) (a : R) : PowerSeries R := PowerSeries.mk (coefR κ a)

/-- Over `ℂ` this is the series of Theorem W. -/
theorem serR_complex (κ : ℕ) (a : ℂ) : serR κ a = serW κ a := rfl

theorem map_serR {S : Type*} [CommRing S] (i : R →+* S) (κ : ℕ) (a : R) :
    PowerSeries.map i (serR κ a) = serR κ (i a) := by
  ext n
  simp [serR, coefR, map_sum]

theorem serR_zero (a : R) : serR 0 a = HT.lambert a := by
  ext n
  simp [serR, coefR, HT.lambert]

theorem serR_one (a : R) : serR 1 a = HT.UN.dsum fun k n => (n : R) * a ^ k := by
  ext n
  simp only [serR, coefR, HT.UN.dsum, coeff_mk]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h1 : 1 ≤ n / d := by
    obtain ⟨hdn, hn⟩ := Nat.mem_divisors.1 hd
    exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdn)
      (Nat.pos_of_dvd_of_pos hdn (Nat.pos_of_ne_zero hn))
  rw [Nat.choose_one_right, Nat.sub_add_cancel h1]

/-- `q d/dq` of the product: `q P_a' = -(∑ aᵏ qᵏ/(1-qᵏ)²) P_a`. -/
theorem Dq_prodS' (a : R) : HT.UN.Dq (HT.prodS a) = -(serR 1 a) * HT.prodS a := by
  rw [HT.UN.Dq_prodS, serR_one]
  ring

end Ring

section Field

variable {K : Type} [Field K] [CharZero K]

/-- If `f ≠ 0` is differentially algebraic, so is its logarithmic derivative `x = q f'/f`. -/
theorem DA_logDeriv {f x : PowerSeries K} (hf : HT.UN.DA f) (h0 : f ≠ 0)
    (h : HT.UN.Dq f = x * f) : HT.UN.DA x := by
  obtain ⟨s, hs, hd, hfs⟩ := hf.exists_closed
  refine HT.UN.DA.of_closed hs hd ?_
  have h1 : HT.Cl s (HT.UN.Dq f) := by
    have hX := HT.Cl.poly s (Polynomial.X : Polynomial K)
    rw [Polynomial.coe_X] at hX
    exact hX.mul (HT.Cl.dq hd hfs)
  rw [h, mul_comm] at h1
  exact IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero h0) hfs h1

/-- **Corollary W1, algebraic step.**  If `∑ aᵏ qᵏ/(1-qᵏ)²` is hypertranscendental, so is `∏ (1 - a qⁿ)`. -/
theorem prodS_ht_of_serR {a : K} (h : HT.Hypertranscendental (serR 1 a)) :
    HT.Hypertranscendental (HT.prodS a) := by
  by_contra h2
  have h3 : HT.UN.DA (-(serR 1 a)) :=
    DA_logDeriv h2 (HT.UN.prodS_ne_zero a) (Dq_prodS' a)
  have h4 := HT.UN.DA.neg h3
  rw [neg_neg] at h4
  exact h4 h

/-- The converse: if `∏ (1 - a qⁿ)` is hypertranscendental, so is `∑ aᵏ qᵏ/(1-qᵏ)²`. -/
theorem serR_ht_of_prodS {a : K} (h : HT.Hypertranscendental (HT.prodS a)) :
    HT.Hypertranscendental (serR 1 a) := by
  by_contra h2
  have h3 : HT.UN.DA (-(serR 1 a)) := HT.UN.DA.neg h2
  exact HT.UN.DA.of_logDeriv (HT.UN.prodS_ne_zero a) h3 (Dq_prodS' a) h

theorem prodS_ht_iff (a : K) :
    HT.Hypertranscendental (HT.prodS a) ↔ HT.Hypertranscendental (serR 1 a) :=
  ⟨serR_ht_of_prodS, prodS_ht_of_serR⟩

/-- The inverse product `∏ (1 - a qⁿ)⁻¹`. -/
theorem prodS_inv_ht_of_serR {a : K} (h : HT.Hypertranscendental (serR 1 a)) :
    HT.Hypertranscendental (HT.prodS a)⁻¹ :=
  HT.UN.inv_ht_of_ht (prodS_ht_of_serR h) (by rw [HT.UN.const_prodS]; exact one_ne_zero)

end Field

end

end HT.W

#print axioms HT.W.serR_zero
#print axioms HT.W.map_serR
#print axioms HT.W.prodS_ht_iff
#print axioms HT.W.prodS_inv_ht_of_serR
