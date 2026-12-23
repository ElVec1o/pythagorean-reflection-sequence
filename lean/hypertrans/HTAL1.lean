import HTUN8
import Mathlib.RingTheory.PowerSeries.Expand

/-!
# HTAL1: the step `a^2` to `a` for `prodS`, under a conjugation `a -> -a`

If a field endomorphism `σ` of `K` sends `c` to `-c`, and `∏(1 - c^2 q^n)` is hypertranscendental, then so is
`∏(1 - c q^n)`.  Proof: `P_c * P_{-c} = P_{c^2}(q^2)` (`prodS_mul_neg`), `P_{-c} = σ(P_c)`, products and
conjugates of differentially algebraic series are differentially algebraic, and `Hypertranscendental.of_evenPart`.
-/

namespace HT.UN

open PowerSeries

noncomputable section

section

variable {K : Type} [Field K] [CharZero K]

theorem DA.mul {f g : PowerSeries K} (hf : DA f) (hg : DA g) : DA (f * g) := by
  obtain ⟨s, hs, hd, hfs, hgs⟩ := DA.pair hf hg
  exact DA.of_closed hs hd (HT.Cl.mul hfs hgs)

theorem DA.map {f : PowerSeries K} (σ : K →+* K) (h : DA f) : DA (PowerSeries.map σ f) :=
  fun hht => h (HT.Hypertranscendental.of_map σ.injective hht)

end

section

variable {R : Type*} [CommRing R]

theorem map_prodS {S : Type*} [CommRing S] (σ : R →+* S) (a : R) :
    PowerSeries.map σ (HT.prodS a) = HT.prodS (σ a) := by
  refine HT.prodS_unique fun N => ?_
  have h := (map_dvd (PowerSeries.map σ : PowerSeries R →+* PowerSeries S) (HT.prodS_sub_dvd a N))
  have h2 : (PowerSeries.X : PowerSeries S) ^ N ∣ PowerSeries.X ^ (N + 1) := pow_dvd_pow _ (Nat.le_succ N)
  have h3 : PowerSeries.X ^ N ∣ PowerSeries.map σ (HT.prodS a) -
      ∏ i ∈ Finset.range N, (1 - PowerSeries.C (σ a) * PowerSeries.X ^ (i + 1)) := by
    refine h2.trans ?_
    simpa [map_sub, map_prod, map_pow, map_mul] using h
  exact h3

/-- `P_a P_{-a} = P_{a^2}(q^2)`. -/
theorem prodS_mul_neg (a : R) :
    HT.prodS a * HT.prodS (-a) = PowerSeries.expand 2 two_ne_zero (HT.prodS (a ^ 2)) := by
  refine HT.eq_of_X_pow_dvd fun L => ?_
  set pA := ∏ i ∈ Finset.range L, (1 - PowerSeries.C a * PowerSeries.X ^ (i + 1)) with hpA
  set pB := ∏ i ∈ Finset.range L, (1 - PowerSeries.C (-a) * PowerSeries.X ^ (i + 1)) with hpB
  set pC := ∏ i ∈ Finset.range L, (1 - PowerSeries.C (a ^ 2) * PowerSeries.X ^ (i + 1)) with hpC
  have e1 : pA * pB = PowerSeries.expand 2 two_ne_zero pC := by
    rw [hpA, hpB, hpC, ← Finset.prod_mul_distrib, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [map_sub, map_one, map_mul, map_pow, PowerSeries.expand_C, PowerSeries.expand_X]
    simp only [map_neg, map_pow]
    ring
  have dA : PowerSeries.X ^ L ∣ HT.prodS a - pA :=
    (pow_dvd_pow _ (Nat.le_succ L)).trans (HT.prodS_sub_dvd a L)
  have dB : PowerSeries.X ^ L ∣ HT.prodS (-a) - pB :=
    (pow_dvd_pow _ (Nat.le_succ L)).trans (HT.prodS_sub_dvd (-a) L)
  have dC : PowerSeries.X ^ L ∣ PowerSeries.expand 2 two_ne_zero (HT.prodS (a ^ 2)) -
      PowerSeries.expand 2 two_ne_zero pC := by
    rw [← map_sub]
    have := HT.prodS_sub_dvd (a ^ 2) L
    obtain ⟨g, hg⟩ := this
    rw [hg, map_mul, map_pow, PowerSeries.expand_X]
    exact ⟨PowerSeries.X ^ (L + 2) * PowerSeries.expand 2 two_ne_zero g, by ring⟩
  have : HT.prodS a * HT.prodS (-a) - PowerSeries.expand 2 two_ne_zero (HT.prodS (a ^ 2)) =
      (HT.prodS a - pA) * HT.prodS (-a) + pA * (HT.prodS (-a) - pB) -
      (PowerSeries.expand 2 two_ne_zero (HT.prodS (a ^ 2)) - PowerSeries.expand 2 two_ne_zero pC) := by
    have : pA * pB = PowerSeries.expand 2 two_ne_zero pC := e1
    linear_combination this
  rw [this]
  exact ((dA.mul_right _).add (dB.mul_left _)).sub dC

theorem evenPart_expand (g : PowerSeries R) :
    HT.evenPart (PowerSeries.expand 2 two_ne_zero g) = g := by
  ext n
  rw [HT.evenPart, PowerSeries.coeff_mk, PowerSeries.coeff_expand_mul]

end

section

variable {K : Type} [Field K] [CharZero K]

/-- **Step.**  If `σ c = -c` for a ring endomorphism `σ` of `K`, then `P_{c^2}` hypertranscendental implies
`P_c` hypertranscendental. -/
theorem prodS_ht_of_sq (σ : K →+* K) (c : K) (hσ : σ c = -c)
    (h : HT.Hypertranscendental (HT.prodS (c ^ 2))) : HT.Hypertranscendental (HT.prodS c) := by
  by_contra hc
  have h1 : DA (HT.prodS (-c)) := by
    have := DA.map σ (show DA (HT.prodS c) from hc)
    rwa [map_prodS, hσ] at this
  have h2 : DA (HT.prodS c * HT.prodS (-c)) := DA.mul (show DA (HT.prodS c) from hc) h1
  apply h2
  refine HT.Hypertranscendental.of_evenPart ?_
  rw [prodS_mul_neg, evenPart_expand]
  exact h

end

end

end HT.UN

#print axioms HT.UN.prodS_ht_of_sq
