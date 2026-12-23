import HTAL2
import HTLambert
import HTUN10

/-!
# HTAL3: the Lambert series `∑ a^k q^k/(1-q^k)` for `a` a `2^k`-th root of a rational

Step: `L_a + L_{-a} = 2 L_{a^2}(q^2)`.  Then the same descent and transfer as in HTAL2, written once for a
family `S` of series compatible with ring homomorphisms.
-/

namespace HT.UN

open Polynomial PowerSeries

noncomputable section

theorem lambert_add_neg_even {R : Type*} [CommRing R] (a : R) :
    HT.evenPart (HT.lambert a + HT.lambert (-a)) = PowerSeries.C (2 : R) * HT.lambert (a ^ 2) := by
  ext n
  simp only [HT.evenPart, HT.lambert, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_C_mul]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have himg : (n.divisors).image (fun e => 2 * e) ⊆ (2 * n).divisors := by
    intro d hd
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hd
    rw [Nat.mem_divisors] at he ⊢
    exact ⟨Nat.mul_dvd_mul_left 2 he.1, by omega⟩
  rw [← Finset.sum_subset himg, Finset.sum_image]
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [pow_mul, neg_pow, show (-1 : R) ^ (2 * e) = 1 by simp [pow_mul]]
    ring
  · intro x _ y _ h; simp only at h; omega
  · intro d hd hdn
    have hodd : ¬ 2 ∣ d := by
      intro h2
      obtain ⟨e, rfl⟩ := h2
      apply hdn
      refine Finset.mem_image.2 ⟨e, ?_, rfl⟩
      rw [Nat.mem_divisors] at hd ⊢
      exact ⟨Nat.dvd_of_mul_dvd_mul_left (by norm_num) hd.1, by omega⟩
    have : Odd d := Nat.odd_iff.2 (by omega)
    rw [this.neg_pow]; ring

section

variable {K : Type} [Field K] [CharZero K]

/-- Step for the Lambert series. -/
theorem lambert_ht_of_sq (σ : K →+* K) (c : K) (hσ : σ c = -c)
    (h : HT.Hypertranscendental (HT.lambert (c ^ 2))) : HT.Hypertranscendental (HT.lambert c) := by
  by_contra hc
  have h1 : DA (HT.lambert (-c)) := by
    have := DA.map σ (show DA (HT.lambert c) from hc)
    have e : PowerSeries.map σ (HT.lambert c) = HT.lambert (σ c) := HT.map_lambert σ c
    rwa [e, hσ] at this
  have h2 : DA (HT.lambert c + HT.lambert (-c)) := by
    have := DA.sub (show DA (HT.lambert c) from hc) (DA.neg h1)
    rwa [sub_neg_eq_add] at this
  apply h2
  refine HT.Hypertranscendental.of_evenPart ?_
  rw [lambert_add_neg_even]
  by_contra hda
  exact (DA.of_C_mul (by norm_num : (2 : K) ≠ 0) (show DA _ from hda)) h

end

end

end HT.UN

#print axioms HT.UN.lambert_ht_of_sq
