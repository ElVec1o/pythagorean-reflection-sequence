import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# LZ1: the sum of the Lambert series over the primitive `m`-th roots of unity

`exG d = G(q^d)` with `G = ∑ d(n) qⁿ` (`exG_eq_expand`), and
`fS m = ∑_{e d = m} μ(e) d G(q^d)`.

* `ramanujan`: `∑_{e d = m} μ(e) (d if d ∣ k else 0) = ∑_{η of order m} η^k`.
* `coeff_fS`: the `n`-th coefficient of `fS m` is `∑_{η of order m} ∑_{k ∣ n} η^k`.
-/

namespace HT.R.LZ

open Finset

noncomputable section

/-- `G(q^d)`, `G = ∑ d(n) qⁿ`. -/
def exG (d : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => if d ∣ n then (((n / d).divisors.card : ℕ) : ℂ) else 0

theorem coeff_exG (d n : ℕ) :
    PowerSeries.coeff n (exG d) = if d ∣ n then (((n / d).divisors.card : ℕ) : ℂ) else 0 := by
  rw [exG, PowerSeries.coeff_mk]

theorem exG_eq_expand (d : ℕ) (hd : d ≠ 0) :
    exG d = PowerSeries.expand d hd (PowerSeries.mk fun n => ((n.divisors.card : ℕ) : ℂ)) := by
  ext n
  rw [coeff_exG, PowerSeries.coeff_expand, PowerSeries.coeff_mk]

/-- `∑_{e d = m} μ(e) d G(q^d)`. -/
def fS (m : ℕ) : PowerSeries ℂ :=
  ∑ x ∈ m.divisorsAntidiagonal,
    PowerSeries.C ((ArithmeticFunction.moebius x.1 : ℂ) * (x.2 : ℂ)) * exG x.2

/-- Power sums over all `m`-th roots of unity. -/
theorem sum_roots_pow {m : ℕ} (hm : 0 < m) (k : ℕ) :
    ∑ η ∈ Polynomial.nthRootsFinset m (1 : ℂ), η ^ k = if m ∣ k then (m : ℂ) else 0 := by
  have hζ := Complex.isPrimitiveRoot_exp m hm.ne'
  set ζ := Complex.exp (2 * Real.pi * Complex.I / m)
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hm.ne'
  split_ifs with h
  · obtain ⟨c, rfl⟩ := h
    have : ∀ η ∈ Polynomial.nthRootsFinset m (1 : ℂ), η ^ (m * c) = 1 := fun η hη => by
      rw [pow_mul, (Polynomial.mem_nthRootsFinset hm 1).1 hη, one_pow]
    rw [Finset.sum_congr rfl this, Finset.sum_const, hζ.card_nthRootsFinset, nsmul_eq_mul, mul_one]
  · have hk : ζ ^ k ≠ 1 := fun e => h (hζ.dvd_of_pow_eq_one k e)
    have key : ∑ η ∈ Polynomial.nthRootsFinset m (1 : ℂ), (ζ * η) ^ k
        = ∑ η ∈ Polynomial.nthRootsFinset m (1 : ℂ), η ^ k := by
      refine Finset.sum_nbij' (fun η => ζ * η) (fun η => ζ⁻¹ * η) ?_ ?_ ?_ ?_ ?_
      · intro η hη
        rw [Polynomial.mem_nthRootsFinset hm] at hη ⊢
        rw [mul_pow, hη, hζ.pow_eq_one, one_mul]
      · intro η hη
        rw [Polynomial.mem_nthRootsFinset hm] at hη ⊢
        rw [mul_pow, hη, inv_pow, hζ.pow_eq_one, inv_one, one_mul]
      · intro η _
        exact inv_mul_cancel_left₀ hζ0 η
      · intro η _
        exact mul_inv_cancel_left₀ hζ0 η
      · intro η _
        rfl
    simp only [mul_pow] at key
    rw [← Finset.mul_sum] at key
    have h2 : (ζ ^ k - 1) * ∑ η ∈ Polynomial.nthRootsFinset m (1 : ℂ), η ^ k = 0 := by
      linear_combination key
    exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hk)

/-- Ramanujan sums. -/
theorem ramanujan (k : ℕ) {m : ℕ} (hm : 0 < m) :
    ∑ x ∈ m.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℂ) * (if x.2 ∣ k then (x.2 : ℂ) else 0)
      = ∑ η ∈ primitiveRoots m ℂ, η ^ k := by
  classical
  refine (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℂ)
    (f := fun m => ∑ η ∈ primitiveRoots m ℂ, η ^ k)
    (g := fun m => if m ∣ k then (m : ℂ) else 0)).1 (fun n hn => ?_) m hm
  rw [← sum_roots_pow hn k, IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots,
    Finset.sum_biUnion]
  intro i _ j _ hij
  exact IsPrimitiveRoot.disjoint hij

theorem card_filter_dvd {d : ℕ} (hd : 0 < d) (n : ℕ) :
    (n.divisors.filter (d ∣ ·)).card = if d ∣ n then (n / d).divisors.card else 0 := by
  split_ifs with h
  · obtain ⟨c, rfl⟩ := h
    rw [Nat.mul_div_cancel_left c hd]
    symm
    refine Finset.card_nbij' (fun k => d * k) (fun k => k / d) ?_ ?_ ?_ ?_
    · intro k hk
      have hk' := Nat.mem_divisors.1 (Finset.mem_coe.1 hk)
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Nat.mem_divisors.2
        ⟨Nat.mul_dvd_mul_left d hk'.1, mul_ne_zero hd.ne' hk'.2⟩, dvd_mul_right d k⟩)
    · intro k hk
      obtain ⟨h1, e, rfl⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hk)
      have h1' := Nat.mem_divisors.1 h1
      refine Finset.mem_coe.2 ?_
      show d * e / d ∈ _
      rw [Nat.mul_div_cancel_left e hd]
      exact Nat.mem_divisors.2 ⟨Nat.dvd_of_mul_dvd_mul_left hd h1'.1, right_ne_zero_of_mul h1'.2⟩
    · intro k _
      exact Nat.mul_div_cancel_left k hd
    · intro k hk
      exact Nat.mul_div_cancel' (Finset.mem_filter.1 (Finset.mem_coe.1 hk)).2
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun k hk hdk => h (hdk.trans (Nat.mem_divisors.1 hk).1)

theorem sum_div_ite {d : ℕ} (hd : 0 < d) (n : ℕ) :
    ∑ k ∈ n.divisors, (if d ∣ k then (d : ℂ) else 0) = (d : ℂ) * PowerSeries.coeff n (exG d) := by
  rw [coeff_exG, ← Finset.sum_filter, Finset.sum_const, card_filter_dvd hd, nsmul_eq_mul]
  split_ifs <;> simp [mul_comm]

/-- **LZ1.**  `fS m = ∑_{η of order m} ∑_{n} (∑_{k ∣ n} η^k) qⁿ`, coefficientwise. -/
theorem coeff_fS {m : ℕ} (hm : 0 < m) (n : ℕ) :
    PowerSeries.coeff n (fS m) = ∑ η ∈ primitiveRoots m ℂ, ∑ k ∈ n.divisors, η ^ k := by
  rw [Finset.sum_comm, Finset.sum_congr rfl fun k _ => (ramanujan k hm).symm, Finset.sum_comm, fS,
    map_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx2 : 0 < x.2 := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hx)
  rw [← Finset.mul_sum, sum_div_ite hx2, PowerSeries.coeff_C_mul, mul_assoc]

theorem snd_pos {m : ℕ} {x : ℕ × ℕ} (hx : x ∈ m.divisorsAntidiagonal) : 0 < x.2 :=
  Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hx)

end

end HT.R.LZ

#print axioms HT.R.LZ.exG_eq_expand
#print axioms HT.R.LZ.coeff_fS
