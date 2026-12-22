import HTRecCore
import HTRecPer

/-!
# From series to the data `RecAt`

`recAt_of_pair`: let `f₀ ≡ A₀ + 2^n B₀/(1-q^N)`, `f₁ ≡ A₁ + 2^n B₁/(1-q^N)` modulo `2^{2n}`, `N = 2n+1`, where `A_i`, `B_i` have
periods prime to `N`, `B₁ ≡ q^{n+1} B₀` modulo 2, and `B₀` modulo 2 is prime to `1 + q + ⋯ + q^{N-1}`.  Then the sequence
`x_{2m} = [q^m] f₀`, `x_{2m+1} = [q^{m+1}] f₁` satisfies `RecAt`.
-/

namespace HT

open Polynomial

noncomputable section

lemma coeff_one_sub {R : Type*} [CommRing R] (L m : ℕ) (f : PowerSeries R) :
    PowerSeries.coeff (m + L) ((1 - PowerSeries.X ^ L) * f) = PowerSeries.coeff (m + L) f - PowerSeries.coeff m f := by
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul]

/-- The difference of `f` over the period `L`. -/
lemma dec_tail {n L : ℕ} (hL : 0 < L) {f A B : PowerSeries ℤ} (hA : Per (2 ^ (2 * n)) L A) {P : ℤ[X]} {w : PowerSeries ℤ}
    (hB : (1 - PowerSeries.X ^ L) * B = (P : PowerSeries ℤ) + PowerSeries.C ((2 ^ (2 * n) : ℕ) : ℤ) * w)
    (hf : PowerSeries.C (2 ^ (2 * n)) ∣ f - (A + PowerSeries.C (2 ^ n) * (geom ℤ (2 * n + 1) * B))) :
    ∃ D, ∀ m ≥ D, (2 ^ (2 * n) : ℤ) ∣ PowerSeries.coeff (m + L) f - PowerSeries.coeff m f -
      2 ^ n * PowerSeries.coeff (m + L) (geom ℤ (2 * n + 1) * (P : PowerSeries ℤ)) := by
  obtain ⟨p, u, hA⟩ := hA
  obtain ⟨y, hy⟩ := hf
  refine ⟨p.natDegree, fun m hm => ?_⟩
  have h1 : (1 - PowerSeries.X ^ L) * f = (p : PowerSeries ℤ) + PowerSeries.C (2 ^ n) * (geom ℤ (2 * n + 1) * (P : PowerSeries ℤ)) +
      PowerSeries.C (2 ^ (2 * n)) * (u + PowerSeries.C (2 ^ n) * geom ℤ (2 * n + 1) * w + (1 - PowerSeries.X ^ L) * y) := by
    push_cast at hA hB
    linear_combination (1 - PowerSeries.X ^ L) * hy + hA + PowerSeries.C (2 ^ n) * geom ℤ (2 * n + 1) * hB
  have h2 := congrArg (PowerSeries.coeff (m + L)) h1
  rw [coeff_one_sub, map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, Polynomial.coeff_coe,
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_add] at h2
  rw [h2, add_sub_cancel_left]
  exact dvd_mul_right _ _

lemma C_two_dvd_coeff {f : PowerSeries ℤ} (h : PowerSeries.C 2 ∣ f) (k : ℕ) : (2 : ℤ) ∣ PowerSeries.coeff k f := by
  obtain ⟨g, rfl⟩ := h
  rw [PowerSeries.coeff_C_mul]; exact dvd_mul_right _ _

theorem recAt_of_pair {n : ℕ} (hn : 1 ≤ n) {hb : 0 < 2 ^ (2 * n)} {hbN : (2 ^ (2 * n)).Coprime (2 * n + 1)}
    {f₀ f₁ A₀ A₁ B₀ B₁ : PowerSeries ℤ}
    (hA₀ : A₀ ∈ Gd (2 ^ (2 * n)) (2 * n + 1) hb hbN) (hA₁ : A₁ ∈ Gd (2 ^ (2 * n)) (2 * n + 1) hb hbN)
    (hB₀ : B₀ ∈ Gd (2 ^ (2 * n)) (2 * n + 1) hb hbN) (hB₁ : B₁ ∈ Gd (2 ^ (2 * n)) (2 * n + 1) hb hbN)
    (hf₀ : PowerSeries.C (2 ^ (2 * n)) ∣ f₀ - (A₀ + PowerSeries.C (2 ^ n) * (geom ℤ (2 * n + 1) * B₀)))
    (hf₁ : PowerSeries.C (2 ^ (2 * n)) ∣ f₁ - (A₁ + PowerSeries.C (2 ^ n) * (geom ℤ (2 * n + 1) * B₁)))
    (h2 : PowerSeries.C 2 ∣ B₁ - PowerSeries.X ^ (n + 1) * B₀) {d e : (ZMod 2)[X]}
    (hd : PowerSeries.map (Int.castRingHom (ZMod 2)) B₀ * (d : PowerSeries (ZMod 2)) = (e : PowerSeries (ZMod 2)))
    (he : IsCoprime e (Phi1 (2 * n + 1))) {x : ℕ → ℤ} (hx₀ : ∀ m, x (2 * m) = PowerSeries.coeff m f₀)
    (hx₁ : ∀ m, x (2 * m + 1) = PowerSeries.coeff (m + 1) f₁) : RecAt x n := by
  classical
  obtain ⟨L₁, h01, hc1, hP1⟩ := hA₀
  obtain ⟨L₂, h02, hc2, hP2⟩ := hA₁
  obtain ⟨L₃, h03, hc3, hP3⟩ := hB₀
  obtain ⟨L₄, h04, hc4, hP4⟩ := hB₁
  -- a common period
  obtain ⟨L, hL0, hLc, hLb, hA₀, hA₁, hB₀, hB₁⟩ : ∃ L, 0 < L ∧ L.Coprime (2 * n + 1) ∧ 2 ^ (2 * n) ∣ L ∧
      Per (2 ^ (2 * n)) L A₀ ∧ Per (2 ^ (2 * n)) L A₁ ∧ Per (2 ^ (2 * n)) L B₀ ∧ Per (2 ^ (2 * n)) L B₁ := by
    refine ⟨L₁ * L₂ * L₃ * L₄ * 2 ^ (2 * n), by positivity,
      (((hc1.mul_left hc2).mul_left hc3).mul_left hc4).mul_left hbN, dvd_mul_left _ _, ?_, ?_, ?_, ?_⟩
    · convert hP1.mul_right (L₂ * L₃ * L₄ * 2 ^ (2 * n)) using 1; ring
    · convert hP2.mul_right (L₁ * L₃ * L₄ * 2 ^ (2 * n)) using 1; ring
    · convert hP3.mul_right (L₁ * L₂ * L₄ * 2 ^ (2 * n)) using 1; ring
    · convert hP4.mul_right (L₁ * L₂ * L₃ * 2 ^ (2 * n)) using 1; ring
  obtain ⟨P₀, w₀, hP₀⟩ := hB₀
  obtain ⟨P₁, w₁, hP₁⟩ := hB₁
  obtain ⟨D₀, hD₀⟩ := dec_tail hL0 hA₀ hP₀ hf₀
  obtain ⟨D₁, hD₁⟩ := dec_tail hL0 hA₁ hP₁ hf₁
  set N := 2 * n + 1 with hN
  set Γ₀ := geom ℤ N * (P₀ : PowerSeries ℤ) with hΓ₀
  set Γ₁ := geom ℤ N * (P₁ : PowerSeries ℤ) with hΓ₁
  have hgeom : (1 - PowerSeries.X ^ N) * geom ℤ N = 1 := one_sub_mul_geom (by omega)
  have hG0 : (1 - PowerSeries.X ^ N) * Γ₀ = (P₀ : PowerSeries ℤ) := by rw [hΓ₀, ← mul_assoc, hgeom, one_mul]
  -- `Γ₁ ≡ q^{n+1} Γ₀`
  have hbz : ((2 ^ (2 * n) : ℕ) : ℤ) = 2 * 2 ^ (2 * n - 1) := by
    push_cast; rw [← pow_succ']; congr 1; omega
  have hG2 : PowerSeries.C 2 ∣ Γ₁ - PowerSeries.X ^ (n + 1) * Γ₀ := by
    obtain ⟨y, hy⟩ := h2
    rw [hbz, map_mul] at hP₀ hP₁
    refine ⟨geom ℤ N * ((1 - PowerSeries.X ^ L) * y - PowerSeries.C (2 ^ (2 * n - 1)) * w₁ +
      PowerSeries.X ^ (n + 1) * PowerSeries.C (2 ^ (2 * n - 1)) * w₀), ?_⟩
    rw [hΓ₀, hΓ₁]
    linear_combination -geom ℤ N * hP₁ + PowerSeries.X ^ (n + 1) * geom ℤ N * hP₀ + geom ℤ N * (1 - PowerSeries.X ^ L) * hy
  have hG3 : ∀ k, (2 : ℤ) ∣ PowerSeries.coeff (k + (n + 1)) Γ₁ - PowerSeries.coeff k Γ₀ := by
    intro k
    have h3 := C_two_dvd_coeff hG2 (k + (n + 1))
    rwa [map_sub, PowerSeries.coeff_X_pow_mul] at h3
  -- `Γ₀` is `N`-periodic
  set D := max (max D₀ D₁) (P₀.natDegree) with hD
  have hDa : D₀ ≤ D := (le_max_left _ _).trans (le_max_left _ _)
  have hDb : D₁ ≤ D := (le_max_right _ _).trans (le_max_left _ _)
  have hDc : P₀.natDegree ≤ D := le_max_right _ _
  have hper : ∀ i, ∀ k ≥ D, PowerSeries.coeff (k + i * N) Γ₀ = PowerSeries.coeff k Γ₀ := by
    intro i
    induction i with
    | zero => intro k _; simp
    | succ i ih =>
      intro k hk
      have h3 := congrArg (PowerSeries.coeff (k + i * N + N)) hG0
      rw [coeff_one_sub, Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), sub_eq_zero, ih k hk] at h3
      rw [← h3]; congr 1; congr 1; ring
  let g : ℕ → ℤ := fun t => if t % 2 = 0 then PowerSeries.coeff (t / 2 + L) Γ₀ else PowerSeries.coeff (t / 2 + 1 + L) Γ₁
  have hg0 : ∀ m, g (2 * m) = PowerSeries.coeff (m + L) Γ₀ := fun m => by
    simp only [g]; rw [if_pos (by omega), show 2 * m / 2 = m by omega]
  have hg1 : ∀ m, g (2 * m + 1) = PowerSeries.coeff (m + 1 + L) Γ₁ := fun m => by
    simp only [g]; rw [if_neg (by omega), show (2 * m + 1) / 2 = m by omega]
  have hnL : n ≤ L := by
    have h3 := Nat.le_of_dvd hL0 hLb
    have h4 := Nat.lt_two_pow_self (n := 2 * n)
    omega
  refine ⟨2 * L, g, 2 * (D + L), ?_, by omega, ?_, fun t ht => ?_, fun t ht => ?_, fun r s hr hs => ?_⟩
  · refine Nat.Coprime.mul_left ?_ hLc
    rw [Nat.coprime_two_left]; exact ⟨n, hN⟩
  · obtain ⟨z, hz⟩ := hLb
    exact ⟨2 * z, by rw [hz]; push_cast; ring⟩
  · rcases Nat.even_or_odd' t with ⟨m, rfl | rfl⟩
    · rw [show 2 * m + 2 * L = 2 * (m + L) by ring, hx₀, hx₀, hg0]
      exact hD₀ m (by omega)
    · rw [show 2 * m + 1 + 2 * L = 2 * (m + L) + 1 by ring, hx₁, hx₁, hg1, show m + L + 1 = m + 1 + L by ring]
      exact hD₁ (m + 1) (by omega)
  · rcases Nat.even_or_odd' t with ⟨m, rfl | rfl⟩
    · rw [show 2 * m + N = 2 * (m + n) + 1 by omega, hg0, hg1]
      have h3 := hG3 (m + L)
      rwa [show m + L + (n + 1) = m + n + 1 + L by ring] at h3
    · rw [show 2 * m + 1 + N = 2 * (m + n + 1) by omega, hg0, hg1]
      have h3 := hG3 (m + L - n)
      rw [show m + L - n + (n + 1) = m + 1 + L by omega, ← hper 1 (m + L - n) (by omega),
        show m + L - n + 1 * N = m + n + 1 + L by omega] at h3
      rw [← dvd_neg, neg_sub]; exact h3
  · -- no short relation
    have hred : ∀ z : ℤ, (Int.castRingHom (ZMod 2)) z = 0 ↔ (2 : ℤ) ∣ z := fun z => by
      have := ZMod.intCast_zmod_eq_zero_iff_dvd z 2
      simpa using this
    have hP2 : IsCoprime (P₀.map (Int.castRingHom (ZMod 2))) (Phi1 N) := by
      have hc := ((cop_one_sub ⟨n, hN⟩ (by omega) hLc).mul_left he)
      refine IsCoprime.of_isCoprime_of_dvd_left hc ⟨d, ?_⟩
      apply Polynomial.coe_injective
      have h3 := congrArg (PowerSeries.map (Int.castRingHom (ZMod 2))) hP₀
      rw [hbz] at h3
      simp only [map_mul, map_add, map_sub, map_one, map_pow, PowerSeries.map_X, PowerSeries.map_C] at h3
      rw [show (Int.castRingHom (ZMod 2)) 2 = 0 from (hred 2).2 dvd_rfl, map_zero, zero_mul, zero_mul, add_zero] at h3
      rw [Polynomial.coe_mul, Polynomial.coe_mul, one_sub_coe, ← hd, Polynomial.polynomial_map_coe, ← h3]; ring
    have hG4 : (1 - PowerSeries.X ^ N) * PowerSeries.map (Int.castRingHom (ZMod 2)) Γ₀ =
        ((P₀.map (Int.castRingHom (ZMod 2)) : (ZMod 2)[X]) : PowerSeries (ZMod 2)) := by
      rw [Polynomial.polynomial_map_coe, ← hG0]; simp
    have h3 := nondeg hP2 hG4 (e := 2) (a := n + 1) (l := 1) (Or.inr rfl) (by omega) (r := r) (by omega)
      (fun j => (s j : ZMod 2)) (D + 2 * L + n) (fun m hm => ?_)
    · intro j hj
      exact (hred _).1 (h3 j hj)
    · have h4 := hs (2 * (m - L)) (by omega)
      have h5 : (2 : ℤ) ∣ ∑ j ∈ Finset.range (r + 1), s j * PowerSeries.coeff (m + j * (n + 1)) Γ₀ := by
        have h6 : (2 : ℤ) ∣ ∑ j ∈ Finset.range (r + 1), s j *
            (g (2 * (m - L) + j) - PowerSeries.coeff (m + j * (n + 1)) Γ₀) := by
          refine Finset.dvd_sum fun j _ => Dvd.dvd.mul_left ?_ _
          rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
          · rw [show 2 * (m - L) + 2 * k = 2 * (m - L + k) by ring, hg0, show m - L + k + L = m + k by omega,
              show m + 2 * k * (n + 1) = m + k + k * N by rw [hN]; ring, hper k (m + k) (by omega), sub_self]
            exact dvd_zero _
          · have h7 := hG3 (m + k - n)
            rw [show 2 * (m - L) + (2 * k + 1) = 2 * (m - L + k) + 1 by ring, hg1,
              show m - L + k + 1 + L = m + k - n + (n + 1) by omega,
              show m + (2 * k + 1) * (n + 1) = m + k - n + (k + 1) * N by
                have h8 : m + (2 * k + 1) * (n + 1) + n = m + k + (k + 1) * N := by rw [hN]; ring
                omega, hper (k + 1) (m + k - n) (by omega)]
            exact h7
        have h7 := h4.sub h6
        rw [← Finset.sum_sub_distrib] at h7
        convert h7 using 1
        exact Finset.sum_congr rfl fun j _ => by ring
      have h8 := (hred _).2 h5
      rw [map_sum] at h8
      rw [← h8]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [PowerSeries.coeff_map, map_mul (Int.castRingHom (ZMod 2))]; rfl

end

end HT
#print axioms HT.recAt_of_pair
