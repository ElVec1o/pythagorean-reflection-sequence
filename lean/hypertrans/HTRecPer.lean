import HTLocal
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.CharP.Two

/-!
# Series with eventually periodic coefficients modulo `b`

`Per b L f`: `(1 - q^L) f` is a polynomial modulo `b`.  `Gd b N`: the ring of the series that satisfy this for some `L` prime to `N`.
`Gd.inv`: inverses of elements `≡ (1+q)^i` modulo 2, for `b = 2^M`.
`nondeg`: over `F₂`, a series `P/(1-q^N)`, `N` prime, `P` prime to `1 + q + ⋯ + q^{N-1}`, satisfies no short linear relation.
-/

namespace HT

open Polynomial

noncomputable section

/-- `(1 - q^L) f` is a polynomial modulo `b`. -/
def Per (b : ℕ) (L : ℕ) (f : PowerSeries ℤ) : Prop :=
  ∃ (p : ℤ[X]) (w : PowerSeries ℤ), (1 - PowerSeries.X ^ L) * f = (p : PowerSeries ℤ) + PowerSeries.C (b : ℤ) * w

lemma one_sub_coe {R : Type*} [CommRing R] (L : ℕ) : ((1 - X ^ L : R[X]) : PowerSeries R) = 1 - PowerSeries.X ^ L := by
  rw [Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_X, Polynomial.coe_one]

lemma one_sub_dvd' {R : Type*} [CommRing R] (L k : ℕ) : (1 - X ^ L : R[X]) ∣ 1 - X ^ (L * k) := by
  have := sub_dvd_pow_sub_pow (1 : R[X]) (X ^ L) k
  rwa [one_pow, ← pow_mul] at this

lemma Per.mul_right {b L : ℕ} {f : PowerSeries ℤ} (h : Per b L f) (k : ℕ) : Per b (L * k) f := by
  obtain ⟨p, w, h⟩ := h
  obtain ⟨S, hS⟩ := one_sub_dvd' (R := ℤ) L k
  have hS' := congrArg (fun p : ℤ[X] => (p : PowerSeries ℤ)) hS
  simp only [Polynomial.coe_mul, one_sub_coe] at hS'
  refine ⟨S * p, (S : PowerSeries ℤ) * w, ?_⟩
  rw [hS', Polynomial.coe_mul]
  linear_combination (S : PowerSeries ℤ) * h

/-- `1 - Y^b ≡ (1-Y)² z` modulo `b`. -/
lemma one_sub_pow_self {R : Type*} [CommRing R] (Y : R) (b : ℕ) : ∃ z u : R, 1 - Y ^ b = (1 - Y) ^ 2 * z + b * u := by
  have h1 : (1 - Y) * ∑ i ∈ Finset.range b, Y ^ i = 1 - Y ^ b := mul_neg_geom_sum Y b
  have h2 : (1 - Y) ∣ (b : R) - ∑ i ∈ Finset.range b, Y ^ i := by
    have : (b : R) - ∑ i ∈ Finset.range b, Y ^ i = ∑ i ∈ Finset.range b, (1 - Y ^ i) := by
      rw [Finset.sum_sub_distrib]; simp
    rw [this]
    refine Finset.dvd_sum fun i _ => ?_
    have := sub_dvd_pow_sub_pow (1 : R) Y i
    rwa [one_pow] at this
  obtain ⟨z, hz⟩ := h2
  exact ⟨-z, 1 - Y, by linear_combination -h1 - (1 - Y) * hz⟩

lemma Per.mul {b L L' : ℕ} {f f' : PowerSeries ℤ} (h : Per b L f) (h' : Per b L' f') : Per b (L * L' * b) (f * f') := by
  obtain ⟨p, w, h⟩ := h.mul_right L'
  obtain ⟨p', w', h'⟩ := h'.mul_right L
  rw [mul_comm L' L] at h'
  obtain ⟨z, u, hz⟩ := one_sub_pow_self (X ^ (L * L') : ℤ[X]) b
  have hz' := congrArg (fun p : ℤ[X] => (p : PowerSeries ℤ)) hz
  simp only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_pow, ← pow_mul, one_sub_coe] at hz'
  have hb : (((b : ℕ) : ℤ[X]) : PowerSeries ℤ) = PowerSeries.C (b : ℤ) := by
    rw [← map_natCast (Polynomial.C (R := ℤ)), Polynomial.coe_C]
  rw [hb] at hz'
  refine ⟨z * (p * p'), (z : PowerSeries ℤ) * ((p : PowerSeries ℤ) * w' + w * (p' : PowerSeries ℤ) + PowerSeries.C (b : ℤ) * w * w') +
    (u : PowerSeries ℤ) * (f * f'), ?_⟩
  rw [hz']
  simp only [Polynomial.coe_mul]
  linear_combination (z : PowerSeries ℤ) * (1 - PowerSeries.X ^ (L * L')) * f' * h +
    (z : PowerSeries ℤ) * ((p : PowerSeries ℤ) + PowerSeries.C (b : ℤ) * w) * h'

lemma Per.poly (b L : ℕ) (p : ℤ[X]) : Per b L p := ⟨(1 - X ^ L) * p, 0, by
  rw [Polynomial.coe_mul, one_sub_coe]; ring⟩

/-- Series whose coefficients modulo `b` are eventually periodic with a period prime to `N`. -/
def Gd (b N : ℕ) (hb : 0 < b) (hbN : b.Coprime N) : Subring (PowerSeries ℤ) where
  carrier := {f | ∃ L, 0 < L ∧ L.Coprime N ∧ Per b L f}
  mul_mem' := by
    rintro f f' ⟨L, h0, h1, h2⟩ ⟨L', h0', h1', h2'⟩
    exact ⟨L * L' * b, by positivity, (h1.mul_left h1').mul_left hbN, h2.mul h2'⟩
  one_mem' := ⟨1, one_pos, Nat.coprime_one_left _, by simpa using Per.poly b 1 1⟩
  add_mem' := by
    rintro f f' ⟨L, h0, h1, h2⟩ ⟨L', h0', h1', h2'⟩
    refine ⟨L * L', by positivity, h1.mul_left h1', ?_⟩
    obtain ⟨p, w, h⟩ := h2.mul_right L'
    obtain ⟨p', w', h'⟩ := h2'.mul_right L
    rw [mul_comm L' L] at h'
    exact ⟨p + p', w + w', by rw [Polynomial.coe_add]; linear_combination h + h'⟩
  zero_mem' := ⟨1, one_pos, Nat.coprime_one_left _, by simpa using Per.poly b 1 0⟩
  neg_mem' := by
    rintro f ⟨L, h0, h1, p, w, h⟩
    exact ⟨L, h0, h1, -p, -w, by rw [Polynomial.coe_neg]; linear_combination -h⟩

section Gd
variable {b N : ℕ} {hb : 0 < b} {hbN : b.Coprime N}

lemma Gd.poly (p : ℤ[X]) : (p : PowerSeries ℤ) ∈ Gd b N hb hbN := ⟨1, one_pos, Nat.coprime_one_left _, Per.poly b 1 p⟩

lemma Gd.C (a : ℤ) : PowerSeries.C a ∈ Gd b N hb hbN := by simpa using Gd.poly (hb := hb) (hbN := hbN) (Polynomial.C a)

lemma Gd.X : PowerSeries.X ∈ Gd b N hb hbN := by simpa using Gd.poly (hb := hb) (hbN := hbN) Polynomial.X

lemma Gd.geom {j : ℕ} (hj : 1 ≤ j) (hjN : j.Coprime N) : HT.geom ℤ j ∈ Gd b N hb hbN :=
  ⟨j, hj, hjN, 1, 0, by rw [one_sub_mul_geom hj, Polynomial.coe_one, mul_zero, add_zero]⟩

lemma Gd.inv {M i : ℕ} {hb : 0 < 2 ^ M} {hbN : (2 ^ M).Coprime N} (hN : Nat.Coprime 2 N) {D : PowerSeries ℤ}
    (hD : D ∈ Gd (2 ^ M) N hb hbN) (h2 : PowerSeries.C 2 ∣ D - (1 + PowerSeries.X) ^ i) :
    ∃ I ∈ Gd (2 ^ M) N hb hbN, PowerSeries.C (2 ^ M) ∣ D * I - 1 := by
  obtain ⟨y, hy⟩ := h2
  let V : PowerSeries ℤ := ((1 - PowerSeries.X) * HT.geom ℤ 2) ^ i
  have hV : V ∈ Gd (2 ^ M) N hb hbN :=
    pow_mem (mul_mem (sub_mem (one_mem _) Gd.X) (Gd.geom one_le_two hN)) i
  have hV1 : (1 + PowerSeries.X) ^ i * V = 1 := by
    rw [← mul_pow, ← mul_assoc, show (1 + PowerSeries.X) * (1 - PowerSeries.X) = (1 - PowerSeries.X ^ 2 : PowerSeries ℤ) by ring,
      one_sub_mul_geom one_le_two, one_pow]
  set z := 1 - D * V with hz
  have hz2 : z = PowerSeries.C 2 * (-y * V) := by
    rw [hz]; linear_combination -V * hy - hV1
  refine ⟨V * ∑ j ∈ Finset.range M, z ^ j, mul_mem hV (sum_mem fun j _ => pow_mem (sub_mem (one_mem _) (mul_mem hD hV)) j), ?_⟩
  have h1 : (1 - z) * ∑ j ∈ Finset.range M, z ^ j = 1 - z ^ M := mul_neg_geom_sum z M
  have h3 : D * (V * ∑ j ∈ Finset.range M, z ^ j) - 1 = -z ^ M := by
    rw [← mul_assoc, show D * V = 1 - z by rw [hz]; ring, h1]; ring
  rw [h3, hz2, mul_pow, map_pow]
  exact (dvd_neg).2 (dvd_mul_right _ _)

end Gd

/-! ### Over `F₂` -/

section Two

local notation "𝔽" => ZMod 2

/-- `1 + q + ⋯ + q^{N-1}`. -/
def Phi1 (N : ℕ) : 𝔽[X] := ∑ i ∈ Finset.range N, X ^ i

lemma Phi1_mul (N : ℕ) : (1 - X) * Phi1 N = 1 - X ^ N := mul_neg_geom_sum X N

lemma cop_one_sub_X {N : ℕ} (hN : Odd N) : IsCoprime (1 - X : 𝔽[X]) (Phi1 N) := by
  have h2 : (1 - X : 𝔽[X]) ∣ (N : 𝔽[X]) - Phi1 N := by
    have : (N : 𝔽[X]) - Phi1 N = ∑ i ∈ Finset.range N, (1 - X ^ i) := by
      rw [Finset.sum_sub_distrib, Phi1]; simp
    rw [this]
    refine Finset.dvd_sum fun i _ => ?_
    have := sub_dvd_pow_sub_pow (1 : 𝔽[X]) X i
    rwa [one_pow] at this
  obtain ⟨w, hw⟩ := h2
  have hN1 : (N : 𝔽[X]) = 1 := by
    obtain ⟨m, rfl⟩ := hN
    have h3 : (2 : 𝔽[X]) = 0 := CharTwo.two_eq_zero
    push_cast
    rw [h3, zero_mul, zero_add]
  exact ⟨w, 1, by linear_combination -hw + hN1⟩

lemma cop_one_sub {N : ℕ} (hN : Odd N) (hN1 : 1 < N) {j : ℕ} (hj : j.Coprime N) : IsCoprime (1 - X ^ j : 𝔽[X]) (Phi1 N) := by
  obtain ⟨j', -, hj'⟩ := Nat.exists_mul_mod_eq_one_of_coprime hj hN1
  have h1 : j * j' = 1 + N * (j * j' / N) := by
    have := Nat.mod_add_div (j * j') N; omega
  obtain ⟨w, hw⟩ := one_sub_dvd' (R := 𝔽) N (j * j' / N)
  have h2 : (1 - X ^ (j * j') : 𝔽[X]) = (1 - X) + (X * (1 - X) * w) * Phi1 N := by
    rw [h1, pow_add, pow_one]
    linear_combination X * hw - X * w * Phi1_mul N
  refine IsCoprime.of_isCoprime_of_dvd_left (y := 1 - X ^ (j * j')) ?_ (one_sub_dvd' j j')
  rw [h2]
  exact (cop_one_sub_X hN).add_mul_right_left _

lemma cop_X {N : ℕ} (hN : 1 ≤ N) : IsCoprime (X : 𝔽[X]) (Phi1 N) := by
  refine ⟨X ^ (N - 1), 1 - X, ?_⟩
  rw [Phi1_mul, ← pow_succ, Nat.sub_add_cancel hN]; ring

/-- No short relation.  `a` is the step of the relation; `2a ≡ 1` or `a = 1` modulo `N`. -/
theorem nondeg {N : ℕ} {P : 𝔽[X]} (hP : IsCoprime P (Phi1 N)) {Γ : PowerSeries 𝔽} (hΓ : (1 - PowerSeries.X ^ N) * Γ = (P : PowerSeries 𝔽))
    {e a l : ℕ} (he : e = 1 ∨ e = 2) (hea : e * a = 1 + N * l) {r : ℕ} (hr : r + 1 < N) (s : ℕ → 𝔽) (M : ℕ)
    (h : ∀ m ≥ M, ∑ i ∈ Finset.range (r + 1), s i * PowerSeries.coeff (m + i * a) Γ = 0) :
    ∀ i ∈ Finset.range (r + 1), s i = 0 := by
  classical
  let S : 𝔽[X] := ∑ i ∈ Finset.range (r + 1), Polynomial.C (s i) * X ^ ((r - i) * a)
  let S₀ : 𝔽[X] := ∑ i ∈ Finset.range (r + 1), Polynomial.C (s i) * X ^ (r - i)
  -- `S Γ` is a polynomial
  have hSΓ : ((PowerSeries.trunc (M + r * a) ((S : PowerSeries 𝔽) * Γ) : 𝔽[X]) : PowerSeries 𝔽) = (S : PowerSeries 𝔽) * Γ := by
    ext k
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with hk
    · rfl
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hk)
      have e1 : (S : PowerSeries 𝔽) = ∑ i ∈ Finset.range (r + 1), PowerSeries.C (s i) * PowerSeries.X ^ ((r - i) * a) := by
        have := map_sum (Polynomial.coeToPowerSeries.ringHom (R := 𝔽)) (fun i => Polynomial.C (s i) * X ^ ((r - i) * a))
          (Finset.range (r + 1))
        refine this.trans (Finset.sum_congr rfl fun i _ => ?_)
        simp
      rw [e1, Finset.sum_mul, map_sum, ← h (M + m) (by omega)]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi := Finset.mem_range.1 hi
      have h1 : r * a = (r - i) * a + i * a := by rw [← add_mul]; congr 1; omega
      rw [mul_assoc, PowerSeries.coeff_C_mul, show M + r * a + m = (M + m + i * a) + (r - i) * a by rw [h1]; ring,
        PowerSeries.coeff_X_pow_mul]
  set Z := PowerSeries.trunc (M + r * a) ((S : PowerSeries 𝔽) * Γ)
  have h1 : S * P = (1 - X ^ N) * Z := by
    apply Polynomial.coe_injective
    rw [Polynomial.coe_mul, Polynomial.coe_mul, one_sub_coe, hSΓ, ← hΓ, mul_left_comm]
  have h2 : Phi1 N ∣ S := by
    refine hP.symm.dvd_of_dvd_mul_right ?_
    rw [h1, ← Phi1_mul]
    exact ⟨(1 - X) * Z, by ring⟩
  -- expand
  have h3 : Phi1 N ∣ Polynomial.expand 𝔽 e S := by
    have h4 := _root_.map_dvd (Polynomial.expand 𝔽 e) h2
    refine dvd_trans ?_ h4
    rcases he with rfl | rfl
    · rw [Polynomial.expand_one]
    · rw [ZMod.expand_card]; exact dvd_pow_self _ two_ne_zero
  have h4 : Phi1 N ∣ S₀ := by
    have h5 : Polynomial.expand 𝔽 e S - S₀ = ∑ i ∈ Finset.range (r + 1),
        -(Polynomial.C (s i) * X ^ (r - i) * (1 - X ^ (N * (l * (r - i))))) := by
      simp only [S, S₀]
      rw [map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, Polynomial.expand_C, Polynomial.expand_X, ← pow_mul,
        show e * ((r - i) * a) = (r - i) + N * (l * (r - i)) by
          rw [show e * ((r - i) * a) = (e * a) * (r - i) by ring, hea]; ring, pow_add]
      ring
    have h6 : Phi1 N ∣ Polynomial.expand 𝔽 e S - S₀ := by
      rw [h5]
      refine Finset.dvd_sum fun i _ => (dvd_neg).2 (Dvd.dvd.mul_left ?_ _)
      exact (Dvd.intro_left _ (Phi1_mul N)).trans (one_sub_dvd' _ _)
    have := h3.sub h6
    rwa [sub_sub_cancel] at this
  have h5 : (1 - X) * S₀ = 0 := by
    have h6 : (X ^ N - Polynomial.C 1 : 𝔽[X]) ∣ (1 - X) * S₀ := by
      have h7 := mul_dvd_mul_left (1 - X : 𝔽[X]) h4
      rw [Phi1_mul] at h7
      rw [← neg_dvd] at h7
      simpa using h7
    refine Polynomial.eq_zero_of_dvd_of_natDegree_lt h6 ?_
    rw [Polynomial.natDegree_X_pow_sub_C]
    have h8 : S₀.natDegree ≤ r := Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)
    have h9 : (1 - X : 𝔽[X]).natDegree ≤ 1 := by compute_degree
    have := Polynomial.natDegree_mul_le (p := (1 - X : 𝔽[X])) (q := S₀)
    omega
  have h6 : S₀ = 0 := by
    refine (mul_eq_zero.1 h5).resolve_left fun h0 => ?_
    have := congrArg (Polynomial.eval 0) h0
    simp at this
  intro i hi
  have hi' := Finset.mem_range.1 hi
  have h7 := congrArg (Polynomial.coeff · (r - i)) h6
  simp only [S₀, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_zero] at h7
  rw [Finset.sum_eq_single i] at h7
  · simpa using h7
  · intro j hj hji
    have := Finset.mem_range.1 hj
    rw [if_neg (by omega), mul_zero]
  · exact fun h => absurd hi h

end Two

end

end HT
#print axioms HT.Gd.inv
#print axioms HT.nondeg
