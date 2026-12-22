import HTUN1
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.NumberTheory.Divisors

/-!
# HTUN2: the series `S, C, G, H, X` and the two identities (I1), (I2)

Power series over a commutative ring `R`, given by their coefficients over divisors, so no convergence
is needed.  `us R m = q^m/(1-q^m)`.  `Dq = q d/dq`.
-/

namespace HT.UN

open PowerSeries Finset

noncomputable section

variable {R : Type*} [CommRing R]

/-- `q^m/(1-q^m) = ∑_{n≥1} q^{mn}` -/
def us (R : Type*) [CommRing R] (m : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n => if m ∈ n.divisors then 1 else 0

/-- `q d/dq` -/
def Dq (f : R⟦X⟧) : R⟦X⟧ := X * derivative R f

/-- `∑_{k,n≥1} f k n q^{kn}` -/
def dsum (f : ℕ → ℕ → R) : R⟦X⟧ := PowerSeries.mk fun N => ∑ k ∈ N.divisors, f k (N / k)

def Par.map {S : Type*} [CommRing S] (f : R →+* S) (p : Par R) : Par S where
  a := f p.a
  b := f p.b
  c0 := f p.c0
  c1 := f p.c1
  hab := by rw [← map_mul, p.hab, map_one]
  h0 := by
    have := congrArg f p.h0
    simpa only [map_mul, map_sub, map_add, map_one, map_ofNat] using this
  h1 := by
    have := congrArg f p.h1
    simpa only [map_mul, map_sub, map_add, map_one, map_ofNat, map_pow] using this

@[simp] theorem Par.map_e {S : Type*} [CommRing S] (f : R →+* S) (p : Par R) (k : ℕ) :
    (p.map f).e k = f (p.e k) := by simp [Par.e, Par.map]

@[simp] theorem Par.map_o {S : Type*} [CommRing S] (f : R →+* S) (p : Par R) (k : ℕ) :
    (p.map f).o k = f (p.o k) := by simp [Par.o, Par.map]

@[simp] theorem Par.map_c0 {S : Type*} [CommRing S] (f : R →+* S) (p : Par R) :
    (p.map f).c0 = f p.c0 := rfl

@[simp] theorem Par.map_c1 {S : Type*} [CommRing S] (f : R →+* S) (p : Par R) :
    (p.map f).c1 = f p.c1 := rfl

def Ss (p : Par R) : R⟦X⟧ := C p.c0 + dsum fun k _ => p.o k
def Cs (p : Par R) : R⟦X⟧ := C p.c1 + dsum fun k _ => (k : R) * p.e k
def Gs (R : Type*) [CommRing R] : R⟦X⟧ := dsum fun k _ => (k : R)
def Xs (p : Par R) : R⟦X⟧ := dsum fun k n => (n : R) * p.e k
def Hs (R : Type*) [CommRing R] : R⟦X⟧ := Dq (Gs R)

/-! ### `Dq` -/

theorem coeff_Dq (f : R⟦X⟧) (N : ℕ) : coeff N (Dq f) = (N : R) * coeff N f := by
  rcases N with _ | n
  · simp [Dq]
  · simp [Dq, coeff_succ_X_mul, coeff_derivative]; ring

theorem Dq_add (f g : R⟦X⟧) : Dq (f + g) = Dq f + Dq g := by simp [Dq, mul_add]
theorem Dq_sub (f g : R⟦X⟧) : Dq (f - g) = Dq f - Dq g := by simp [Dq, mul_sub]
theorem Dq_mul (f g : R⟦X⟧) : Dq (f * g) = Dq f * g + f * Dq g := by
  simp only [Dq, Derivation.leibniz, smul_eq_mul]; ring
theorem Dq_one : Dq (1 : R⟦X⟧) = 0 := by simp [Dq]
theorem Dq_C (r : R) : Dq (C r : R⟦X⟧) = 0 := by simp [Dq]

theorem Dq_X_pow (m : ℕ) : Dq (X ^ m : R⟦X⟧) = (m : R⟦X⟧) * X ^ m := by
  ext N
  rw [coeff_Dq, coeff_X_pow]
  have : ((m : R⟦X⟧) * X ^ m) = C (m : R) * X ^ m := by simp
  rw [this, coeff_C_mul, coeff_X_pow]
  by_cases h : N = m <;> simp [h]

/-! ### `us` -/

theorem coeff_us (m N : ℕ) : coeff N (us R m) = if m ∈ N.divisors then 1 else 0 := by
  simp [us, coeff_mk]

theorem one_sub_mul_us {m : ℕ} (hm : 1 ≤ m) : (1 - X ^ m) * us R m = X ^ m := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul', coeff_X_pow, coeff_us]
  simp only [Nat.mem_divisors]
  by_cases h1 : m ≤ n
  · rw [if_pos h1, coeff_us]
    by_cases h2 : n = m
    · subst h2
      simp [show n ≠ 0 by omega]
    · have h3 : m ∣ n - m ↔ m ∣ n := by
        constructor
        · intro h
          have := (Nat.dvd_add_right h).2 (dvd_refl m)
          rwa [Nat.sub_add_cancel h1] at this
        · exact fun h => Nat.dvd_sub h (dvd_refl m)
      rw [if_neg h2]
      simp only [Nat.mem_divisors, h3, show n - m ≠ 0 by omega, show n ≠ 0 by omega, ne_eq,
        not_false_eq_true, and_true, sub_self]
  · rw [if_neg h1, sub_zero, if_neg (show ¬ n = m by omega), if_neg]
    rintro ⟨h2, h3⟩
    exact h1 (Nat.le_of_dvd (by omega) h2)

theorem isUnit_one_sub {m : ℕ} (hm : 1 ≤ m) : IsUnit (1 - X ^ m : R⟦X⟧) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  simp [show m ≠ 0 by omega]

theorem us_dvd {m : ℕ} (hm : 1 ≤ m) : (X ^ m : R⟦X⟧) ∣ us R m := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro n hn
  rw [coeff_us, if_neg]
  intro h
  rw [Nat.mem_divisors] at h
  exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero h.2) h.1) (by omega)

theorem us_rel : Rel (us R) := by
  intro m n hm hn
  have ha := one_sub_mul_us (R := R) hm
  have hb := one_sub_mul_us (R := R) hn
  have hc := one_sub_mul_us (R := R) (show 1 ≤ m + n by omega)
  rw [pow_add] at hc
  have hU : IsUnit ((1 - X ^ m) * (1 - X ^ n) * (1 - X ^ (m + n)) : R⟦X⟧) :=
    ((isUnit_one_sub hm).mul (isUnit_one_sub hn)).mul (isUnit_one_sub (by omega))
  refine (hU.mul_right_inj).1 ?_
  rw [pow_add] at hU ⊢
  linear_combination ((1 - X ^ m * X ^ n) * (1 - X ^ n) * us R n - X ^ m * X ^ n * (1 - X ^ n)) * ha
    + ((1 - X ^ m * X ^ n) * X ^ m - X ^ m * X ^ n * (1 - X ^ m)) * hb
    - ((1 - X ^ m) * (1 - X ^ n) + (1 - X ^ m) * (1 - X ^ n) * us R m
      + (1 - X ^ m) * (1 - X ^ n) * us R n) * hc

theorem Dq_us {m : ℕ} (hm : 1 ≤ m) : Dq (us R m) = C (m : R) * (us R m + us R m ^ 2) := by
  have hu := one_sub_mul_us (R := R) hm
  have E := congrArg Dq hu
  rw [Dq_mul, Dq_sub, Dq_one, Dq_X_pow] at E
  have hU := isUnit_one_sub (R := R) hm
  refine (hU.mul_right_inj).1 ?_
  have hc : (C (m : R) : R⟦X⟧) = (m : R⟦X⟧) := by simp
  rw [hc]
  linear_combination E + (-((m : R⟦X⟧) * us R m) - m) * hu

theorem coeff_us_sq [IsDomain R] [CharZero R] {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    coeff N (us R m + us R m ^ 2) = if m ∈ N.divisors then ((N / m : ℕ) : R) else 0 := by
  have h := congrArg (coeff N) (Dq_us (R := R) hm)
  rw [coeff_Dq, coeff_C_mul, coeff_us] at h
  have hm0 : (m : R) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  by_cases hd : m ∈ N.divisors
  · rw [if_pos hd]
    rw [if_pos hd, mul_one] at h
    obtain ⟨c, hc⟩ := (Nat.mem_divisors.1 hd).1
    have hc' : N / m = c := by rw [hc]; exact Nat.mul_div_cancel_left c (by omega)
    rw [hc'] 
    apply mul_left_cancel₀ hm0
    rw [← h, hc]; push_cast; ring
  · rw [if_neg hd]
    rw [if_neg hd, mul_zero] at h
    exact (mul_eq_zero.1 h.symm).resolve_left hm0

/-! ### Truncation -/

theorem eq_of_X_pow_dvd' {f g : R⟦X⟧} (h : ∀ L, (X ^ (L + 1) : R⟦X⟧) ∣ f - g) : f = g := by
  ext n
  have := (PowerSeries.X_pow_dvd_iff.1 (h n)) n (Nat.lt_succ_self n)
  rwa [map_sub, sub_eq_zero] at this

theorem divisors_sub_Icc {n M : ℕ} (hn : n < M + 1) : n.divisors ⊆ Icc 1 M := by
  intro k hk
  rw [Nat.mem_divisors] at hk
  rw [Finset.mem_Icc]
  exact ⟨Nat.pos_of_dvd_of_pos hk.1 (Nat.pos_of_ne_zero hk.2),
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hk.2) hk.1).trans (by omega)⟩

theorem dsum_trunc (g : ℕ → R) (M : ℕ) :
    (X ^ (M + 1) : R⟦X⟧) ∣ (dsum fun k _ => g k) - ∑ k ∈ Icc 1 M, us R k * C (g k) := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro n hn
  rw [map_sub, map_sum, dsum, coeff_mk]
  simp only [coeff_mul_C, coeff_us, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (divisors_sub_Icc hn), sub_self]

theorem dsum_trunc3 [IsDomain R] [CharZero R] (g : ℕ → R) (M : ℕ) :
    (X ^ (M + 1) : R⟦X⟧) ∣ (dsum fun k n => (n : R) * g k)
      - ∑ k ∈ Icc 1 M, (us R k + us R k ^ 2) * C (g k) := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro n hn
  rw [map_sub, map_sum, dsum, coeff_mk]
  have : ∀ k ∈ Icc 1 M, coeff n ((us R k + us R k ^ 2) * C (g k))
      = if k ∈ n.divisors then ((n / k : ℕ) : R) * g k else 0 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [coeff_mul_C, coeff_us_sq (by omega)]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl this, Finset.sum_ite_mem, Finset.inter_eq_right.2 (divisors_sub_Icc hn),
    sub_self]

theorem corner_dvd (w : ℕ → ℕ → R⟦X⟧) (M : ℕ) :
    (X ^ (M + 1) : R⟦X⟧) ∣ corner (fun m n => us R m * us R n * w m n) M := by
  unfold corner
  refine Finset.dvd_sum fun m hm => Finset.dvd_sum fun n hn => ?_
  rw [Finset.mem_Icc] at hm hn
  split_ifs with h
  · have h1 : (X ^ (m + n) : R⟦X⟧) ∣ us R m * us R n := by
      rw [pow_add]; exact mul_dvd_mul (us_dvd hm.1) (us_dvd hn.1)
    exact ((pow_dvd_pow X (by omega : M + 1 ≤ m + n)).trans h1).mul_right _
  · exact dvd_zero _

theorem Gs_eq : Gs R = dsum fun _ n => (n : R) * 1 := by
  ext N
  simp only [Gs, dsum, coeff_mk, mul_one]
  exact (Nat.sum_div_divisors N (fun k => (k : R))).symm

theorem Hs_eq [IsDomain R] [CharZero R] : Hs R = dsum fun k n => (n : R) * (k : R) ^ 2 := by
  ext N
  rw [Hs, coeff_Dq, Gs, dsum, dsum, coeff_mk, coeff_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨c, hc⟩ := (Nat.mem_divisors.1 hk).1
  have hk0 : 0 < k := Nat.pos_of_mem_divisors hk
  have : N / k = c := by rw [hc]; exact Nat.mul_div_cancel_left c hk0
  rw [this, hc]; push_cast; ring

/-! ### I1 -/

theorem I1 [IsDomain R] [CharZero R] (p : Par R) :
    Ss p ^ 2 = C (p.c0 ^ 2) + (Cs p - C p.c1) - 2 * Xs p - 2 * Gs R := by
  refine eq_of_X_pow_dvd' fun L => ?_
  have hF := F1 (p.map (C : R →+* R⟦X⟧)) (us_rel (R := R)) L
  simp only [Par.map_e, Par.map_o, Par.map_c0] at hF
  have t1 := dsum_trunc (fun k => p.o k) L
  have t2 := dsum_trunc (fun k => (k : R) * p.e k) L
  have t3 := dsum_trunc3 (fun k => p.e k) L
  have t4 := dsum_trunc3 (fun _ => (1 : R)) L
  have t5 := corner_dvd (fun m n => (C (p.e (m + n)) + 2 * C (p.e m) : R⟦X⟧)) L
  obtain ⟨q1, hq1⟩ := t1
  obtain ⟨q2, hq2⟩ := t2
  obtain ⟨q3, hq3⟩ := t3
  obtain ⟨q4, hq4⟩ := t4
  obtain ⟨q5, hq5⟩ := t5
  have hc2 : ∀ k : ℕ, us R k * C ((k : R) * p.e k) = (k : R⟦X⟧) * us R k * C (p.e k) := by
    intro k; rw [map_mul, map_natCast]; ring
  simp only [hc2, map_one, mul_one] at hq2 hq4
  rw [Gs_eq]
  refine ⟨q1 * (Ss p + (C p.c0 + ∑ m ∈ Icc 1 L, us R m * C (p.o m))) + q5 - q2 + 2 * q3 + 2 * q4, ?_⟩
  simp only [Ss, Cs, Xs, mul_one] at *
  rw [map_pow]
  linear_combination hF + (C p.c0 + dsum (fun k _ => p.o k) + (C p.c0 + ∑ m ∈ Icc 1 L, us R m * C (p.o m))) * hq1
    + hq5 - hq2 + 2 * hq3 + 2 * hq4

/-! ### I2 -/

theorem I2' [IsDomain R] [CharZero R] (p : Par R) :
    6 * Cs p ^ 2 = 6 * C (p.c1 ^ 2) + 12 * Hs R + 24 * Gs R * Cs p
      + dsum (fun k _ => ((k : R) ^ 3 - k) * p.e k) := by
  refine eq_of_X_pow_dvd' fun L => ?_
  have hF := F2 (p.map (C : R →+* R⟦X⟧)) (us_rel (R := R)) L
  simp only [Par.map_e, Par.map_c1] at hF
  obtain ⟨q1, hq1⟩ := dsum_trunc (fun k => (k : R)) L
  obtain ⟨q2, hq2⟩ := dsum_trunc (fun k => (k : R) * p.e k) L
  obtain ⟨q3, hq3⟩ := dsum_trunc3 (fun k => (k : R) ^ 2) L
  obtain ⟨q4, hq4⟩ := dsum_trunc (fun k => ((k : R) ^ 3 - k) * p.e k) L
  obtain ⟨q5, hq5⟩ := corner_dvd (R := R) (fun m n => ((m : R⟦X⟧) * n * C (p.e (m + n))
    - 2 * n * ((m : R⟦X⟧) + n) * C (p.e m))) L
  have e1 : ∀ k : ℕ, us R k * C (k : R) = (k : R⟦X⟧) * us R k := by
    intro k; rw [map_natCast]; ring
  have e2 : ∀ k : ℕ, us R k * C ((k : R) * p.e k) = (k : R⟦X⟧) * us R k * C (p.e k) := by
    intro k; rw [map_mul, map_natCast]; ring
  have e3 : ∀ k : ℕ, (us R k + us R k ^ 2) * C ((k : R) ^ 2)
      = (k : R⟦X⟧) ^ 2 * (us R k + us R k ^ 2) := by
    intro k; rw [map_pow, map_natCast]; ring
  have e4 : ∀ k : ℕ, us R k * C (((k : R) ^ 3 - k) * p.e k)
      = ((k : R⟦X⟧) ^ 3 - k) * us R k * C (p.e k) := by
    intro k; rw [map_mul, map_sub, map_pow, map_natCast]; ring
  simp only [e1, e2, e3, e4] at hq1 hq2 hq3 hq4
  have hsplit : ∑ k ∈ Icc 1 L, ((k : R⟦X⟧) ^ 3 - k + 24 * k
        * ∑ m ∈ Icc 1 L, (m : R⟦X⟧) * us R m) * us R k * C (p.e k)
      = ∑ k ∈ Icc 1 L, ((k : R⟦X⟧) ^ 3 - k) * us R k * C (p.e k)
        + 24 * (∑ m ∈ Icc 1 L, (m : R⟦X⟧) * us R m)
          * ∑ k ∈ Icc 1 L, (k : R⟦X⟧) * us R k * C (p.e k) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hsplit] at hF
  have hH : Hs R = dsum fun k n => (n : R) * (k : R) ^ 2 := Hs_eq
  have hGq : Gs R = ∑ m ∈ Icc 1 L, (m : R⟦X⟧) * us R m + X ^ (L + 1) * q1 := by
    simp only [Gs]; linear_combination hq1
  have hCq : Cs p = C p.c1 + ∑ m ∈ Icc 1 L, (m : R⟦X⟧) * us R m * C (p.e m) + X ^ (L + 1) * q2 := by
    simp only [Cs]; linear_combination hq2
  have hHq : Hs R = ∑ m ∈ Icc 1 L, (m : R⟦X⟧) ^ 2 * (us R m + us R m ^ 2) + X ^ (L + 1) * q3 := by
    rw [hH]; linear_combination hq3
  have hKq : (dsum fun k _ => ((k : R) ^ 3 - k) * p.e k)
      = ∑ k ∈ Icc 1 L, ((k : R⟦X⟧) ^ 3 - k) * us R k * C (p.e k) + X ^ (L + 1) * q4 := by
    linear_combination hq4
  refine ⟨6 * q5 + 12 * (C p.c1 + ∑ m ∈ Icc 1 L, (m : R⟦X⟧) * us R m * C (p.e m)) * q2
    + 6 * X ^ (L + 1) * q2 ^ 2 - 12 * q3
    - 24 * q1 * (C p.c1 + ∑ m ∈ Icc 1 L, (m : R⟦X⟧) * us R m * C (p.e m) + X ^ (L + 1) * q2)
    - 24 * (∑ m ∈ Icc 1 L, (m : R⟦X⟧) * us R m) * q2 - q4, ?_⟩
  rw [hCq, hGq, hHq, hKq, map_pow]
  linear_combination hF + 6 * hq5

end

end HT.UN
