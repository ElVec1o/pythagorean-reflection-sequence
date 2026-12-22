import HTExp
import HTQinv

/-!
# The Riccati series `ρ` at a root of unity (Lemma 5.7, `lem:rhopoles`)

Normalisation: `f(z) = ∑ τ_n z^n` with `τ_n = q^n τ'_n`, and `ρ(z) = f(qz)/f(z) = ∑ q^j ρ'_j z^j`.  So
`τ'_n = (-1)^n (1-q)^{n+1} q^{n(n-1)/2} / ((q;q)_n (q;q)_{n+1})`, and with `F(z) = ∑ τ'_n z^n = f(z/q)` one has
`R(z) = ∑ ρ'_j z^j = F(qz)/F(z)`.
-/

namespace HT

open Polynomial LaurentSeries Filter

noncomputable section

set_option linter.unusedSimpArgs false

section Defs
variable (R : Type*) [CommRing R]

local notation "q" => (PowerSeries.X : PowerSeries R)

/-- `τ'_n`. -/
def tau (n : ℕ) : PowerSeries R :=
  (-1) ^ n * (1 - q) ^ (n + 1) * q ^ (n * (n - 1) / 2) * (qinv R n * qinv R (n + 1))

/-- `F(z) = ∑ τ'_n z^n`. -/
def Fz : PowerSeries (PowerSeries R) := PowerSeries.mk (tau R)

/-- `R(z) = F(qz)/F(z)`. -/
def Rz : PowerSeries (PowerSeries R) :=
  PowerSeries.rescale q (Fz R) * PowerSeries.invOfUnit (Fz R) 1

/-- `ρ'_j`. -/
def rp (j : ℕ) : PowerSeries R := PowerSeries.coeff j (Rz R)

lemma tau_zero : tau R 0 = 1 := by
  have := one_sub_mul_geom (R := R) (le_refl 1)
  simpa [tau, qinv] using this

lemma tau_succ (n : ℕ) : tau R (n + 1) * ((1 - q ^ (n + 1)) * (1 - q ^ (n + 2))) =
    -((1 - q) * q ^ n) * tau R n := by
  have h1 := qinv_succ (R := R) n
  have h2 := qinv_succ (R := R) (n + 1)
  have h3 : (n + 1) * (n + 1 - 1) / 2 = n * (n - 1) / 2 + n := by
    have := Finset.sum_range_id_mul_two n
    have h2 := Finset.sum_range_id_mul_two (n + 1)
    rw [Finset.sum_range_succ] at h2
    omega
  unfold tau
  rw [h3, pow_add q]
  calc _ = (-1) ^ (n + 1) * (1 - q) ^ (n + 1 + 1) * (q ^ (n * (n - 1) / 2) * q ^ n) *
        (((1 - q ^ (n + 1)) * qinv R (n + 1)) * ((1 - q ^ (n + 1 + 1)) * qinv R (n + 1 + 1))) := by ring
    _ = _ := by rw [h1, h2]; ring

/-- The `q`-difference equation (5.5): `F(z) + q F(q²z) = (1 + q - (1-q) z) F(qz)`. -/
lemma Fz_eq : Fz R + PowerSeries.C q * PowerSeries.rescale (q ^ 2) (Fz R) =
    (PowerSeries.C (1 + q) - PowerSeries.C (1 - q) * PowerSeries.X) * PowerSeries.rescale q (Fz R) := by
  ext1 n
  rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, sub_mul, map_sub,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, mul_assoc, PowerSeries.coeff_C_mul]
  rcases n with _ | n
  · simp [Fz]; ring
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_rescale, Fz, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk]
    linear_combination tau_succ R n

lemma Rz_mul_Fz : Rz R * Fz R = PowerSeries.rescale q (Fz R) := by
  rw [Rz, mul_assoc, mul_comm (PowerSeries.invOfUnit _ _), PowerSeries.mul_invOfUnit, mul_one]
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Fz, PowerSeries.coeff_mk, tau_zero]; rfl

/-- `K(z) = 1 + q - (1-q) z - q R(qz)`. -/
def Kz : PowerSeries (PowerSeries R) := PowerSeries.C (1 + q) - PowerSeries.C (1 - q) * PowerSeries.X -
  PowerSeries.C q * PowerSeries.rescale q (Rz R)

/-- The Riccati equation (5.6): `R(z) K(z) = 1`. -/
lemma Rz_mul_Kz : Rz R * Kz R = 1 := by
  have hF : IsUnit (Fz R) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Fz,
      PowerSeries.coeff_mk, tau_zero]
    exact isUnit_one
  apply hF.mul_left_injective
  have h1 := Rz_mul_Fz R
  have h2 : PowerSeries.rescale q (Rz R) * PowerSeries.rescale q (Fz R) =
      PowerSeries.rescale (q ^ 2) (Fz R) := by
    rw [← map_mul, h1, PowerSeries.rescale_rescale, sq]
  have h3 := Fz_eq R
  simp only [Kz]
  linear_combination (PowerSeries.C (1 + q) - PowerSeries.C (1 - q) * PowerSeries.X -
    PowerSeries.C q * PowerSeries.rescale q (Rz R)) * h1 - h3 - PowerSeries.C q * h2

lemma rp_zero : rp R 0 = 1 := by
  have := congrArg (PowerSeries.coeff 0) (Rz_mul_Fz R)
  simpa [Fz, tau_zero, PowerSeries.coeff_mul, rp] using this

lemma rp_ricc (j : ℕ) : ∑ p ∈ Finset.antidiagonal j, rp R p.1 * PowerSeries.coeff p.2 (Kz R) =
    if j = 0 then 1 else 0 := by
  have := congrArg (PowerSeries.coeff j) (Rz_mul_Kz R)
  rwa [PowerSeries.coeff_mul, PowerSeries.coeff_one] at this

lemma Kz_coeff (i : ℕ) : PowerSeries.coeff i (Kz R) =
    PowerSeries.coeff i (PowerSeries.C (1 + q) - PowerSeries.C (1 - q) * PowerSeries.X) -
      q * (q ^ i * rp R i) := by
  rw [Kz, map_sub]
  congr 1
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, rp]

/-- The recursion (5.7). -/
lemma rp_rec (j : ℕ) : (1 - q ^ (j + 2)) * rp R (j + 1) = (1 - q) * rp R j +
    ∑ i ∈ Finset.range j, q ^ (j - i + 1) * (rp R (i + 1) * rp R (j - i)) := by
  have h := rp_ricc R (j + 1)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun a b => rp R a * PowerSeries.coeff b (Kz R),
    Finset.sum_range_succ', Finset.sum_range_succ, if_neg (Nat.succ_ne_zero j), rp_zero] at h
  have h1 : ∑ i ∈ Finset.range j, rp R (i + 1) * PowerSeries.coeff (j + 1 - (i + 1)) (Kz R) =
      -((1 - q) * rp R j * if j = 0 then 0 else 1) -
        ∑ i ∈ Finset.range j, q ^ (j - i + 1) * (rp R (i + 1) * rp R (j - i)) := by
    rcases j with _ | j
    · simp
    · rw [if_neg (Nat.succ_ne_zero j), Finset.sum_range_succ, Finset.sum_range_succ _ j]
      have h2 : ∀ i ∈ Finset.range j, rp R (i + 1) * PowerSeries.coeff (j + 1 + 1 - (i + 1)) (Kz R) =
          -(q ^ (j + 1 - i + 1) * (rp R (i + 1) * rp R (j + 1 - i))) := by
        intro i hi
        have := Finset.mem_range.1 hi
        rw [Kz_coeff, show j + 1 + 1 - (i + 1) = (j - i - 1) + 1 + 1 by omega,
          show j + 1 - i = (j - i - 1) + 1 + 1 by omega]
        simp [PowerSeries.coeff_X, PowerSeries.coeff_C]
        ring
      rw [Finset.sum_congr rfl h2, Finset.sum_neg_distrib, show j + 1 + 1 - (j + 1) = 1 by omega,
        show j + 1 - j = 1 by omega, Kz_coeff]
      simp [PowerSeries.coeff_X, PowerSeries.coeff_C]
      ring
  rw [h1, Kz_coeff, Kz_coeff, Nat.sub_self, Nat.sub_zero, rp_zero] at h
  rcases j with _ | j
  · simp [PowerSeries.coeff_X, PowerSeries.coeff_C, rp_zero] at h ⊢
    linear_combination h
  · simp [PowerSeries.coeff_X, PowerSeries.coeff_C] at h ⊢
    linear_combination h

lemma map_tau {S : Type*} [CommRing S] (i : R →+* S) (n : ℕ) :
    PowerSeries.map i (tau R n) = tau S n := by
  simp [tau, map_qinv]

lemma map_rp {S : Type*} [CommRing S] (i : R →+* S) (j : ℕ) :
    PowerSeries.map i (rp R j) = rp S j := by
  have key : PowerSeries.map (PowerSeries.map i) (Rz R) = Rz S := by
    have hF : PowerSeries.map (PowerSeries.map i) (Fz R) = Fz S := by
      ext1 n; simp [Fz, map_tau]
    have hFu : IsUnit (Fz S) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Fz,
        PowerSeries.coeff_mk, tau_zero]
      exact isUnit_one
    apply hFu.mul_left_injective
    have h1 := congrArg (PowerSeries.map (PowerSeries.map i)) (Rz_mul_Fz R)
    beta_reduce
    rw [Rz_mul_Fz, ← hF, ← map_mul, h1]
    ext1 n
    simp [PowerSeries.coeff_rescale]
  rw [rp, rp, ← key, PowerSeries.coeff_map]

end Defs

end

end HT

#print axioms HT.rp_rec
#print axioms HT.map_rp
