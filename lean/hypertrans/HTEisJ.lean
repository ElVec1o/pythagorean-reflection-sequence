import HTUN4
import Mathlib.RingTheory.Localization.FractionRing

/-!
# HTEisJ: the identities (I1), (I2') of HTUN2 without denominators

`I1`, `I2'` hold for a parameter `a` with `c0 = (1+a)/(2(1-a))`, `c1 = a/(1-a)^2`; they have a pole at `a = 1`.
Here `R` is any domain of characteristic `0`, `a b = 1`, `a ≠ 1`, and `x, β, κ ∈ R` are multipliers that clear the pole:
`β (a - 1) = x (1 + a)`, `κ (a - 1)^2 = x^2 a`.  Then (J1), (J2) hold in `R⟦q⟧`.  The proof passes to the fraction field.

Used with `R = ℚ⟦t⟧`, `a = e^t`, `x = t` (HTEisT): there `a - 1` is not a unit, so `Par R` does not exist.
-/

namespace HT.UN

open PowerSeries Finset

noncomputable section

/-- the parameter of a field element `a ≠ 1` with inverse `b` -/
def parL {L : Type*} [Field L] [CharZero L] (a b : L) (hab : a * b = 1) (ha : 1 - a ≠ 0) : Par L where
  a := a
  b := b
  c0 := (1 + a) / (2 * (1 - a))
  c1 := a / (1 - a) ^ 2
  hab := hab
  h0 := by field_simp
  h1 := by field_simp

variable {R : Type*} [CommRing R]

/-- `∑ (a^k - b^k) q^{kn}` -/
def So (a b : R) : R⟦X⟧ := dsum fun k _ => a ^ k - b ^ k
/-- `∑ k (a^k + b^k) q^{kn}` -/
def Ce (a b : R) : R⟦X⟧ := dsum fun k _ => (k : R) * (a ^ k + b ^ k)
/-- `∑ n (a^k + b^k) q^{kn}` -/
def Xe (a b : R) : R⟦X⟧ := dsum fun k n => (n : R) * (a ^ k + b ^ k)
/-- `∑ (k^3 - k) (a^k + b^k) q^{kn}` -/
def Le (a b : R) : R⟦X⟧ := dsum fun k _ => ((k : R) ^ 3 - k) * (a ^ k + b ^ k)

theorem map_injective' {S : Type*} [CommRing S] {ι : R →+* S} (hι : Function.Injective ι) :
    Function.Injective (PowerSeries.map ι) := by
  intro f g h
  ext n
  have := congrArg (coeff n) h
  rw [coeff_map, coeff_map] at this
  exact hι this

variable [IsDomain R] [CharZero R]

/-- **(J1)**: `x S² - β S = x (C - 2 X - 2 G)` -/
theorem J1 {a b x β : R} (hab : a * b = 1) (ha : a ≠ 1) (hβ : β * (a - 1) = x * (1 + a)) :
    C x * So a b ^ 2 - C β * So a b = C x * (Ce a b - 2 * Xe a b - 2 * Gs R) := by
  let L := FractionRing R
  let ι : R →+* L := algebraMap R L
  have hι : Function.Injective ι := IsFractionRing.injective R L
  haveI : CharZero L := charZero_of_injective_algebraMap hι
  have hne : 1 - ι a ≠ 0 := by
    intro h
    exact ha (hι (by rw [map_one]; exact (sub_eq_zero.1 h).symm))
  have hab' : ι a * ι b = 1 := by rw [← map_mul, hab, map_one]
  set p : Par L := parL (ι a) (ι b) hab' hne with hp
  have hβ' : ι β * (ι a - 1) = ι x * (1 + ι a) := by
    have := congrArg ι hβ
    simpa only [map_mul, map_sub, map_add, map_one] using this
  have e0 : 2 * (ι x * p.c0) = -ι β := by
    refine mul_right_cancel₀ hne ?_
    have h0 := p.h0
    have : 2 * (ι x * p.c0) * (1 - ι a) = ι x * (2 * p.c0 * (1 - p.a)) := by
      rw [show p.a = ι a from rfl]; ring
    rw [this, h0, show p.a = ι a from rfl]
    linear_combination -hβ'
  have e0C : 2 * (C (ι x) * C p.c0) = -C (ι β) := by
    have := congrArg (C (R := L)) e0
    rw [map_mul, map_ofNat, map_mul, map_neg] at this
    exact this
  have hS : Ss p = C p.c0 + PowerSeries.map ι (So a b) := by
    simp only [Ss, So, map_dsum, map_sub, map_pow]
    rfl
  have hC : Cs p = C p.c1 + PowerSeries.map ι (Ce a b) := by
    simp only [Cs, Ce, map_dsum, map_mul, map_add, map_pow, map_natCast]
    rfl
  have hX : Xs p = PowerSeries.map ι (Xe a b) := by
    simp only [Xs, Xe, map_dsum, map_mul, map_add, map_pow, map_natCast]
    rfl
  have hI := I1 p
  rw [hS, hC, hX, map_pow] at hI
  apply map_injective' hι
  simp only [map_sub, map_mul, map_pow, PowerSeries.map_C, map_ofNat, map_Gs]
  linear_combination C (ι x) * hI - PowerSeries.map ι (So a b) * e0C

/-- **(J2)** -/
theorem J2 {a b x κ : R} (hab : a * b = 1) (ha : a ≠ 1) (hκ : κ * (a - 1) ^ 2 = x ^ 2 * a) :
    12 * C κ * Ce a b + 6 * C (x ^ 2) * Ce a b ^ 2
      = 12 * C (x ^ 2) * Hs R + 24 * C κ * Gs R + 24 * C (x ^ 2) * Gs R * Ce a b
        + C (x ^ 2) * Le a b := by
  let L := FractionRing R
  let ι : R →+* L := algebraMap R L
  have hι : Function.Injective ι := IsFractionRing.injective R L
  haveI : CharZero L := charZero_of_injective_algebraMap hι
  have hne : 1 - ι a ≠ 0 := by
    intro h
    exact ha (hι (by rw [map_one]; exact (sub_eq_zero.1 h).symm))
  have hab' : ι a * ι b = 1 := by rw [← map_mul, hab, map_one]
  set p : Par L := parL (ι a) (ι b) hab' hne with hp
  have hκ' : ι κ * (ι a - 1) ^ 2 = ι x ^ 2 * ι a := by
    have := congrArg ι hκ
    simpa only [map_mul, map_sub, map_pow, map_one] using this
  have e1 : ι x ^ 2 * p.c1 = ι κ := by
    refine mul_right_cancel₀ (pow_ne_zero 2 hne) ?_
    have h1 := p.h1
    rw [mul_assoc, show (1 - ι a) = 1 - p.a from rfl, h1, show p.a = ι a from rfl]
    linear_combination -hκ'
  have e1C : C (ι x) ^ 2 * C p.c1 = C (ι κ) := by
    rw [← map_pow, ← map_mul, e1]
  have hC : Cs p = C p.c1 + PowerSeries.map ι (Ce a b) := by
    simp only [Cs, Ce, map_dsum, map_mul, map_add, map_pow, map_natCast]
    rfl
  have hL : (dsum fun k _ => ((k : L) ^ 3 - k) * p.e k) = PowerSeries.map ι (Le a b) := by
    simp only [Le, map_dsum, map_mul, map_add, map_sub, map_pow, map_natCast]
    rfl
  have hI := I2' p
  rw [hC, hL, map_pow] at hI
  apply map_injective' hι
  simp only [map_add, map_mul, map_pow, PowerSeries.map_C, map_ofNat, map_Gs, map_Hs]
  linear_combination C (ι x) ^ 2 * hI - (12 * PowerSeries.map ι (Ce a b) - 24 * Gs L) * e1C

end

end HT.UN
#print axioms HT.UN.J1
#print axioms HT.UN.J2
