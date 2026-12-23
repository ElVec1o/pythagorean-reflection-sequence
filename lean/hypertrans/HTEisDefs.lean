import HTUN4
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# HTEisDefs: the Eisenstein series `E2`, `E4`, `E6` as formal power series, by divisor sums

`Fs R r = ∑_{N ≥ 1} σ_r(N) q^N`, `E2 = 1 - 24 Fs 1`, `E4 = 1 + 240 Fs 3`, `E6 = 1 - 504 Fs 5`.
These are the classical `q`-expansions (`coeff_E2`, `coeff_E4`, `coeff_E6`, with Mathlib's `σ`).  No link with Mathlib's
analytic Eisenstein series is made.
-/

namespace HT.UN

open PowerSeries Finset

noncomputable section

variable (R : Type*) [CommRing R]

/-- `∑_{N ≥ 1} σ_r(N) q^N` -/
def Fs (r : ℕ) : R⟦X⟧ := dsum fun k _ => (k : R) ^ r

def E2 : R⟦X⟧ := 1 - 24 * Fs R 1
def E4 : R⟦X⟧ := 1 + 240 * Fs R 3
def E6 : R⟦X⟧ := 1 - 504 * Fs R 5

theorem Fs_one : Fs R 1 = Gs R := by simp [Fs, Gs]

theorem coeff_Fs (r N : ℕ) : coeff N (Fs R r) = ∑ k ∈ N.divisors, (k : R) ^ r := by
  simp [Fs, dsum, coeff_mk]

theorem coeff_Fs_sigma (r N : ℕ) : coeff N (Fs R r) = ((ArithmeticFunction.sigma r N : ℕ) : R) := by
  rw [coeff_Fs, ArithmeticFunction.sigma_apply]
  push_cast
  rfl

theorem coeff_zero_Fs (r : ℕ) : coeff 0 (Fs R r) = 0 := by simp [coeff_Fs]

theorem constantCoeff_Fs (r : ℕ) : constantCoeff (Fs R r) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; exact coeff_zero_Fs R r

theorem coeff_ofNat_mul' (n : ℕ) [n.AtLeastTwo] (f : R⟦X⟧) (N : ℕ) :
    coeff N ((OfNat.ofNat n : R⟦X⟧) * f) = (OfNat.ofNat n : R) * coeff N f := by
  rw [← map_ofNat (C (R := R)) n, coeff_C_mul]

theorem coeff_E2 (N : ℕ) : coeff N (E2 R) =
    if N = 0 then 1 else -24 * ((ArithmeticFunction.sigma 1 N : ℕ) : R) := by
  rw [E2, map_sub, coeff_ofNat_mul', coeff_Fs_sigma, coeff_one]
  split_ifs with h
  · subst h; simp
  · ring

theorem coeff_E4 (N : ℕ) : coeff N (E4 R) =
    if N = 0 then 1 else 240 * ((ArithmeticFunction.sigma 3 N : ℕ) : R) := by
  rw [E4, map_add, coeff_ofNat_mul', coeff_Fs_sigma, coeff_one]
  split_ifs with h
  · subst h; simp
  · ring

theorem coeff_E6 (N : ℕ) : coeff N (E6 R) =
    if N = 0 then 1 else -504 * ((ArithmeticFunction.sigma 5 N : ℕ) : R) := by
  rw [E6, map_sub, coeff_ofNat_mul', coeff_Fs_sigma, coeff_one]
  split_ifs with h
  · subst h; simp
  · ring

theorem constantCoeff_E2 : constantCoeff (E2 R) = 1 := by simp [E2, constantCoeff_Fs]
theorem constantCoeff_E4 : constantCoeff (E4 R) = 1 := by simp [E4, constantCoeff_Fs]
theorem constantCoeff_E6 : constantCoeff (E6 R) = 1 := by simp [E6, constantCoeff_Fs]

variable {R} {S : Type*} [CommRing S] (f : R →+* S)

theorem map_Fs (r : ℕ) : PowerSeries.map f (Fs R r) = Fs S r := by
  simp [Fs, map_dsum]

theorem map_E2 : PowerSeries.map f (E2 R) = E2 S := by
  simp only [E2, map_sub, map_mul, map_one, map_ofNat, map_Fs]

theorem map_E4 : PowerSeries.map f (E4 R) = E4 S := by
  simp only [E4, map_add, map_mul, map_one, map_ofNat, map_Fs]

theorem map_E6 : PowerSeries.map f (E6 R) = E6 S := by
  simp only [E6, map_sub, map_mul, map_one, map_ofNat, map_Fs]

end

end HT.UN
#print axioms HT.UN.coeff_E2
#print axioms HT.UN.coeff_E4
#print axioms HT.UN.coeff_E6
#print axioms HT.UN.map_E6
