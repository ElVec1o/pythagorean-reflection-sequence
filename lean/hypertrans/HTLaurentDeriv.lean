import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# HTLaurentDeriv: `d/dx` on Laurent series is a derivation

Pure Mathlib.  `ld = LaurentSeries.hasseDeriv K 1` is `d/dx` on `K((x))`.  Mathlib has the Hasse derivatives as linear maps
only; here: `ld` extends `PowerSeries.derivative` (`ld_coe`), satisfies the Leibniz rule (`ld_mul`) and the rule for
inverses (`ld_inv`).
-/

namespace HT.UN

open HahnSeries

noncomputable section

variable {K : Type*} [Field K]

local notation "𝔸" => PowerSeries K
local notation "𝕃" => LaurentSeries K

/-- `d/dx` on `K((x))` -/
def ld (z : 𝕃) : 𝕃 := LaurentSeries.hasseDeriv K 1 z

theorem ld_coeff (z : 𝕃) (n : ℤ) : (ld z).coeff n = ((n + 1 : ℤ) : K) * z.coeff (n + 1) := by
  rw [ld, LaurentSeries.hasseDeriv_coeff, Nat.cast_one, Ring.choose_one_right, zsmul_eq_mul]

theorem ld_add (z w : 𝕃) : ld (z + w) = ld z + ld w := map_add _ z w

theorem ld_zero : ld (0 : 𝕃) = 0 := map_zero _

theorem ld_coe (f : 𝔸) : ld (f : 𝕃) = ((PowerSeries.derivative K f : 𝔸) : 𝕃) := by
  ext n
  rw [ld_coeff, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  by_cases hn : n < 0
  · rw [if_pos hn]
    by_cases h1 : n + 1 < 0
    · rw [if_pos h1, mul_zero]
    · have : n + 1 = 0 := by omega
      rw [this, Int.cast_zero, zero_mul]
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 hn)
    rw [if_neg hn, if_neg (by omega), Int.natAbs_natCast,
      show ((j : ℤ) + 1).natAbs = j + 1 by omega, PowerSeries.coeff_derivative]
    push_cast
    ring

theorem ld_C_mul (c : K) (z : 𝕃) : ld (HahnSeries.C c * z) = HahnSeries.C c * ld z := by
  rw [C_mul_eq_smul, C_mul_eq_smul]
  exact map_smul (LaurentSeries.hasseDeriv K 1) c z

theorem ld_single_mul (m : ℤ) (w : 𝕃) : ld (single m (1 : K) * w)
    = HahnSeries.C (m : K) * (single (m - 1) (1 : K) * w) + single m (1 : K) * ld w := by
  ext k
  rw [ld_coeff, coeff_add, C_mul_eq_smul, coeff_smul, coeff_single_mul, coeff_single_mul,
    coeff_single_mul, ld_coeff, one_mul, one_mul, one_mul, smul_eq_mul,
    show k - (m - 1) = k + 1 - m by ring, show k - m + 1 = k + 1 - m by ring]
  push_cast
  ring

theorem ld_mul_aux (a b : ℤ) (f g : 𝔸) :
    ld ((single a (1 : K) * (f : 𝕃)) * (single b (1 : K) * (g : 𝕃)))
      = ld (single a (1 : K) * (f : 𝕃)) * (single b (1 : K) * (g : 𝕃))
        + (single a (1 : K) * (f : 𝕃)) * ld (single b (1 : K) * (g : 𝕃)) := by
  have hQ : single (a + b) (1 : K) = single a (1 : K) * single b 1 := by
    rw [single_mul_single, mul_one]
  have hP : single (a + b - 1) (1 : K) = single (a - 1) (1 : K) * single b 1 := by
    rw [single_mul_single, mul_one, show a - 1 + b = a + b - 1 by ring]
  have hP2 : single (a - 1) (1 : K) * single b (1 : K) = single a (1 : K) * single (b - 1) 1 := by
    rw [single_mul_single, single_mul_single, show a - 1 + b = a + (b - 1) by ring]
  have hfg : ((f * g : 𝔸) : 𝕃) = (f : 𝕃) * (g : 𝕃) := map_mul (ofPowerSeries ℤ K) f g
  have e : (single a (1 : K) * (f : 𝕃)) * (single b (1 : K) * (g : 𝕃))
      = single (a + b) (1 : K) * ((f * g : 𝔸) : 𝕃) := by
    rw [hQ, hfg]; ring
  have hd : ((PowerSeries.derivative K (f * g) : 𝔸) : 𝕃)
      = (f : 𝕃) * ((PowerSeries.derivative K g : 𝔸) : 𝕃) + (g : 𝕃) * ((PowerSeries.derivative K f : 𝔸) : 𝕃) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact (map_add (ofPowerSeries ℤ K) _ _).trans
      (congrArg₂ (· + ·) (map_mul (ofPowerSeries ℤ K) _ _) (map_mul (ofPowerSeries ℤ K) _ _))
  have hC : HahnSeries.C (((a + b : ℤ)) : K) = (HahnSeries.C (a : K) + HahnSeries.C (b : K) : 𝕃) := by
    rw [Int.cast_add, map_add]
  rw [e, ld_single_mul, ld_single_mul, ld_single_mul, ld_coe, ld_coe, ld_coe, hd, hfg, hP, hQ, hC]
  linear_combination (HahnSeries.C (b : K) * (f : 𝕃) * (g : 𝕃)) * hP2

/-- **Leibniz rule** on `K((x))` -/
theorem ld_mul (z w : 𝕃) : ld (z * w) = ld z * w + z * ld w := by
  have h := ld_mul_aux z.order w.order z.powerSeriesPart w.powerSeriesPart
  rwa [LaurentSeries.single_order_mul_powerSeriesPart, LaurentSeries.single_order_mul_powerSeriesPart] at h

theorem ld_one : ld (1 : 𝕃) = 0 := by
  have h := ld_mul (1 : 𝕃) 1
  rw [mul_one, one_mul, mul_one] at h
  exact left_eq_add.1 h

/-- the rule for inverses -/
theorem ld_inv (z : 𝕃) : ld z⁻¹ = -(ld z * z⁻¹ * z⁻¹) := by
  by_cases hz : z = 0
  · rw [hz, inv_zero, ld_zero, zero_mul, zero_mul, neg_zero]
  · have h := ld_mul z z⁻¹
    rw [mul_inv_cancel₀ hz, ld_one] at h
    have h2 : ld z⁻¹ = z⁻¹ * (z * ld z⁻¹) := by rw [← mul_assoc, inv_mul_cancel₀ hz, one_mul]
    rw [h2]
    linear_combination (-z⁻¹) * h

end

end HT.UN
#print axioms HT.UN.ld_coe
#print axioms HT.UN.ld_mul
#print axioms HT.UN.ld_inv
