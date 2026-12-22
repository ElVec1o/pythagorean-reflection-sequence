import HTUN3
import Mathlib.Algebra.CharP.Algebra

/-!
# HTUN4: the parameter `a ∈ K`, specialisation from `K⟦t⟧`, and the closed system at `a`

`parT a` is the parameter `α = a + t` in `K⟦t⟧`.  `pK a = (parT a).map (t ↦ 0)` is a `Par K` with
`a` and `a⁻¹`.  The five series `S, C, C2, G, H` at `pK a` satisfy `D1k`-`D5k`.
-/

namespace HT.UN

open PowerSeries Finset

noncomputable section

/-! ### generic maps -/

section Map
variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)

theorem map_dsum (g : ℕ → ℕ → R) :
    PowerSeries.map f (dsum g) = dsum (fun k n => f (g k n)) := by
  ext N; simp [dsum, coeff_map, map_sum]

theorem map_Ss (p : Par R) : PowerSeries.map f (Ss p) = Ss (p.map f) := by
  simp [Ss, map_dsum, map_add, Par.map_o]

theorem map_Cs (p : Par R) : PowerSeries.map f (Cs p) = Cs (p.map f) := by
  simp [Cs, map_dsum, map_add, Par.map_e]

theorem map_Gs : PowerSeries.map f (Gs R) = Gs S := by
  simp [Gs, map_dsum]

theorem map_Xs (p : Par R) : PowerSeries.map f (Xs p) = Xs (p.map f) := by
  simp [Xs, map_dsum, Par.map_e]

theorem map_Dq (F : R⟦X⟧) : PowerSeries.map f (Dq F) = Dq (PowerSeries.map f F) := by
  ext N; simp [coeff_Dq, coeff_map]

theorem map_Hs : PowerSeries.map f (Hs R) = Hs S := by
  rw [Hs, map_Dq, map_Gs]; rfl

end Map

/-! ### the parameter `a + t` -/

section Param

variable {K : Type*} [Field K] [CharZero K] (a : K) (h0 : a ≠ 0) (h1 : a ≠ 1)

/-- `α = a + t` -/
def tα : K⟦X⟧ := C a + X

omit [CharZero K] in
theorem const_tα : constantCoeff (tα a) = a := by simp [tα]

include h0 h1 in
/-- the parameter over `K⟦t⟧` -/
def parT : Par K⟦X⟧ where
  a := tα a
  b := (tα a)⁻¹
  c0 := (1 + tα a) * (2 * (1 - tα a))⁻¹
  c1 := tα a * ((1 - tα a) ^ 2)⁻¹
  hab := PowerSeries.mul_inv_cancel _ (by rw [const_tα]; exact h0)
  h0 := by
    have hne : constantCoeff (2 * (1 - tα a)) ≠ 0 := by
      simp only [map_mul, map_sub, map_one, const_tα, map_ofNat]
      exact mul_ne_zero two_ne_zero (sub_ne_zero.2 (Ne.symm h1))
    have hinv := PowerSeries.mul_inv_cancel _ hne
    linear_combination (1 + tα a) * hinv
  h1 := by
    have hne : constantCoeff ((1 - tα a) ^ 2) ≠ 0 := by
      simp only [map_pow, map_sub, map_one, const_tα]
      exact pow_ne_zero 2 (sub_ne_zero.2 (Ne.symm h1))
    have hinv := PowerSeries.mul_inv_cancel _ hne
    linear_combination tα a * hinv

/-- `d = α d/dt` on `K⟦t⟧` -/
def DerT (a : K) : Der K⟦X⟧ where
  d := AddMonoidHom.mk' (fun f => tα a * derivative K f) (by intro f g; simp [mul_add])
  leib := by
    intro x y
    simp only [AddMonoidHom.mk'_apply, Derivation.leibniz, smul_eq_mul]
    ring

theorem DerT_a : (DerT a).d (parT a h0 h1).a = (parT a h0 h1).a := by
  show tα a * derivative K (tα a) = tα a
  simp [tα]

theorem unitT : IsUnit (1 - (parT a h0 h1).a) := by
  show IsUnit (1 - tα a)
  rw [PowerSeries.isUnit_iff_constantCoeff]
  simp only [map_sub, map_one, const_tα]
  exact isUnit_iff_ne_zero.2 (sub_ne_zero.2 (Ne.symm h1))

instance : CharZero K⟦X⟧ := charZero_of_injective_algebraMap (R := K) (A := K⟦X⟧) PowerSeries.C_injective

/-! ### specialisation `t = 0` -/

/-- `t ↦ 0` on the inner series -/
def sp : K⟦X⟧⟦X⟧ →+* K⟦X⟧ := PowerSeries.map (constantCoeff : K⟦X⟧ →+* K)

/-- the parameter over `K` -/
def pK : Par K := (parT a h0 h1).map (constantCoeff : K⟦X⟧ →+* K)

theorem pK_a : (pK a h0 h1).a = a := by
  show constantCoeff (tα a) = a
  exact const_tα a

theorem pK_b : (pK a h0 h1).b = a⁻¹ := by
  have h := (pK a h0 h1).hab
  rw [pK_a] at h
  exact (eq_inv_of_mul_eq_one_right h)

/-- the second `a`-derivative at `t = 0` -/
def C2k : K⟦X⟧ := sp (C2s (DerT a) (parT a h0 h1))

theorem sp_Ss : sp (Ss (parT a h0 h1)) = Ss (pK a h0 h1) := map_Ss _ _
theorem sp_Cs : sp (Cs (parT a h0 h1)) = Cs (pK a h0 h1) := map_Cs _ _
theorem sp_Gs : sp (Gs K⟦X⟧) = Gs K := map_Gs _
theorem sp_Hs : sp (Hs K⟦X⟧) = Hs K := map_Hs _
theorem sp_Dq (F : K⟦X⟧⟦X⟧) : sp (Dq F) = Dq (sp F) := map_Dq _ _

section System
variable {a h0 h1}
local notation "DT" => DerT a
local notation "PT" => parT a h0 h1

theorem D1k : 2 * Dq (Ss (pK a h0 h1)) = C2k a h0 h1 - 2 * Ss (pK a h0 h1) * Cs (pK a h0 h1) := by
  have h := congrArg sp (D1 (DerT a) (parT a h0 h1) (DerT_a a h0 h1) (unitT a h0 h1))
  simpa only [map_sub, map_mul, map_ofNat, sp_Dq, sp_Ss, sp_Cs] using h

theorem D2k : 2 * Dq (Cs (pK a h0 h1)) = 4 * Cs (pK a h0 h1) ^ 2 + Cs (pK a h0 h1)
    - 24 * Gs K * Cs (pK a h0 h1) - 12 * Hs K - 2 * Ss (pK a h0 h1) * C2k a h0 h1 := by
  have h := congrArg sp (D2 (DerT a) (parT a h0 h1) (DerT_a a h0 h1) (unitT a h0 h1))
  simpa only [map_sub, map_add, map_mul, map_pow, map_ofNat, sp_Dq, sp_Ss, sp_Cs, sp_Gs, sp_Hs] using h

theorem D3k : 2 * Dq (C2k a h0 h1) = 6 * Cs (pK a h0 h1) * C2k a h0 h1 + C2k a h0 h1
    - 24 * Gs K * C2k a h0 h1 - 2 * Ss (pK a h0 h1) * (6 * Cs (pK a h0 h1) ^ 2
      + Cs (pK a h0 h1) - 24 * Gs K * Cs (pK a h0 h1) - 12 * Hs K) := by
  have h := congrArg sp (D3 (DerT a) (parT a h0 h1) (DerT_a a h0 h1) (unitT a h0 h1))
  simpa only [map_sub, map_add, map_mul, map_pow, map_ofNat, sp_Dq, sp_Ss, sp_Cs, sp_Gs, sp_Hs] using h

theorem D5k : 4 * Dq (Hs K) = 4 * Cs (pK a h0 h1) ^ 3 + (1 - 24 * Gs K) * Cs (pK a h0 h1) ^ 2
    - 24 * Hs K * Cs (pK a h0 h1) - C2k a h0 h1 ^ 2 := by
  have h := congrArg sp (D5 (DerT a) (parT a h0 h1) (DerT_a a h0 h1) (unitT a h0 h1))
  simpa only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, sp_Dq, sp_Ss, sp_Cs, sp_Gs,
    sp_Hs] using h

theorem D4k : Dq (Gs K) = Hs K := rfl

end System

end Param

end

end HT.UN
