import HTUN9
import HTLocal
import HTIndepCore

/-!
# HTLJ1: truncations of `lambertJ` and their expansions at a root of unity

`trunc j x L = ∑_{k<L} x^k k^j q^k/(1-q^k)`.  At a point `c` of order `N` the terms `k < 2N` have
a regular expansion, except `k = N`, which has a simple pole.  The regular parts `R k` and the residues
`a k` do not depend on the truncation level `L`.
-/

namespace HT.LJ

open Polynomial LaurentSeries HT

noncomputable section

section Trunc
variable {W : Type*} [CommRing W]

/-- `∑_{k<L} x^k k^j q^k/(1-q^k)`. -/
def trunc (j : ℕ) (x : W) (L : ℕ) : PowerSeries W :=
  ∑ k ∈ Finset.range L, PowerSeries.C (x ^ k * (k : W) ^ j) *
    (if k = 0 then 0 else PowerSeries.X ^ k * HT.geom W k)

lemma lambertJ_sub_trunc (j : ℕ) (x : W) (L : ℕ) :
    PowerSeries.C (x ^ L) ∣ HT.UN.lambertJ j x - trunc j x L := by
  rw [HT.UN.lambertJ_eq_qsum]
  have := HT.qsum_C_dvd (R := W) (r := fun k => PowerSeries.C ((k : W) ^ j) *
      (if k = 0 then 0 else PowerSeries.X ^ k * HT.geom W k)) (fun k => by
        dsimp only
        split_ifs
        · simp
        · exact (dvd_mul_right _ _).mul_left _) x L
  convert this using 2
  unfold trunc
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, mul_assoc]

end Trunc

lemma single_mul_ofPS {A : Type*} [CommRing A] (h : PowerSeries A) :
    HahnSeries.single (-1 : ℤ) (1 : A) * HahnSeries.ofPowerSeries ℤ A h =
      HahnSeries.ofPowerSeries ℤ A (PowerSeries.mk fun n => PowerSeries.coeff (n + 1) h) +
        HahnSeries.single (-1 : ℤ) (PowerSeries.constantCoeff h) := by
  ext i
  rw [HahnSeries.coeff_single_mul, one_mul, HahnSeries.coeff_add, HahnSeries.coeff_single]
  rcases lt_trichotomy i (-1) with hi | hi | hi
  · have e1 : (HahnSeries.ofPowerSeries ℤ A h).coeff (i - -1) = 0 := by
      rw [PowerSeries.coeff_coe, if_pos (by omega)]
    have e2 : (HahnSeries.ofPowerSeries ℤ A (PowerSeries.mk fun n => PowerSeries.coeff (n + 1) h)).coeff i
        = 0 := by
      rw [PowerSeries.coeff_coe, if_pos (by omega)]
    rw [e1, e2, if_neg (by omega), add_zero]
  · subst hi
    have e1 : (HahnSeries.ofPowerSeries ℤ A h).coeff ((-1 : ℤ) - -1) = PowerSeries.constantCoeff h := by
      have := LaurentSeries.coeff_coe_powerSeries h 0
      simpa using this
    have e2 : (HahnSeries.ofPowerSeries ℤ A (PowerSeries.mk fun n => PowerSeries.coeff (n + 1) h)).coeff
        (-1) = 0 := by
      rw [PowerSeries.coeff_coe, if_pos (by omega)]
    rw [e1, e2, if_pos rfl, zero_add]
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i by omega)
    rw [if_neg (by omega), add_zero, show (n : ℤ) - -1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring,
      LaurentSeries.coeff_coe_powerSeries, LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_mk]

lemma Pol.regular {O A : Type*} [CommRing O] [CommRing A] {ψ : O →+* A} {c : A} {g : PowerSeries O}
    {h : PowerSeries A} {d : ℕ} (hd : d = 0) (H : Pol ψ c d g h) :
    Rel ψ c g (HahnSeries.ofPowerSeries ℤ A h) := by
  subst hd
  unfold Pol at H
  simpa using H

/-- Regular parts and residues of the terms `q^k/(1-q^k)`, `1 ≤ k < 2N`, at a point of order `N`. -/
theorem termExp {W A : Type*} [CommRing W] [CommRing A] (ψ : W →+* A) (c : A) (N : ℕ)
    (hN : 1 ≤ N) (hc : c ^ N = 1) (hNu : IsUnit (N : A))
    (hcu : ∀ k, ¬ N ∣ k → IsUnit (1 - c ^ k)) :
    ∃ (R : ℕ → PowerSeries A) (a : ℕ → A),
      (∀ k, 1 ≤ k → k < 2 * N → Rel ψ c ((PowerSeries.X : PowerSeries W) ^ k * HT.geom W k)
        (HahnSeries.ofPowerSeries ℤ A (R k) + HahnSeries.single (-1 : ℤ) (a k))) ∧
      R 0 = 0 ∧ (∀ k, k ≠ N → a k = 0) ∧ (N : A) * c ^ (N - 1) * a N = -1 := by
  classical
  have H : ∀ k, ∃ (Rk : PowerSeries A) (ak : A),
      (1 ≤ k → k < 2 * N → Rel ψ c ((PowerSeries.X : PowerSeries W) ^ k * HT.geom W k)
        (HahnSeries.ofPowerSeries ℤ A Rk + HahnSeries.single (-1 : ℤ) ak)) ∧
      (k = 0 → Rk = 0) ∧ (k ≠ N → ak = 0) ∧ (k = N → (N : A) * c ^ (N - 1) * ak = -1) := by
    intro k
    by_cases hk : k = N
    · subst hk
      obtain ⟨g', hg', hp', hg0⟩ := Pol.geom_pole (O := W) (ψ := ψ) (c := c) hN hc hNu
      have hX := Pol.poly (ψ := ψ) (c := c) (Polynomial.X ^ k)
      rw [Polynomial.coe_pow, Polynomial.coe_X] at hX
      have h3 := hX.mul hp'
      rw [zero_add] at h3
      refine ⟨PowerSeries.mk fun n => PowerSeries.coeff (n + 1) (xpandS ψ c (Polynomial.X ^ k) * g'),
        PowerSeries.constantCoeff (xpandS ψ c (Polynomial.X ^ k) * g'), fun _ _ => ?_,
        fun h => by omega, fun h => absurd rfl h, fun _ => ?_⟩
      · unfold Pol at h3
        rw [← single_mul_ofPS]
        simpa using h3
      · rw [map_mul, xpandS_constantCoeff, Polynomial.eval₂_pow, Polynomial.eval₂_X, hc, one_mul]
        exact hg0
    · by_cases h12 : 1 ≤ k ∧ k < 2 * N
      · obtain ⟨h1, h2⟩ := h12
        obtain ⟨g, -, hp⟩ := Pol.geom_reg (O := W) (ψ := ψ) (c := c) h1
          (hcu k fun hd => by
            obtain ⟨t, ht⟩ := hd
            rcases t with _ | _ | t
            · omega
            · omega
            · nlinarith)
        have hX := Pol.poly (ψ := ψ) (c := c) (Polynomial.X ^ k)
        rw [Polynomial.coe_pow, Polynomial.coe_X] at hX
        have h3 := Pol.regular (by norm_num) (hX.mul hp)
        refine ⟨xpandS ψ c (Polynomial.X ^ k) * g, 0, fun _ _ => ?_, fun h => by omega, fun _ => rfl, fun h => absurd h hk⟩
        rw [map_zero, add_zero]
        exact h3
      · exact ⟨0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ h12, fun _ => rfl, fun _ => rfl, fun h => absurd h hk⟩
  choose R a hR hR0 ha hN' using H
  exact ⟨R, a, hR, hR0 0 rfl, ha, hN' N rfl⟩

/-- Regular part and polar coefficient of the truncation. -/
def regPart {W A : Type*} [CommRing W] [CommRing A] (ψ : W →+* A) (j : ℕ) (x : W)
    (R : ℕ → PowerSeries A) (L : ℕ) : PowerSeries A :=
  ∑ k ∈ Finset.range L, PowerSeries.C (ψ (x ^ k * (k : W) ^ j)) * R k

def polPart {W A : Type*} [CommRing W] [CommRing A] (ψ : W →+* A) (j : ℕ) (x : W)
    (a : ℕ → A) (L : ℕ) : A :=
  ∑ k ∈ Finset.range L, ψ (x ^ k * (k : W) ^ j) * a k

lemma Cmul_decomp {A : Type*} [CommRing A] (b a : A) (R : PowerSeries A) :
    HahnSeries.C b * (HahnSeries.ofPowerSeries ℤ A R + HahnSeries.single (-1 : ℤ) a) =
      HahnSeries.ofPowerSeries ℤ A (PowerSeries.C b * R) + HahnSeries.single (-1 : ℤ) (b * a) := by
  rw [mul_add, map_mul, HahnSeries.ofPowerSeries_C]
  congr 1
  rw [HahnSeries.C_mul_eq_smul]
  ext i
  simp only [HahnSeries.coeff_smul, HahnSeries.coeff_single, smul_eq_mul]
  split_ifs <;> simp

theorem trunc_rel {W A : Type*} [CommRing W] [CommRing A] (ψ : W →+* A) (c : A) (N : ℕ)
    (R : ℕ → PowerSeries A) (a : ℕ → A)
    (hR : ∀ k, 1 ≤ k → k < 2 * N → Rel ψ c ((PowerSeries.X : PowerSeries W) ^ k * HT.geom W k)
        (HahnSeries.ofPowerSeries ℤ A (R k) + HahnSeries.single (-1 : ℤ) (a k)))
    (hR0 : R 0 = 0) (ha0 : a 0 = 0) (j : ℕ) (x : W) (L : ℕ) (hL : L ≤ 2 * N) :
    Rel ψ c (trunc j x L) (HahnSeries.ofPowerSeries ℤ A (regPart ψ j x R L) +
      HahnSeries.single (-1 : ℤ) (polPart ψ j x a L)) := by
  have hk : ∀ k ∈ Finset.range L, Rel ψ c (PowerSeries.C (x ^ k * (k : W) ^ j) *
      (if k = 0 then 0 else PowerSeries.X ^ k * HT.geom W k))
      (HahnSeries.ofPowerSeries ℤ A (PowerSeries.C (ψ (x ^ k * (k : W) ^ j)) * R k) +
        HahnSeries.single (-1 : ℤ) (ψ (x ^ k * (k : W) ^ j) * a k)) := by
    intro k hkL
    have hkL' := Finset.mem_range.1 hkL
    by_cases h0 : k = 0
    · subst h0
      rw [hR0, ha0]
      simp only [if_true, mul_zero, map_zero, add_zero]
      simpa using Rel.poly (ψ := ψ) (c := c) (0 : W[X])
    · rw [if_neg h0, ← Cmul_decomp]
      exact (Rel.C _).mul (hR k (by omega) (by omega))
  have := Rel.sum (ψ := ψ) (c := c) (Finset.range L) hk
  have e1 : HahnSeries.single (-1 : ℤ) (polPart ψ j x a L) = ∑ k ∈ Finset.range L,
      HahnSeries.single (-1 : ℤ) (ψ (x ^ k * (k : W) ^ j) * a k) := by
    unfold polPart
    exact map_sum (HahnSeries.single.addMonoidHom (-1 : ℤ)) _ _
  have e2 : HahnSeries.ofPowerSeries ℤ A (regPart ψ j x R L) = ∑ k ∈ Finset.range L,
      HahnSeries.ofPowerSeries ℤ A (PowerSeries.C (ψ (x ^ k * (k : W) ^ j)) * R k) := by
    unfold regPart
    exact map_sum _ _ _
  rw [e1, e2, ← Finset.sum_add_distrib]
  exact this

end

end HT.LJ
