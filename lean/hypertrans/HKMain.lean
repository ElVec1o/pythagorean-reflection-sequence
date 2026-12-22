import HKSection
import HKSet
import Mathlib.Data.Complex.Basic

/-!
# Theorem K: an explicit symmetric set of 27 matrices in `GL(82, ℤ)` with hypertranscendental cogrowth series
-/

namespace HK

open Finset Filter HT

noncomputable section

/-- The number of solutions with `ℓ t ≤ j`. -/
def cnt (j : ℕ) : ℕ := ((range (j + 1)).filter fun t => ell t ≤ j).card

open Classical in
lemma cnt_succ (j : ℕ) : cnt (j + 1) = cnt j + if ∃ t, ell t = j + 1 then 1 else 0 := by
  have hle : ∀ t, t ≤ ell t := fun t => ell_strictMono.le_apply
  have h1 : (range (j + 1 + 1)).filter (fun t => ell t ≤ j + 1) =
      (range (j + 1)).filter (fun t => ell t ≤ j) ∪ (range (j + 1 + 1)).filter (fun t => ell t = j + 1) := by
    ext t
    have := hle t
    simp only [mem_union, mem_filter, mem_range]
    omega
  rw [cnt, h1, card_union_of_disjoint, cnt]
  · congr 1
    split_ifs with h
    · obtain ⟨t, ht⟩ := h
      rw [card_eq_one]
      refine ⟨t, ?_⟩
      ext s
      rw [mem_filter, mem_range, mem_singleton]
      constructor
      · rintro ⟨_, hs⟩; exact ell_strictMono.injective (hs.trans ht.symm)
      · rintro rfl; have := hle s; exact ⟨by omega, ht⟩
    · rw [card_eq_zero, filter_eq_empty_iff]
      exact fun t _ ht => h ⟨t, ht⟩
  · rw [disjoint_left]
    intro t ht ht'
    simp only [mem_filter] at ht ht'
    omega

lemma cnt_zero : cnt 0 = 1 := by
  have : ell 0 = 0 := by simp [ell, F_zero]
  rw [cnt, card_eq_one]
  refine ⟨0, ?_⟩
  ext t
  rw [mem_filter, mem_range, mem_singleton]
  constructor
  · rintro ⟨h, _⟩; omega
  · rintro rfl; exact ⟨by omega, this.le⟩

/-- The sparse set. -/
def Osol : Set ℕ := {n | ∃ t, n = ell t + 1}

lemma sparse_Osol : Sparse Osol := by
  intro K
  refine ⟨ell (K + 1) + 1, ?_⟩
  rintro _ ⟨t, rfl⟩ hR _ ⟨t', rfl⟩ hlt
  have h1 : K + 1 < t := ell_strictMono.lt_iff_lt.1 (by omega)
  have h2 : t' < t := ell_strictMono.lt_iff_lt.1 (by omega)
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have h3 := ell_gap K s (by omega)
  have h4 : ell t' ≤ ell s := ell_strictMono.monotone (by omega)
  have h5 : K * (ell t' + 1 + 1) ≤ K * (ell s + 2) := Nat.mul_le_mul_left _ (by omega)
  omega

lemma equi_Osol : Equi Osol := by
  intro b r
  rw [frequently_atTop]
  intro a
  obtain ⟨z, hz, hd⟩ := ell_residue b ((r : ℤ) - 1) a
  have h1 : 2 * z ≤ ell (2 * z) := ell_strictMono.le_apply
  refine ⟨ell (2 * z) + 1, by omega, ⟨_, rfl⟩, ?_⟩
  convert hd using 1
  push_cast; ring

/-- **Part (2) of Theorem K**, as used: a series over `ℤ` whose odd coefficients are those of index `ℓ t + 1`. -/
theorem ht_of_odd {u : PowerSeries ℤ} (h : ∀ n, ¬ (2 : ℤ) ∣ PowerSeries.coeff n u ↔ n ∈ Osol) :
    Hypertranscendental u := by
  have : {n | ¬ (2 : ℤ) ∣ PowerSeries.coeff n u} = Osol := Set.ext h
  exact parity_lemma (by rw [this]; exact sparse_Osol) (by rw [this]; exact equi_Osol)

variable (K : Type) [Field K] [CharZero K]

/-- The cogrowth series of a finite subset of a group. -/
def cogrowthSeries {Γ : Type*} [Group Γ] [DecidableEq Γ] (S : Finset Γ) : PowerSeries K :=
  PowerSeries.mk fun n => (cogrowth S n : K)

/-- The cogrowth series of `T` over any field of characteristic 0. -/
theorem cogrowth_T_ht : Hypertranscendental (cogrowthSeries K T) := by
  classical
  choose b hb hbm using cogrowth_mod
  have hbm' : ∀ j, b j % 2 = cnt j % 2 := hbm
  let B : ℕ → ℤ := fun j => if j = 0 then 0 else (b (j - 1) : ℤ)
  set u : PowerSeries ℤ := (1 + PowerSeries.X) * PowerSeries.mk B with hu
  have hcoeff : ∀ n, PowerSeries.coeff (n + 1) u = B (n + 1) + B n := by
    intro n
    rw [hu, add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  have h0 : PowerSeries.coeff 0 u = 0 := by
    rw [hu, add_mul, one_mul, map_add, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_mk]; simp [B]
  have hodd : Hypertranscendental u := by
    refine ht_of_odd fun n => ?_
    rcases n with _ | _ | n
    · rw [h0]
      refine ⟨fun h => absurd (dvd_zero _) h, ?_⟩
      rintro ⟨t, ht⟩; omega
    · rw [hcoeff]
      have h1 := hbm' 0
      rw [cnt_zero] at h1
      refine ⟨fun _ => ⟨0, by simp [ell, F_zero]⟩, fun _ => ?_⟩
      simp only [B]
      norm_num
      omega
    · rw [hcoeff]
      have h1 := hbm' (n + 1)
      have h2 := hbm' n
      have h3 := cnt_succ n
      have h4 : (n + 1 + 1 ∈ Osol) ↔ ∃ t, ell t = n + 1 := by
        constructor
        · rintro ⟨t, ht⟩; exact ⟨t, by omega⟩
        · rintro ⟨t, ht⟩; exact ⟨t, by omega⟩
      rw [h4]
      have h5 : B (n + 1 + 1) = (b (n + 1) : ℤ) := by simp [B]
      have h6 : B (n + 1) = (b n : ℤ) := by simp [B]
      rw [h5, h6]
      split_ifs at h3 with h
      · exact iff_of_true (by omega) h
      · exact iff_of_false (by omega) h
  refine of_decimation (ht_int_cast (K := K) hodd) (r := Polynomial.C (2 ^ 11)) (s := 1 + Polynomial.X) ?_ ?_
  · rw [Ne, Polynomial.C_eq_zero]; exact pow_ne_zero _ two_ne_zero
  · have h1 : (PowerSeries.mk fun j => if j = 0 then (0 : K) else (cogrowth T (8 * (j - 1) + 5) : K)) =
        PowerSeries.C (2 ^ 11) * PowerSeries.map (Int.castRingHom K) (PowerSeries.mk B) := by
      ext j
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, PowerSeries.coeff_map, PowerSeries.coeff_mk]
      by_cases hj : j = 0
      · simp [B, hj]
      · simp only [B, if_neg hj, hb]
        push_cast
        rw [Int.coe_castRingHom]
        simp only [Int.cast_natCast]
        norm_num
    rw [h1, hu, map_mul, map_add, map_one, PowerSeries.map_X, Polynomial.coe_C, Polynomial.coe_add, Polynomial.coe_one,
      Polynomial.coe_X]
    ring

/-- **Theorem K.** `T` is a symmetric set of 27 elements of `GL(82, ℤ)`, and its cogrowth series
`∑ aₙ zⁿ`, `aₙ` the number of words of length `n` in `T` equal to 1, satisfies no algebraic differential equation. -/
theorem theoremK : T.card = 27 ∧ (∀ g ∈ T, g⁻¹ ∈ T) ∧
    Hypertranscendental (PowerSeries.mk fun n => (cogrowth T n : ℂ)) :=
  ⟨card_T, T_symm, cogrowth_T_ht ℂ⟩

end

end HK

#print axioms HK.card_T
#print axioms HK.T_symm
#print axioms HK.cogrowth_T_ht
#print axioms HK.theoremK
