import HTCore
import HTIndepCore

/-!
# HTLJ2: Taylor's formula at a point for a block of series with a simple pole

Over a ring `A`, the series `y_l = ofPS (g l) + α_l / s`, `α_l α_k = 0`.  If a differential polynomial `P`
vanishes on `y`, then `∑_{i ∈ B} κ_i (-1)^D D! α_i = 0`, where `κ_i` is the value at the regular part of
`∂P/∂Y_i^{(D)}` and `D` bounds the order of the derivatives of the `Y_i`, `i ∈ B`, occurring in `P`.
-/

namespace HT.LJ

open Polynomial LaurentSeries HT

noncomputable section

theorem block_taylor {W A ι : Type*} [CommRing W] [CommRing A] [DecidableEq ι]
    (ψ : W →+* A) (c : A) (B : Finset ι) (g : ι → PowerSeries A) (α : ι → A)
    (hαα : ∀ i ∈ B, ∀ k ∈ B, α i * α k = 0) (hα0 : ∀ i, i ∉ B → α i = 0)
    (P : MvPolynomial (ι × ℕ) W[X]) (Dm : ℕ) (hD : ∀ p ∈ P.vars, p.1 ∈ B → p.2 ≤ Dm)
    (hP : MvPolynomial.eval₂ (xpand ψ c) (fun p : ι × ℕ => HT.D^[p.2]
        (HahnSeries.ofPowerSeries ℤ A (g p.1) + HahnSeries.single (-1 : ℤ) (α p.1))) P = 0) :
    ∑ i ∈ B, PowerSeries.constantCoeff (MvPolynomial.eval₂ (xpandS ψ c)
        (fun p : ι × ℕ => (PowerSeries.derivative A)^[p.2] (g p.1))
        (MvPolynomial.pderiv (i, Dm) P)) *
      ((-1) ^ Dm * (((1 : ℕ).ascFactorial Dm : ℕ) : A) * α i) = 0 := by
  classical
  set J : Ideal A := Ideal.span (α '' (B : Set ι)) with hJ
  have hαJ : ∀ l, α l ∈ J := by
    intro l
    by_cases hl : l ∈ B
    · exact Ideal.subset_span ⟨l, hl, rfl⟩
    · rw [hα0 l hl]; exact J.zero_mem
  have hJJ : J * J = ⊥ := by
    rw [hJ, Ideal.span_mul_span, Ideal.span_eq_bot]
    rintro _ ⟨_, ⟨i, hi, rfl⟩, _, ⟨k, hk, rfl⟩, rfl⟩
    exact hαα i hi k hk
  set r : ι → A⸨X⸩ := fun l => HahnSeries.ofPowerSeries ℤ A (g l) with hr
  set h : ι → A⸨X⸩ := fun l => HahnSeries.single (-1 : ℤ) (α l) with hh
  have hDJ : ∀ l t i, (HT.D^[t] (h l)).coeff i ∈ J := by
    intro l t i
    obtain ⟨z, hz⟩ := D_iter_coeff (h l) t i
    rw [hz]
    refine J.mul_mem_left _ ?_
    simp only [hh, HahnSeries.coeff_single]
    split_ifs
    · exact hαJ l
    · exact J.zero_mem
  have hh0 : ∀ l, l ∉ B → ∀ t, HT.D^[t] (h l) = 0 := by
    intro l hl t
    simp only [hh, hα0 l hl, map_zero]
    exact iterate_map_zero HT.D t
  set s : Finset (ι × ℕ) := B ×ˢ Finset.range (Dm + 1) with hs
  have hmem : ∀ p : ι × ℕ, p ∈ s ↔ p.1 ∈ B ∧ p.2 ≤ Dm := fun p => by
    rw [hs, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff]
  set H : ι × ℕ → A⸨X⸩ := fun p => if p ∈ s then HT.D^[p.2] (h p.1) else 0 with hH
  have hHH : ∀ p q, H p * H q = 0 := by
    intro p q
    ext l
    have hp : ∀ i, (H p).coeff i ∈ J := fun i => by
      simp only [hH]; split_ifs
      · exact hDJ _ _ _
      · simp
    have hq : ∀ i, (H q).coeff i ∈ J := fun i => by
      simp only [hH]; split_ifs
      · exact hDJ _ _ _
      · simp
    have := coeffs_mul hp hq l
    rw [hJJ, Ideal.mem_bot] at this
    rw [this, HahnSeries.coeff_zero]
  have hcongr : MvPolynomial.eval₂ (xpand ψ c) (fun p : ι × ℕ => HT.D^[p.2]
        (HahnSeries.ofPowerSeries ℤ A (g p.1) + HahnSeries.single (-1 : ℤ) (α p.1))) P =
      MvPolynomial.eval₂ (xpand ψ c) (fun p : ι × ℕ => HT.D^[p.2] (r p.1) + H p) P := by
    refine MvPolynomial.eval₂_congr _ _ _ ?_
    intro i t hi ht
    have hiv : i ∈ P.vars := by
      rw [MvPolynomial.mem_vars_iff_mem_support]
      exact ⟨t, MvPolynomial.mem_support_iff.2 ht, hi⟩
    beta_reduce
    rw [iterate_map_add HT.D]
    by_cases hl : i.1 ∈ B
    · simp only [hH, if_pos ((hmem i).2 ⟨hl, hD i hiv hl⟩)]
      rfl
    · simp only [hH, if_neg (fun h' => hl ((hmem i).1 h').1), add_zero]
      rw [hh0 i.1 hl, add_zero]
  have hT := taylor_sq_zero' (xpand ψ c) s (fun p : ι × ℕ => HT.D^[p.2] (r p.1)) H
    (fun i _ j _ => hHH i j) (fun j hj => by simp only [hH]; rw [if_neg hj]) P
  rw [← hcongr, hP] at hT
  have hregv : ∀ R : MvPolynomial (ι × ℕ) W[X],
      MvPolynomial.eval₂ (xpand ψ c) (fun p : ι × ℕ => HT.D^[p.2] (r p.1)) R =
        HahnSeries.ofPowerSeries ℤ A (MvPolynomial.eval₂ (xpandS ψ c)
          (fun p : ι × ℕ => (PowerSeries.derivative A)^[p.2] (g p.1)) R) := by
    intro R
    rw [MvPolynomial.eval₂_comp_left (HahnSeries.ofPowerSeries ℤ A), ← xpand_eq]
    congr 1
    funext p
    exact D_iter_ofPS (g p.1) p.2
  set e0 : ℤ := -(((1 : ℕ) : ℤ) + Dm) with he0
  have h1 := congrArg (fun z => HahnSeries.coeff z e0) hT
  simp only [HahnSeries.coeff_zero, HahnSeries.coeff_add] at h1
  rw [hregv P, PowerSeries.coeff_coe, if_pos (by omega), zero_add] at h1
  rw [show ∀ F : ι × ℕ → A⸨X⸩, (∑ j ∈ s, F j).coeff e0 = ∑ j ∈ s, (F j).coeff e0 from
    fun F => map_sum (HahnSeries.coeff.addMonoidHom _) F _] at h1
  have key : ∀ p ∈ s, (MvPolynomial.eval₂ (xpand ψ c) (fun p : ι × ℕ => HT.D^[p.2] (r p.1))
      (MvPolynomial.pderiv p P) * H p).coeff e0 =
      if p.2 = Dm then PowerSeries.constantCoeff (MvPolynomial.eval₂ (xpandS ψ c)
        (fun p : ι × ℕ => (PowerSeries.derivative A)^[p.2] (g p.1)) (MvPolynomial.pderiv p P)) *
        ((-1) ^ Dm * (((1 : ℕ).ascFactorial Dm : ℕ) : A) * α p.1) else 0 := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := (hmem p).1 hp
    have hlow : ∀ x < e0, (H p).coeff x = 0 := by
      intro x hx
      simp only [hH, if_pos hp]
      obtain ⟨z, hz⟩ := D_iter_coeff (h p.1) p.2 x
      rw [hz]
      simp only [hh, HahnSeries.coeff_single]
      rw [if_neg (by omega), mul_zero]
    rw [hregv, coeff_ps_mul _ _ _ hlow]
    by_cases hpD : p.2 = Dm
    · rw [if_pos hpD]
      simp only [hH, if_pos hp]
      rw [hpD, he0, D_iter_coeff_low]
      simp only [hh, HahnSeries.coeff_single]
      rw [if_pos (by simp)]
    · rw [if_neg hpD]
      simp only [hH, if_pos hp]
      obtain ⟨z, hz⟩ := D_iter_coeff (h p.1) p.2 e0
      rw [hz]
      simp only [hh, HahnSeries.coeff_single]
      rw [if_neg (by omega), mul_zero, mul_zero]
  rw [Finset.sum_congr rfl key, hs, Finset.sum_product] at h1
  simp only [Finset.sum_ite_eq'] at h1
  rw [Finset.sum_congr rfl (fun x _ => if_pos (Finset.mem_range.2 (Nat.lt_succ_self Dm)))] at h1
  exact h1.symm

end

end HT.LJ

#print axioms HT.LJ.block_taylor
