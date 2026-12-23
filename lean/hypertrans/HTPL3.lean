import HTPL2
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.WithVal
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# HTPL3: facts about `PadicAlgCl p`

Roots of unity have norm `1`; `p ∤ n` gives `‖n‖ = 1`; primitive roots of unity of order `n` prime to `p`
exist in the integers `NV id`; and `‖z‖ ^ (n !) ∈ p ^ ℤ` when `z` has degree at most `n` over `ℚ_[p]`
(discreteness of the value group on elements of bounded degree).
-/

namespace HT.PL

open Polynomial

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem norm_eq_one_of_pow_eq_one' {x : PadicAlgCl p} {n : ℕ} (hn : n ≠ 0) (h : x ^ n = 1) :
    ‖x‖ = 1 := by
  have : ‖x‖ ^ n = 1 := by rw [← norm_pow, h, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn).1 this

theorem norm_natCast_eq_one' {n : ℕ} (hn : ¬ p ∣ n) : ‖(n : PadicAlgCl p)‖ = 1 := by
  have h1 : ‖(n : ℚ_[p])‖ = 1 := by
    rw [Padic.norm_natCast_eq_one_iff]
    exact (Nat.Prime.coprime_iff_not_dvd (Fact.out)).2 hn
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p))]
  exact (PadicAlgCl.norm_extends p (n : ℚ_[p])).trans h1

theorem exists_prim_root {n : ℕ} (hn : ¬ p ∣ n) :
    ∃ c : NV (RingHom.id (PadicAlgCl p)), c ^ n = 1 ∧ ∀ j, c ^ j = 1 → n ∣ j := by
  have hn0 : n ≠ 0 := by rintro rfl; exact hn (dvd_zero p)
  haveI : NeZero ((n : ℕ) : PadicAlgCl p) := ⟨by
    intro h
    have := norm_natCast_eq_one' p hn
    rw [h, norm_zero] at this
    exact zero_ne_one this⟩
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) n
  have hξ1 : ‖ξ‖ = 1 := norm_eq_one_of_pow_eq_one' p hn0 hξ.pow_eq_one
  refine ⟨⟨ξ, by simp [mem_NV, hξ1]⟩, Subtype.ext ?_, fun j hj => ?_⟩
  · exact hξ.pow_eq_one
  · have : ξ ^ j = 1 := congrArg Subtype.val hj
    exact hξ.dvd_of_pow_eq_one j this

theorem norm_pow_natDegree (z : PadicAlgCl p) :
    ‖z‖ ^ (minpoly ℚ_[p] z).natDegree = ‖(minpoly ℚ_[p] z).coeff 0‖ := by
  have hz : IsIntegral ℚ_[p] z := (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
  have hd : 0 < (minpoly ℚ_[p] z).natDegree := minpoly.natDegree_pos hz
  have h := spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow ℚ_[p] (PadicAlgCl p) z
  rw [PadicAlgCl.spectralNorm_eq] at h
  rw [h, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  have : (1 / ((minpoly ℚ_[p] z).natDegree : ℝ)) * ((minpoly ℚ_[p] z).natDegree : ℝ) = 1 := by
    field_simp
  rw [this, Real.rpow_one]

theorem norm_pow_factorial_mem {z : PadicAlgCl p} (hz : z ≠ 0) {n : ℕ}
    (hn : (minpoly ℚ_[p] z).natDegree ≤ n) : ∃ k : ℤ, ‖z‖ ^ n.factorial = (p : ℝ) ^ k := by
  have hzi : IsIntegral ℚ_[p] z := (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
  have hd : 0 < (minpoly ℚ_[p] z).natDegree := minpoly.natDegree_pos hzi
  have hc0 : (minpoly ℚ_[p] z).coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hzi hz
  obtain ⟨m, hm⟩ := Nat.dvd_factorial hd hn
  refine ⟨-((minpoly ℚ_[p] z).coeff 0).valuation * (m : ℤ), ?_⟩
  rw [hm, pow_mul, norm_pow_natDegree, Padic.norm_eq_zpow_neg_valuation hc0, ← zpow_natCast,
    ← zpow_mul]

end

end HT.PL

#print axioms HT.PL.exists_prim_root
#print axioms HT.PL.norm_pow_factorial_mem
#print axioms HT.PL.norm_natCast_eq_one'
