import HTPL3

/-!
# HTPL4: the integer-valued order of elements of a finite extension of `ℚ` at a `p`-adic place

For a finite-dimensional `ℚ`-algebra field `F` and `τ : F →ₐ[ℚ] PadicAlgCl p`, put `D = (finrank ℚ F)!`.
Every `y ≠ 0` has `‖τ y‖ ^ D = p ^ (-ord y)` with `ord y ∈ ℤ`; `ord` is additive and
`‖τ y‖ ≤ 1 / < 1 / = 1` correspond to `0 ≤ ord y / 0 < ord y / ord y = 0`.
-/

namespace HT.PL

open Polynomial

noncomputable section

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F]
  (τ : F →ₐ[ℚ] PadicAlgCl p)

/-- The exponent `D = (finrank ℚ F)!`. -/
def Dexp (F : Type*) [Field F] [Algebra ℚ F] : ℕ := (Module.finrank ℚ F).factorial

theorem Dexp_pos : 0 < Dexp F := Nat.factorial_pos _

theorem natDegree_minpoly_le (y : F) : (minpoly ℚ_[p] (τ y)).natDegree ≤ Module.finrank ℚ F := by
  have hdvd : minpoly ℚ_[p] (τ y) ∣ (minpoly ℚ y).map (algebraMap ℚ ℚ_[p]) := by
    refine minpoly.dvd ℚ_[p] (τ y) ?_
    rw [aeval_map_algebraMap, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  have hne : (minpoly ℚ y).map (algebraMap ℚ ℚ_[p]) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ ℚ_[p]).injective).2 (minpoly.ne_zero
      (Algebra.IsIntegral.isIntegral y))
  calc (minpoly ℚ_[p] (τ y)).natDegree ≤ ((minpoly ℚ y).map (algebraMap ℚ ℚ_[p])).natDegree :=
        Polynomial.natDegree_le_of_dvd hdvd hne
    _ = (minpoly ℚ y).natDegree := Polynomial.natDegree_map _
    _ ≤ Module.finrank ℚ F := minpoly.natDegree_le y

theorem exists_ord (y : F) (hy : y ≠ 0) : ∃ k : ℤ, ‖τ y‖ ^ Dexp F = (p : ℝ) ^ (-k) := by
  have hz : τ y ≠ 0 := by simpa using hy
  obtain ⟨k, hk⟩ := norm_pow_factorial_mem p hz (natDegree_minpoly_le τ y)
  exact ⟨-k, by simpa [Dexp] using hk⟩

open Classical in
/-- The `p`-adic order of `y` (times `D`). -/
def ord (y : F) : ℤ := if h : y = 0 then 0 else Classical.choose (exists_ord τ y h)

theorem norm_pow_eq {y : F} (hy : y ≠ 0) : ‖τ y‖ ^ Dexp F = (p : ℝ) ^ (-ord τ y) := by
  have := Classical.choose_spec (exists_ord τ y hy)
  simpa [ord, hy] using this

private theorem hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt

private theorem hp0 : (0 : ℝ) < p := zero_lt_one.trans (hp1 (p := p))

theorem ord_one : ord τ (1 : F) = 0 := by
  have h := norm_pow_eq τ (one_ne_zero : (1 : F) ≠ 0)
  rw [map_one, norm_one, one_pow] at h
  have := (zpow_right_injective₀ (hp0 (p := p)) (hp1 (p := p)).ne')
    (by rw [← h, zpow_zero] : (p : ℝ) ^ (0 : ℤ) = (p : ℝ) ^ (-ord τ 1))
  omega

theorem ord_mul {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : ord τ (x * y) = ord τ x + ord τ y := by
  have h := norm_pow_eq τ (mul_ne_zero hx hy)
  rw [map_mul, norm_mul, mul_pow, norm_pow_eq τ hx, norm_pow_eq τ hy, ← zpow_add₀ (by
    exact_mod_cast (Fact.out : p.Prime).ne_zero)] at h
  have := (zpow_right_injective₀ (hp0 (p := p)) (hp1 (p := p)).ne') h.symm
  omega

theorem ord_pow {x : F} (hx : x ≠ 0) (n : ℕ) : ord τ (x ^ n) = n * ord τ x := by
  induction n with
  | zero => simp [ord_one]
  | succ n ih => rw [pow_succ, ord_mul τ (pow_ne_zero n hx) hx, ih]; push_cast; ring

theorem ord_inv {x : F} (hx : x ≠ 0) : ord τ x⁻¹ = - ord τ x := by
  have h := ord_mul τ hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx] at h
  have h1 := ord_one τ (p := p)
  omega

theorem norm_le_one_iff_ord {y : F} (hy : y ≠ 0) : ‖τ y‖ ≤ 1 ↔ 0 ≤ ord τ y := by
  rw [← pow_le_one_iff_of_nonneg (norm_nonneg _) (Dexp_pos (F := F)).ne', norm_pow_eq τ hy,
    zpow_le_one_iff_right₀ (hp1 (p := p))]
  omega

theorem norm_lt_one_iff_ord {y : F} (hy : y ≠ 0) : ‖τ y‖ < 1 ↔ 0 < ord τ y := by
  rw [← pow_lt_one_iff_of_nonneg (norm_nonneg _) (Dexp_pos (F := F)).ne', norm_pow_eq τ hy,
    zpow_lt_one_iff_right₀ (hp1 (p := p))]
  omega

theorem norm_eq_one_iff_ord {y : F} (hy : y ≠ 0) : ‖τ y‖ = 1 ↔ ord τ y = 0 := by
  constructor
  · intro h
    have h1 := norm_le_one_iff_ord τ hy
    have h2 : ¬ ‖τ y‖ < 1 := by rw [h]; exact lt_irrefl _
    rw [norm_lt_one_iff_ord τ hy] at h2
    have := h1.1 h.le
    omega
  · intro h
    have := norm_pow_eq τ hy
    rw [h, neg_zero, zpow_zero] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Dexp_pos (F := F)).ne').1 this

end

end HT.PL

#print axioms HT.PL.norm_eq_one_iff_ord
#print axioms HT.PL.ord_mul
