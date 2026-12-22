import HTBrWord
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Analysis.Complex.Basic

/-!
# HTBrZeta: the parameter `ζ = (1 + ρi)/(1 - ρi)` of a right triangle with signed leg ratio `ρ`

`|ζ| = 1`; `ζ` is transcendental if `ρ` is; the similarity `z ↦ C + (A - C) z` carries `conj z`, `-conj z`,
`ζ⁻¹ conj z + 1 - ζ⁻¹` to the reflections in the sides.  No M3 file is imported.
-/

namespace HT.Br

open ComplexConjugate Complex

noncomputable def zetaOf (ρ : ℝ) : ℂ := (1 + ρ * I) / (1 - ρ * I)

theorem one_add_ne (ρ : ℝ) : (1 + ρ * I : ℂ) ≠ 0 := fun h => by
  have := congrArg Complex.re h; simp at this

theorem one_sub_ne (ρ : ℝ) : (1 - ρ * I : ℂ) ≠ 0 := fun h => by
  have := congrArg Complex.re h; simp at this

theorem conj_one_add (ρ : ℝ) : conj (1 + ρ * I : ℂ) = 1 - ρ * I := by
  simp [sub_eq_add_neg]

theorem norm_zetaOf (ρ : ℝ) : ‖zetaOf ρ‖ = 1 := by
  rw [zetaOf, ← conj_one_add, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.2 (one_add_ne ρ))]

theorem isAlgebraic_I : IsAlgebraic ℤ I := by
  have h : IsAlgebraic ℤ (I ^ 4) := by rw [I_pow_four]; exact isAlgebraic_one
  exact h.of_pow (by norm_num)

theorem transcendental_zetaOf {ρ : ℝ} (h : Transcendental ℤ ρ) : Transcendental ℤ (zetaOf ρ) := by
  intro hz
  apply h
  have h1 := one_sub_ne ρ
  have h2 : zetaOf ρ + 1 = 2 / (1 - ρ * I) := by rw [zetaOf]; field_simp; ring
  have h3 : zetaOf ρ + 1 ≠ 0 := by rw [h2]; exact div_ne_zero two_ne_zero h1
  have h2' : zetaOf ρ - 1 = 2 * ρ * I / (1 - ρ * I) := by rw [zetaOf]; field_simp; ring
  have e : (ρ : ℂ) = -I * ((zetaOf ρ - 1) * (zetaOf ρ + 1)⁻¹) := by
    have h5 : (2 * ρ * I / (1 - ρ * I) * ((1 - ρ * I) / 2) : ℂ) = ρ * I := by field_simp
    rw [h2, h2', inv_div, h5]
    linear_combination (ρ : ℂ) * I_sq
  have h4 : IsAlgebraic ℤ (ρ : ℂ) := by
    rw [e]
    exact isAlgebraic_I.neg.mul ((hz.sub isAlgebraic_one).mul (hz.add isAlgebraic_one).inv)
  exact (isAlgebraic_algebraMap_iff (R := ℤ) (S := ℝ) (A := ℂ) Complex.ofReal_injective).1 h4

/-- The similarity `z ↦ C + (A - C) z`. -/
noncomputable def simil {A C : ℂ} (hA : A ≠ C) : ℂ ≃ ℂ where
  toFun z := C + (A - C) * z
  invFun z := (z - C) / (A - C)
  left_inv z := by have := sub_ne_zero.2 hA; field_simp; ring
  right_inv z := by have := sub_ne_zero.2 hA; field_simp; ring

/-- The signed ratio of a right triangle. -/
theorem exists_rho {A B C : ℂ} (hR : RightAt A B C) (hA : A ≠ C) :
    ∃ ρ : ℝ, B - C = ρ * I * (A - C) ∧ |ρ| = legRatio A B C := by
  have ha := sub_ne_zero.2 hA
  have hre : ((B - C) / (A - C)).re = 0 := by
    have hR' : ((B - C) * conj (A - C)).re = 0 := hR
    have : (B - C) / (A - C) = (B - C) * conj (A - C) * (((normSq (A - C))⁻¹ : ℝ) : ℂ) := by
      rw [div_eq_mul_inv, Complex.inv_def, mul_assoc]
    rw [this, Complex.re_mul_ofReal, hR', zero_mul]
  have e : (B - C) / (A - C) = (((B - C) / (A - C)).im : ℂ) * I := by
    conv_lhs => rw [← Complex.re_add_im ((B - C) / (A - C)), hre, Complex.ofReal_zero, zero_add]
  refine ⟨((B - C) / (A - C)).im, (div_eq_iff ha).1 e, ?_⟩
  rw [legRatio, ← norm_div]
  conv_rhs => rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-! The similarity against the three reflections. -/

theorem simil_x {A C : ℂ} (hA : A ≠ C) (z : ℂ) : refl C A (simil hA z) = simil hA (conj z) := by
  have ha := sub_ne_zero.2 hA
  have ha' : conj (A - C) ≠ 0 := (map_ne_zero _).2 ha
  change C + (A - C) / conj (A - C) * conj (C + (A - C) * z - C) = C + (A - C) * conj z
  rw [add_sub_cancel_left, map_mul]
  field_simp

theorem simil_y {A B C : ℂ} {ρ : ℝ} (hA : A ≠ C) (hρ : ρ ≠ 0) (hB : B - C = ρ * I * (A - C)) (z : ℂ) :
    refl C B (simil hA z) = simil hA (-conj z) := by
  have ha := sub_ne_zero.2 hA
  have ha' : conj (A - C) ≠ 0 := (map_ne_zero _).2 ha
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ
  change C + (B - C) / conj (B - C) * conj (C + (A - C) * z - C) = C + (A - C) * -conj z
  rw [add_sub_cancel_left, map_mul, hB, map_mul, map_mul, conj_I, conj_ofReal]
  field_simp [I_ne_zero]

theorem simil_h {A B C : ℂ} {ρ : ℝ} (hA : A ≠ C) (hB : B - C = ρ * I * (A - C)) (z : ℂ) :
    refl A B (simil hA z) = simil hA ((zetaOf ρ)⁻¹ * conj z + 1 - (zetaOf ρ)⁻¹) := by
  have ha := sub_ne_zero.2 hA
  have ha' : conj (A - C) ≠ 0 := (map_ne_zero _).2 ha
  have h1 := one_sub_ne ρ
  have h2 := one_add_ne ρ
  change A + (B - A) / conj (B - A) * conj (C + (A - C) * z - A) =
    C + (A - C) * ((zetaOf ρ)⁻¹ * conj z + 1 - (zetaOf ρ)⁻¹)
  have e1 : B - A = -(1 - ρ * I) * (A - C) := by linear_combination hB
  have e2 : C + (A - C) * z - A = (A - C) * (z - 1) := by ring
  have e3 : conj (1 - ρ * I : ℂ) = 1 + ρ * I := by rw [← conj_one_add, conj_conj]
  have e4 : conj (z - 1) = conj z - 1 := by rw [map_sub, map_one]
  rw [e1, e2, map_mul, map_mul, map_neg, e3, e4, zetaOf, inv_div]
  field_simp
  ring

end HT.Br
#print axioms HT.Br.transcendental_zetaOf
#print axioms HT.Br.simil_h
