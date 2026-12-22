import HTGeoMain
import Mathlib.RingTheory.Algebraic.Integral

/-!
# HTGeoTri: the theorem for a right triangle

`refl P Q` is the reflection of the plane `ℂ` in the line through `P` and `Q`.  The triangle `C, A, B` has its right angle at
`C`: `B - C = ρ i (A - C)`, `ρ` real; `|ρ|` is the ratio of the legs.  If `ρ` is transcendental, the geodesic words over the
three side reflections do not form a context-free language (`triangle_geo_not_contextFree`).
-/

namespace HTGeo

open M3Port.Cayley M3Port.EvalZeta ComplexConjugate Complex

/-- Reflection in the line through `P` and `Q`. -/
noncomputable def refl (P Q z : ℂ) : ℂ := P + (Q - P) / conj (Q - P) * conj (z - P)

theorem refl_left (P Q : ℂ) : refl P Q P = P := by simp [refl]
theorem refl_right {P Q : ℂ} (h : P ≠ Q) : refl P Q Q = Q := by
  have : conj (Q - P) ≠ 0 := (map_ne_zero _).2 (sub_ne_zero.2 h.symm)
  unfold refl; rw [div_mul_cancel₀ _ this]; ring
theorem refl_isometry {P Q : ℂ} (h : P ≠ Q) : Isometry (refl P Q) := by
  have h' : Q - P ≠ 0 := sub_ne_zero.2 h.symm
  refine Isometry.of_dist_eq fun z w => ?_
  rw [dist_eq, dist_eq]
  have : refl P Q z - refl P Q w = (Q - P) / conj (Q - P) * conj (z - w) := by
    unfold refl; simp only [map_sub]; ring
  rw [this, norm_mul, norm_div, norm_conj, norm_conj, div_self (norm_ne_zero_iff.2 h'), one_mul]
/-- It is not the identity: the fourth vertex `P + i (Q - P)` goes to `P - i (Q - P)`. -/
theorem refl_normal {P Q : ℂ} (h : P ≠ Q) : refl P Q (P + I * (Q - P)) = P - I * (Q - P) := by
  have : conj (Q - P) ≠ 0 := (map_ne_zero _).2 (sub_ne_zero.2 h.symm)
  unfold refl
  rw [add_sub_cancel_left, map_mul, conj_I]
  field_simp
  ring

/-- The side reflections: `x` in `CA`, `y` in `CB`, `h` in the hypotenuse `AB`. -/
noncomputable def triGen (A B C : ℂ) : G3 → ℂ → ℂ
  | .x => refl C A
  | .y => refl C B
  | .h => refl A B

/-- `ζ = (1 + ρi)/(1 - ρi)`. -/
noncomputable def zetaOf (ρ : ℝ) : ℂ := (1 + ρ * I) / (1 - ρ * I)

theorem den_ne (ρ : ℝ) : (1 : ℂ) - ρ * I ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this
theorem num_ne (ρ : ℝ) : (1 : ℂ) + ρ * I ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this

theorem conj_den (ρ : ℝ) : conj ((1 : ℂ) - ρ * I) = 1 + ρ * I := by simp

theorem norm_zetaOf (ρ : ℝ) : ‖zetaOf ρ‖ = 1 := by
  unfold zetaOf
  rw [norm_div, ← conj_den, norm_conj, div_self (norm_ne_zero_iff.2 (den_ne ρ))]

theorem transcendental_zetaOf {ρ : ℝ} (h : Transcendental ℤ ρ) : Transcendental ℤ (zetaOf ρ) := by
  intro ha
  apply h
  have hd := den_ne ρ
  have h2 : zetaOf ρ + 1 ≠ 0 := by
    have : zetaOf ρ + 1 = 2 / (1 - ρ * I) := by unfold zetaOf; field_simp; ring
    rw [this]; exact div_ne_zero two_ne_zero hd
  have e : (ρ : ℂ) = (zetaOf ρ - 1) * (zetaOf ρ + 1)⁻¹ * (-I) := by
    rw [← div_eq_mul_inv, eq_comm, div_mul_eq_mul_div, div_eq_iff h2]
    unfold zetaOf
    field_simp
    linear_combination (-2 * (ρ : ℂ)) * I_sq
  have hI : IsAlgebraic ℤ (-I) := by
    refine ⟨Polynomial.X ^ 2 + 1, ?_, by simp⟩
    exact (Polynomial.monic_X_pow_add_C (R := ℤ) 1 two_ne_zero).ne_zero
  have h3 : IsAlgebraic ℤ (ρ : ℂ) := by
    rw [e]
    exact ((ha.sub isAlgebraic_one).mul (ha.add isAlgebraic_one).inv).mul hI
  exact (isAlgebraic_algebraMap_iff (R := ℤ) (S := ℝ) (A := ℂ) Complex.ofReal_injective).1 h3

/-- Geodesic words are the same for conjugate triples of maps. -/
theorem isGeod_conj {s s' : G3 → ℂ → ℂ} {φ : ℂ → ℂ} (hφ : Function.Bijective φ)
    (h : ∀ i z, s' i (φ z) = φ (s i z)) (w : List G3) : IsGeod s' w ↔ IsGeod s w := by
  have e : ∀ (w : List G3) z, evalG s' w (φ z) = φ (evalG s w z) := by
    intro w
    induction w with
    | nil => intro z; rfl
    | cons i w ih => intro z; simp only [evalG, Function.comp_apply, ih, h]
  have e2 : ∀ v w : List G3, evalG s' v = evalG s' w ↔ evalG s v = evalG s w := by
    intro v w
    constructor
    · intro H; funext z; apply hφ.1; rw [← e, ← e, H]
    · intro H; funext z
      obtain ⟨z, rfl⟩ := hφ.2 z
      rw [e, e, H]
  exact forall_congr' fun v => by rw [e2]

theorem triGen_conj {A B C : ℂ} {ρ : ℝ} (hA : A ≠ C) (hρ : ρ ≠ 0) (hB : B - C = ρ * I * (A - C)) (i : G3) (z : ℂ) :
    triGen A B C i (C + (A - C) * z) = C + (A - C) * genC (zetaOf ρ) i z := by
  have ha : A - C ≠ 0 := sub_ne_zero.2 hA
  have hac : conj (A - C) ≠ 0 := (map_ne_zero _).2 ha
  have hr : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ
  have hd := den_ne ρ
  have hn := num_ne ρ
  generalize hu : A - C = a at *
  cases i
  · simp only [triGen, refl, genC, hu, add_sub_cancel_left, map_mul]
    field_simp
  · simp only [triGen, refl, genC, hB, add_sub_cancel_left, map_mul, conj_I, conj_ofReal]
    field_simp [I_ne_zero]
  · have e1 : B - A = -(1 - ρ * I) * a := by linear_combination hB - hu
    have e2 : C + a * z - A = a * (z - 1) := by linear_combination -hu
    have e3 : A = C + a := by linear_combination hu
    have hz : (zetaOf ρ)⁻¹ = (1 - ρ * I) / (1 + ρ * I) := by unfold zetaOf; rw [inv_div]
    have e4 : conj (z - 1) = conj z - 1 := by rw [map_sub, map_one]
    simp only [triGen, refl, genC, e1, e2, hz, map_mul, map_neg, conj_den, e4]
    rw [e3]
    field_simp
    ring

/-- **For a right triangle with transcendental leg ratio, the geodesic words over the three side reflections do not form a
context-free language.** -/
theorem triangle_geo_not_contextFree {A B C : ℂ} {ρ : ℝ} (hA : A ≠ C) (hB : B - C = ρ * I * (A - C))
    (hρ : Transcendental ℤ ρ) : ¬ (Geo (triGen A B C)).IsContextFree := by
  have ha : A - C ≠ 0 := sub_ne_zero.2 hA
  have h0 : ρ ≠ 0 := by rintro rfl; exact hρ isAlgebraic_zero
  have hφ : Function.Bijective fun z : ℂ => C + (A - C) * z :=
    ⟨fun z w h => mul_left_cancel₀ ha (add_left_cancel h), fun w => ⟨(w - C) / (A - C), by field_simp; ring⟩⟩
  have e : Geo (triGen A B C) = Geo (genC (zetaOf ρ)) :=
    Set.ext fun w => isGeod_conj hφ (triGen_conj hA h0 hB) w
  rw [e]
  exact geo_not_contextFree (norm_zetaOf ρ) (transcendental_zetaOf hρ)

end HTGeo

#print axioms HTGeo.triangle_geo_not_contextFree
#print axioms HTGeo.refl_isometry
#print axioms HTGeo.refl_normal
