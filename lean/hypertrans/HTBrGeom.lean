import HTBrWord
import Mathlib.Geometry.Euclidean.Projection
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

/-!
# HTBrGeom: the plane notions of HTBrWord are those of Mathlib

A check of the definitions `refl`, `RightAt`, `legRatio`; no other file uses it.
-/

namespace HT.Br

open ComplexConjugate EuclideanGeometry

/-- `refl P Q` is the reflection in the line `PQ`. -/
theorem refl_eq_reflection {P Q : ℂ} (h : P ≠ Q) (z : ℂ) :
    refl P Q z = EuclideanGeometry.reflection (line[ℝ, P, Q]) z := by
  rw [reflection_apply_of_mem _ z (left_mem_affineSpan_pair ℝ P Q)]
  have hd : (line[ℝ, P, Q]).direction = Submodule.span ℝ {Q - P} := by
    rw [direction_affineSpan, vectorSpan_pair_rev]; rfl
  have h1 : Q - P ≠ 0 := sub_ne_zero.2 h.symm
  have h2 : conj (Q - P) ≠ 0 := (map_ne_zero _).2 h1
  have key : (line[ℝ, P, Q]).direction.reflection (z - P) = (Q - P) / conj (Q - P) * conj (z - P) := by
    simp only [hd]
    rw [Submodule.reflection_singleton_apply, Complex.inner]
    generalize Q - P = u at h1 h2
    generalize z - P = v
    have e1 : ((v * conj u).re : ℂ) = (v * conj u + conj v * u) / 2 := by
      rw [Complex.re_eq_add_conj, map_mul, Complex.conj_conj]
    have e2 : ((‖u‖ : ℂ)) ^ 2 = u * conj u := (Complex.mul_conj' u).symm
    rw [Complex.real_smul, two_smul]
    push_cast
    simp only [RCLike.ofReal_real_eq_id, id]
    rw [e1, e2]
    field_simp
    ring
  change P + _ = _ + P
  rw [show z -ᵥ P = z - P from rfl, key, add_comm]

/-- `RightAt A B C` is `∠ A C B = π / 2`. -/
theorem rightAt_iff_angle (A B C : ℂ) : RightAt A B C ↔ ∠ A C B = Real.pi / 2 := by
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two, Complex.inner]
  rfl

theorem legRatio_eq_dist (A B C : ℂ) : legRatio A B C = dist B C / dist A C := by
  rw [legRatio, Complex.dist_eq, Complex.dist_eq]

end HT.Br
#print axioms HT.Br.refl_eq_reflection
#print axioms HT.Br.rightAt_iff_angle
#print axioms HT.Br.legRatio_eq_dist
