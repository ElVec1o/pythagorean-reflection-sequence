import GraphCoprimeS4
import GraphCoprimeCore
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Degree.Domain

/-! GraphCoprimeI1: determinant identity for scaling row/column u by T. -/

namespace GraphCoprime

open Classical

theorem det_scale_row_col {A : Type*} [CommRing A] [IsDomain A] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) A) (u : Fin n) (hu : M u u = 1)
    (Mt : Matrix (Fin n) (Fin n) (Polynomial A))
    (hMt : ∀ i j, Mt i j =
      if i = u then (if j = u then 1 else Polynomial.X * Polynomial.C (M i j))
      else (if j = u then Polynomial.X * Polynomial.C (M i j) else Polynomial.C (M i j))) :
    Mt.det = Polynomial.C M.det * Polynomial.X ^ 2 +
      Polynomial.C (M.updateRow u (Pi.single u 1)).det * (1 - Polynomial.X ^ 2) := by
  set T : Polynomial A := Polynomial.X with hT
  set Mp : Matrix (Fin n) (Fin n) (Polynomial A) := M.map Polynomial.C with hMp
  set D : Matrix (Fin n) (Fin n) (Polynomial A) :=
    Matrix.diagonal (fun i => if i = u then T else 1) with hD
  set P := D * Mp * D with hP
  have hPij : ∀ i j, P i j = (if i = u then T else 1) * Polynomial.C (M i j) *
      (if j = u then T else 1) := by
    intro i j
    rw [hP, Matrix.mul_diagonal, hD, Matrix.diagonal_mul]
    simp [hMp]
  have hMt' : Mt = Matrix.updateRow P u (P u + (1 - T ^ 2) • Pi.single u 1) := by
    refine Matrix.ext fun i j => ?_
    rw [hMt, Matrix.updateRow_apply]
    by_cases hi : i = u
    · subst hi
      by_cases hj : j = i
      · subst hj
        simp [hPij, hu]
        ring
      · simp [hPij, hj]
    · by_cases hj : j = u
      · subst hj
        simp [hPij, hi]
        ring
      · simp [hPij, hi, hj]
  have e1 : Mt.det = P.det + (1 - T ^ 2) * (Matrix.updateRow P u (Pi.single u 1)).det := by
    rw [hMt', Matrix.det_updateRow_add, Matrix.updateRow_eq_self, Matrix.det_updateRow_smul]
  have hdetD : D.det = T := by
    rw [hD, Matrix.det_diagonal]
    simp
  have hdetMp : Mp.det = Polynomial.C M.det := (RingHom.map_det Polynomial.C M).symm
  have hdetP : P.det = Polynomial.C M.det * T ^ 2 := by
    rw [hP, Matrix.det_mul, Matrix.det_mul, hdetD, hdetMp]; ring
  set Q := Matrix.updateRow Mp u (Pi.single u 1) with hQ
  have hQD : Q * D = Matrix.updateRow P u (T • Pi.single u 1) := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_diagonal, hQ, Matrix.updateRow_apply, Matrix.updateRow_apply]
    by_cases hi : i = u
    · subst hi
      by_cases hj : j = i <;> simp [hj, Pi.single_apply]
    · by_cases hj : j = u
      · subst hj; simp [hi, hPij, hMp]
      · simp [hi, hj, hPij, hMp]
  have hQC : Q = (M.updateRow u (Pi.single u 1)).map Polynomial.C := by
    refine Matrix.ext fun i j => ?_
    rw [hQ, Matrix.updateRow_apply, Matrix.map_apply, Matrix.updateRow_apply]
    by_cases hi : i = u
    · subst hi; simp [Pi.single_apply]
    · simp [hi, hMp]
  have e2 : T * (Matrix.updateRow P u (Pi.single u 1)).det = Q.det * T := by
    rw [← Matrix.det_updateRow_smul, ← hQD, Matrix.det_mul, hdetD]
  have e3 : (Matrix.updateRow P u (Pi.single u 1)).det =
      Polynomial.C (M.updateRow u (Pi.single u 1)).det := by
    have : (Matrix.updateRow P u (Pi.single u 1)).det = Q.det := by
      apply mul_left_cancel₀ (Polynomial.X_ne_zero : (Polynomial.X : Polynomial A) ≠ 0)
      rw [e2]; ring
    rw [this, hQC]
    exact (RingHom.map_det Polynomial.C _).symm
  rw [e1, hdetP, e3]; ring

end GraphCoprime

#print axioms GraphCoprime.det_scale_row_col
