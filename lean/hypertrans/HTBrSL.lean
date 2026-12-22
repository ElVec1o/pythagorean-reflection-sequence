import HTBrK
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# HTBrSL: Theorem K for `SL(k, ℤ)`, `k ≥ 83`, and `GL(82, ℤ)`

That these groups are finitely generated is classical but not in Mathlib; it is a hypothesis of the theorems.
-/

namespace HK

open Matrix

noncomputable section

/-- `g ↦ diag(g, det g⁻¹, 1, …, 1)` as a matrix. -/
def slMat {n : ℕ} (m : ℕ) (g : GL (Fin n) ℤ) : Matrix (Fin (n + (m + 1))) (Fin (n + (m + 1))) ℤ :=
  (fromBlocks (g : Matrix (Fin n) (Fin n) ℤ) 0 0
    (diagonal fun i : Fin (m + 1) => if i = 0 then (((GeneralLinearGroup.det g)⁻¹ : ℤˣ) : ℤ) else 1)).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm

lemma slMat_det {n : ℕ} (m : ℕ) (g : GL (Fin n) ℤ) : (slMat m g).det = 1 := by
  rw [slMat, det_submatrix_equiv_self, det_fromBlocks_zero₂₁, det_diagonal, Finset.prod_ite_eq' Finset.univ (0 : Fin (m + 1)),
    if_pos (Finset.mem_univ _)]
  exact Units.mul_inv (GeneralLinearGroup.det g)

lemma slMat_mul {n : ℕ} (m : ℕ) (g h : GL (Fin n) ℤ) : slMat m (g * h) = slMat m g * slMat m h := by
  rw [slMat, slMat, slMat, submatrix_mul_equiv, fromBlocks_multiply, diagonal_mul_diagonal]
  congr 2
  · simp
  · simp
  · simp
  · rw [Matrix.zero_mul, zero_add]
    congr 1
    funext i
    split_ifs
    · rw [map_mul, mul_inv, Units.val_mul]
    · rw [one_mul]

/-- The embedding of `GL(n, ℤ)` in `SL(n + m + 1, ℤ)`. -/
def toSL {n : ℕ} (m : ℕ) : GL (Fin n) ℤ →* SpecialLinearGroup (Fin (n + (m + 1))) ℤ :=
  MonoidHom.mk' (fun g => ⟨slMat m g, slMat_det m g⟩) fun g h => Subtype.ext (slMat_mul m g h)

lemma toSL_injective {n : ℕ} (m : ℕ) : Function.Injective (toSL (n := n) m) := by
  intro g h e
  have e1 : slMat m g = slMat m h := congrArg Subtype.val e
  apply Units.ext
  ext i j
  have := congrFun (congrFun e1 (finSumFinEquiv (.inl i))) (finSumFinEquiv (.inl j))
  simpa only [slMat, submatrix_apply, Equiv.symm_apply_apply, fromBlocks_apply₁₁] using this

/-- **`SL(k, ℤ)`, `k ≥ 83`**, given that it is finitely generated. -/
theorem theoremK_SL {k : ℕ} (hk : 83 ≤ k) (hfg : Group.FG (SpecialLinearGroup (Fin k) ℤ)) :
    HasHTCogrowth (SpecialLinearGroup (Fin k) ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = 82 + (m + 1) := ⟨k - 83, by omega⟩
  exact theoremK_of_GL hfg (toSL m) (toSL_injective m)

/-- **`GL(82, ℤ)`**, given that it is finitely generated. -/
theorem theoremK_GL (hfg : Group.FG (GL (Fin 82) ℤ)) : HasHTCogrowth (GL (Fin 82) ℤ) :=
  theoremK_of_GL hfg (MonoidHom.id _) Function.injective_id

end

end HK
#print axioms HK.theoremK_SL
#print axioms HK.theoremK_GL
