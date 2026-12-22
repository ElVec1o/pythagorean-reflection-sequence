import HKSLMat
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Algebra.Group.Action.End

/-!
# Signed permutation matrices of size 4

`Kg`: the group of signed permutations of 4 coordinates, order 384; `PP`: their matrices; `Pm`: the matrices
`diag(det p, ..., det p, p, 1, ..., 1)` of determinant 1.
-/

namespace HS

open Finset HK Matrix

/-- Signs and permutations. -/
abbrev Kg : Type := (Fin 4 → ℤˣ) ⋊[mulAutArrow (G := Equiv.Perm (Fin 4)) (A := Fin 4) (M := ℤˣ)] Equiv.Perm (Fin 4)

instance : Fintype Kg := Fintype.ofEquiv _ SemidirectProduct.equivProd.symm
instance : DecidableEq Kg := SemidirectProduct.equivProd.injective.decidableEq

lemma card_Kg : Fintype.card Kg = 384 := by
  rw [Fintype.card_congr SemidirectProduct.equivProd, Fintype.card_prod, Fintype.card_perm, Fintype.card_fun]; rfl

/-- The matrix. -/
def PPf (k : Kg) : Mt 4 := Matrix.of fun i j => if i = k.right j then (k.left i : ℤ) else 0

lemma PPf_apply (k : Kg) (i j : Fin 4) : PPf k i j = if i = k.right j then (k.left i : ℤ) else 0 := rfl

def PP : Kg →* Mt 4 where
  toFun := PPf
  map_one' := by
    ext i j
    rw [PPf_apply, Matrix.one_apply]; rfl
  map_mul' k l := by
    ext i j
    rw [Matrix.mul_apply, sum_eq_single (l.right j)]
    · rw [PPf_apply, PPf_apply, PPf_apply, if_pos rfl]
      change (if i = k.right (l.right j) then ((k.left i * l.left (k.right⁻¹ i) : ℤˣ) : ℤ) else 0) = _
      by_cases h : i = k.right (l.right j)
      · have h2 : k.right⁻¹ i = l.right j := by rw [h]; exact Equiv.symm_apply_apply _ _
        rw [if_pos h, if_pos h, h2]; rfl
      · rw [if_neg h, if_neg h, zero_mul]
    · intro b _ hb
      rw [PPf_apply l, if_neg hb, mul_zero]
    · intro h; exact absurd (mem_univ _) h

lemma PP_apply (k : Kg) (i j : Fin 4) : PP k i j = if i = k.right j then (k.left i : ℤ) else 0 := rfl

lemma det_PP (k : Kg) : (PP k).det = 1 ∨ (PP k).det = -1 := by
  refine Int.isUnit_iff.1 (IsUnit.of_mul_eq_one (PP k⁻¹).det ?_)
  rw [← det_mul, ← map_mul, mul_inv_cancel, map_one, det_one]

/-- If `q` has nonzero entries of distinct absolute values and `q p = ε q` then `p = ε`. -/
lemma PP_scalar {k : Kg} {q : Fin 4 → ℤ} (h0 : ∀ j, q j ≠ 0) (h1 : ∀ i j, (q i).natAbs = (q j).natAbs → i = j) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (h : ∀ j, ∑ i, q i * PP k i j = q j * ε) : k.right = 1 ∧ ∀ j, (k.left j : ℤ) = ε := by
  have h2 : ∀ j, q (k.right j) * (k.left (k.right j) : ℤ) = q j * ε := by
    intro j
    rw [← h j, sum_eq_single (k.right j)]
    · rw [PP_apply, if_pos rfl]
    · intro b _ hb; rw [PP_apply, if_neg hb, mul_zero]
    · intro h; exact absurd (mem_univ _) h
  have h3 : ∀ j, k.right j = j := by
    intro j
    apply h1
    have := congrArg Int.natAbs (h2 j)
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.units_natAbs, mul_one] at this
    rcases hε with h | h <;> rw [this, h] <;> simp
  refine ⟨Equiv.ext h3, fun j => ?_⟩
  have := h2 j
  rw [h3] at this
  exact mul_left_cancel₀ (h0 j) this

lemma PP_one_of {k : Kg} (h : k.right = 1) (h' : ∀ j, (k.left j : ℤ) = 1) : k = 1 :=
  SemidirectProduct.ext (funext fun j => Units.ext (h' j)) h

lemma det_scalar {k : Kg} {ε : ℤ} (h : k.right = 1) (h' : ∀ j, (k.left j : ℤ) = ε) : (PP k).det = ε ^ 4 := by
  have : PP k = ε • (1 : Mt 4) := by
    ext i j
    rw [PP_apply, h, h', Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]; rfl
  rw [this, det_smul, det_one, mul_one]; rfl

/-- `diag(det p, ..., det p, p, 1, ..., 1)`. -/
def Pm (r : ℕ) : Kg →* Mt (7 + (4 + r)) where
  toFun k := dsum ((PP k).det • 1) (dsum (PP k) 1)
  map_one' := by rw [map_one, det_one, one_smul, dsum_one, dsum_one]
  map_mul' k l := by
    rw [dsum_mul, dsum_mul, map_mul, det_mul, Matrix.smul_mul, one_mul, smul_smul, one_mul]

lemma Pm_apply (r : ℕ) (k : Kg) : Pm r k = dsum ((PP k).det • 1) (dsum (PP k) 1) := rfl

lemma det_Pm (r : ℕ) (k : Kg) : (Pm r k).det = 1 := by
  rw [Pm_apply, det_dsum, det_dsum, det_smul, det_one, det_one, Fintype.card_fin]
  rcases det_PP k with h | h <;> rw [h] <;> norm_num

/-- The decorations as signed permutations. -/
def iH : HH →* Kg := SemidirectProduct.inl.comp
  { toFun := fun h => ![h 0, h 1, 1, 1]
    map_one' := by ext i; fin_cases i <;> rfl
    map_mul' := fun h h' => by ext i; fin_cases i <;> rfl }

lemma iH_one {h : HH} (e : PP (iH h) = 1) : h = 1 := by
  have h0 := congrFun (congrFun e 0) 0
  have h1 := congrFun (congrFun e 1) 1
  funext i
  fin_cases i
  · exact Units.ext h0
  · exact Units.ext h1

/-! ### Blocks of products -/

variable {m n : ℕ}

lemma dsum_ll (A : Mt m) (B : Mt n) (i j : Fin m) : dsum A B (Fin.castAdd n i) (Fin.castAdd n j) = A i j := by simp [dsum]
lemma dsum_lr (A : Mt m) (B : Mt n) (i : Fin m) (j : Fin n) : dsum A B (Fin.castAdd n i) (Fin.natAdd m j) = 0 := by
  simp [dsum]
lemma dsum_rl (A : Mt m) (B : Mt n) (i : Fin n) (j : Fin m) : dsum A B (Fin.natAdd m i) (Fin.castAdd n j) = 0 := by
  simp [dsum]
lemma dsum_rr (A : Mt m) (B : Mt n) (i j : Fin n) : dsum A B (Fin.natAdd m i) (Fin.natAdd m j) = B i j := by simp [dsum]

lemma mul_dsum_l (M : Mt (m + n)) (A : Mt m) (B : Mt n) (i : Fin (m + n)) (j : Fin m) :
    (M * dsum A B) i (Fin.castAdd n j) = ∑ l, M i (Fin.castAdd n l) * A l j := by
  rw [Matrix.mul_apply, Fin.sum_univ_add]
  simp only [dsum_ll, dsum_rl, mul_zero, sum_const_zero, add_zero]

lemma mul_dsum_r (M : Mt (m + n)) (A : Mt m) (B : Mt n) (i : Fin (m + n)) (j : Fin n) :
    (M * dsum A B) i (Fin.natAdd m j) = ∑ l, M i (Fin.natAdd m l) * B l j := by
  rw [Matrix.mul_apply, Fin.sum_univ_add]
  simp only [dsum_lr, dsum_rr, mul_zero, sum_const_zero, zero_add]

lemma dsum_mul_l (M : Mt (m + n)) (A : Mt m) (B : Mt n) (i : Fin m) (j : Fin (m + n)) :
    (dsum A B * M) (Fin.castAdd n i) j = ∑ l, A i l * M (Fin.castAdd n l) j := by
  rw [Matrix.mul_apply, Fin.sum_univ_add]
  simp only [dsum_ll, dsum_lr, zero_mul, sum_const_zero, add_zero]

/-- The upper right block vanishes. -/
def UR (M : Mt (m + n)) : Prop := ∀ i j, M (Fin.castAdd n i) (Fin.natAdd m j) = 0

lemma UR.mul {M N : Mt (m + n)} (h : UR M) (h' : UR N) : UR (M * N) := by
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_add]
  simp only [h i, h' _ j, zero_mul, mul_zero, sum_const_zero, add_zero]

lemma UR_dsum (A : Mt m) (B : Mt n) : UR (dsum A B) := dsum_lr A B

end HS

#print axioms HS.det_scalar
