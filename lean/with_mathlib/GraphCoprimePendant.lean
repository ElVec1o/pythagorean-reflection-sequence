import GraphCoprimeS1
import GraphCoprimeCore
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set

/-! GraphCoprimePendant: pendant-vertex determinant formula (hbridge from GraphCoprime.lean as a lemma). -/

namespace GraphCoprime

open Classical MvPolynomial

theorem fPoly_pendant {n : ℕ} (G : SimpleGraph (Fin n)) (u w : Fin n)
    (hAdj : G.Adj u w) (hDeg1 : ∀ v : Fin n, G.Adj u v → v = w) :
    fPoly G = fPoly (vertDel G u) -
      MvPolynomial.X s(u, w) ^ 2 * fPoly (bothDel G u w) := by
  set e : Sym2 (Fin n) := s(u, w) with he
  simp only [fPoly, bothDel]
  set M := (1 : Matrix (Fin n) (Fin n) (MvPolynomial (Sym2 (Fin n)) ℤ)) -
           adjMatrix (vertDel G u) with hMdef
  have huw : u ≠ w := hAdj.ne
  -- Row u of M is Pi.single u 1 (G-u has no u-edges → adjMatrix(G-u) row u = 0)
  have hMrowu : M u = Pi.single u 1 := by
    funext j
    simp only [hMdef, Matrix.sub_apply, Matrix.one_apply, adjMatrix, Matrix.of_apply,
               vertDel_adj, Pi.single_apply, ne_eq, eq_self_iff_true, not_true,
               false_and, and_false, if_false, sub_zero, eq_comm]
  -- Column u of M: M i u = if i = u then 1 else 0
  have hMcolu : ∀ i : Fin n, M i u = if i = u then 1 else 0 := by
    intro i
    simp only [hMdef, Matrix.sub_apply, Matrix.one_apply, adjMatrix, Matrix.of_apply,
               vertDel_adj, ne_eq, eq_self_iff_true, not_true, false_and, and_false,
               if_false, sub_zero]
  -- (1 - adjMatrix G) = updateRow (updateRow M u (M u - X_e • Pi.single w 1))
  --                                w (M w - X_e • Pi.single u 1)
  have hswu : s(w, u) = e := Sym2.eq_swap
  have hmat_eq : (1 - adjMatrix G) =
      Matrix.updateRow
        (Matrix.updateRow M u (M u - MvPolynomial.X e • Pi.single w 1))
        w (M w - MvPolynomial.X e • Pi.single u 1) := by
    ext i j
    -- Step 1: expand the updateRow structure into an if-then-else
    simp only [Matrix.updateRow_apply]
    -- Goal: (1-A_G) i j = if i=w then (M w - X_e•e_u) j
    --                     else if i=u then (M u - X_e•e_w) j else M i j
    -- Step 2: case-split on the row
    by_cases hiw : i = w
    · simp only [hiw, if_true]
      -- Goal: (1-A_G) w j = (M w - X_e • Pi.single u 1) j
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
                 hMdef, Matrix.sub_apply, Matrix.one_apply, adjMatrix, Matrix.of_apply,
                 vertDel_adj]
      by_cases hju : j = u
      · simp only [hju, if_true, mul_one, ne_eq, eq_self_iff_true, not_true,
                   false_and, and_false, if_false, sub_zero,
                   if_neg (Ne.symm huw), hAdj.symm, hswu]
      · simp only [if_neg hju, mul_zero, sub_zero]
        -- G.Adj w j ↔ G.Adj w j ∧ w≠u ∧ j≠u (w≠u and j≠u known)
        simp [huw.symm, hju]
    · simp only [if_neg hiw]
      by_cases hiu : i = u
      · simp only [hiu, if_true]
        -- Goal: (1-A_G) u j = (M u - X_e • Pi.single w 1) j
        simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
                   hMdef, Matrix.sub_apply, Matrix.one_apply, adjMatrix, Matrix.of_apply,
                   vertDel_adj]
        by_cases hjw : j = w
        · simp only [hjw, if_true, mul_one, ne_eq, eq_self_iff_true, not_true,
                     false_and, and_false, if_false, sub_zero, huw, hAdj,
                     show s(u, w) = e from rfl]
        · simp only [if_neg hjw, mul_zero, sub_zero]
          have hnadj : ¬G.Adj u j := fun h => hjw (hDeg1 j h)
          simp [hnadj, huw]
      · simp only [hiu, if_false]
        -- Goal: (1-A_G) i j = M i j
        simp only [hMdef, Matrix.sub_apply, Matrix.one_apply, adjMatrix, Matrix.of_apply,
                   vertDel_adj]
        -- G.Adj i j ↔ G.Adj i j ∧ i≠u ∧ j≠u
        by_cases hadj : G.Adj i j
        · have hjne : j ≠ u := fun hju => hiw (hDeg1 i (hju ▸ hadj.symm))
          simp [hadj, hiu, hjne]
        · simp [hadj, hiu]
  rw [hmat_eq]
  -- M₁ = updateRow M u (M u - X_e • Pi.single w 1)
  set M₁ := Matrix.updateRow M u (M u - MvPolynomial.X e • Pi.single w 1) with hM₁def_orig
  have hM₁row_w : M₁ w = M w := Matrix.updateRow_ne huw.symm
  -- Alternative form of M₁ def (for det_updateRow_add)
  have hM₁def : M₁ = Matrix.updateRow M u (M u + (- MvPolynomial.X e) • Pi.single w 1) := by
    rw [hM₁def_orig]; simp only [sub_eq_add_neg, ← neg_smul]
  -- Expand det along row w: M w - X_e • e_u = M w + (-X_e) • e_u
  rw [show M w - MvPolynomial.X e • Pi.single u 1 =
      M w + (- MvPolynomial.X e) • Pi.single u 1 by
    simp [sub_eq_add_neg, neg_smul]]
  rw [Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
  -- Goal: det(updateRow M₁ w (M w)) + (-X_e)*det(updateRow M₁ w (e_u)) = M.det - X_e^2*fPoly(bothDel)
  -- Step 1: det(updateRow M₁ w (M w)) = M₁.det  (row w of M₁ is already M w)
  have hsimp1 : (Matrix.updateRow M₁ w (M w)).det = M₁.det := by
    conv_lhs => rw [← hM₁row_w]
    rw [Matrix.updateRow_eq_self]
  -- Step 2: M₁.det = M.det  (M₁ = updateRow M u (M u + (-X_e)•e_w);
  --         det_updateRow_add gives M.det + (-X_e)*det(updateRow M u e_w);
  --         second term = 0 because column u of updateRow M u e_w is zero)
  have hdet_uw_zero : (Matrix.updateRow M u (Pi.single w 1)).det = 0 := by
    apply Matrix.det_eq_zero_of_column_eq_zero u
    intro i
    rcases eq_or_ne i u with rfl | hi
    · simp [Matrix.updateRow_self, Pi.single_apply, huw]
    · simp [Matrix.updateRow_ne hi, hMcolu i, if_neg hi]
  have hdet_M₁ : M₁.det = M.det := by
    conv_lhs => rw [hM₁def]
    rw [Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self,
        hdet_uw_zero, mul_zero, add_zero]
  -- Step 3: det(updateRow M₁ w (e_u)) via updateRow_comm:
  --   updateRow M₁ w (e_u) = updateRow (updateRow M u (M u + (-X_e)•e_w)) w (e_u)
  --   = updateRow (updateRow M w (e_u)) u (M u + (-X_e)•e_w)  [comm, u≠w]
  --   det_updateRow_add on outer row u:
  --     = det(updateRow (updateRow M w (e_u)) u (M u)) +
  --       (-X_e)*det(updateRow (updateRow M w (e_u)) u (e_w))
  --   First: rows u = M u = e_u and w = e_u → equal → 0
  --   Second: = det(Q) where Q has row u = e_w, row w = e_u → = -(1-A_bothDel).det
  have hdet_cross : (Matrix.updateRow M₁ w (Pi.single u 1)).det =
      (- MvPolynomial.X e) * (Matrix.updateRow (Matrix.updateRow M w
        (Pi.single u 1)) u (Pi.single w 1)).det := by
    -- First: rewrite M₁ w update then swap with w update via updateRow_comm
    have hstep : Matrix.updateRow M₁ w (Pi.single u 1) =
        Matrix.updateRow (Matrix.updateRow M w (Pi.single u 1)) u
          (M u + (- MvPolynomial.X e) • Pi.single w 1) := by
      rw [hM₁def]; exact Matrix.updateRow_comm M huw _ _
    rw [hstep, Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
    have hsub1 : (Matrix.updateRow (Matrix.updateRow M w (Pi.single u 1)) u (M u)).det = 0 := by
      apply Matrix.det_zero_of_row_eq huw
      rw [Matrix.updateRow_self, Matrix.updateRow_ne huw.symm, Matrix.updateRow_self, hMrowu]
    simp [hsub1]
  -- Step 4: det(Q) = -(1-A_bothDel).det
  -- Proof: column w of Q = (Pi.single u 1) + correction (correction(u)=correction(w)=0).
  -- det_updateCol_add: det(Q) = det(Q w→eu) + det(Q w→correction).
  -- Second term: row u all-zeros → det = 0.
  -- First term: Q w→eu = (1-A_bothDel).submatrix (swap u w) id.
  -- det = sign(swap u w) * det(1-A_bothDel) = -det(1-A_bothDel).
  have hdet_Q : (Matrix.updateRow (Matrix.updateRow M w (Pi.single u 1)) u
      (Pi.single w 1)).det = -(1 - adjMatrix (bothDel G u w)).det := by
    -- Abbreviate Q for clarity
    set Q := Matrix.updateRow (Matrix.updateRow M w (Pi.single u 1)) u
        (Pi.single w 1) with hQdef
    -- The correction function for column w beyond eu = Pi.single u 1
    set corr : Fin n → MvPolynomial (Sym2 (Fin n)) ℤ :=
      fun i => if i = u ∨ i = w then 0 else M i w with hcorrDef
    -- Decompose column w: Q(-,w) = Pi.single u 1 + corr
    have hcol_w : (fun i => Q i w) = Pi.single u 1 + corr := by
      funext i
      simp only [corr, Pi.add_apply, Pi.single_apply, Q, Matrix.updateRow_apply]
      by_cases hiu : i = u
      · simp [hiu, huw.symm]
      · by_cases hiw : i = w
        · simp [hiu, hiw]
        · simp [hiu, hiw, hMdef, Matrix.sub_apply, Matrix.one_apply,
                adjMatrix, Matrix.of_apply, vertDel_adj,
                show ¬(i = u ∨ i = w) from by simp [hiu, hiw]]
    -- Q = updateCol Q w (Pi.single u 1 + corr)
    have hQ_col : Q = Matrix.updateCol Q w (Pi.single u 1 + corr) := by
      funext i j
      simp only [Matrix.updateCol_apply]
      by_cases hj : j = w
      · simp only [hj, if_true]; exact congrFun hcol_w i
      · simp [hj]
    -- Split det via det_updateCol_add
    rw [hQ_col, Matrix.det_updateCol_add]
    -- Second term = 0: row u of (updateCol Q w corr) = all-zero
    have hterm2 : (Matrix.updateCol Q w corr).det = 0 := by
      apply Matrix.det_eq_zero_of_row_eq_zero u
      intro j
      simp only [Matrix.updateCol_apply]
      by_cases hj : j = w
      · simp [hj, hcorrDef]
      · simp only [if_neg hj, Q, Matrix.updateRow_self, Pi.single_apply,
                   if_neg (Ne.symm hj)]
    rw [hterm2, add_zero]
    -- Show updateCol Q w eu = (1-A_bothDel).submatrix (swap u w) id
    have hQ' : Matrix.updateCol Q w (Pi.single u 1 : Fin n → _) =
        (1 - adjMatrix (bothDel G u w)).submatrix (Equiv.swap u w) id := by
      funext i j
      simp only [Matrix.updateCol_apply, Matrix.submatrix_apply, id,
                 Matrix.sub_apply, Matrix.one_apply, adjMatrix, Matrix.of_apply,
                 bothDel, vertDel_adj]
      by_cases hj : j = w
      · -- col w: Pi.single u 1 vs (1-A_bothDel)(swap(u,w) i, w)
        simp only [hj, if_true, Pi.single_apply]
        by_cases hiu : i = u
        · simp [hiu, Equiv.swap_apply_left, huw.symm]
        · by_cases hiw : i = w
          · simp only [hiw, Equiv.swap_apply_right, huw, ne_eq, not_false_eq_true,
                        ↓reduceIte, false_and, if_false, not_true, and_false,
                        if_neg huw.symm, sub_zero]
          · simp [hiu, hiw, Equiv.swap_apply_of_ne_of_ne hiu hiw]
      · -- col j≠w: Q(i,j) vs (1-A_bothDel)(swap(u,w) i, j)
        simp only [if_neg hj]
        by_cases hiu : i = u
        · -- row u: Q(u,j)=Pi.single w 1 j = 0 (j≠w) vs (1-A_bothDel)(w,j)
          simp only [hiu, Equiv.swap_apply_left, Q, Matrix.updateRow_self, Pi.single_apply,
                if_neg hj, Matrix.sub_apply, Matrix.one_apply, adjMatrix, Matrix.of_apply,
                bothDel, vertDel_adj, ne_eq, huw.symm, not_false_eq_true,
                false_and, and_false, if_false, not_true, if_neg (Ne.symm hj), sub_zero]
        · by_cases hiw : i = w
          · -- row w: Q(w,j)=Pi.single u 1 j vs (1-A_bothDel)(u,j)
            simp only [hiw, Equiv.swap_apply_right, Matrix.sub_apply, Matrix.one_apply,
                  adjMatrix, Matrix.of_apply, bothDel, vertDel_adj,
                  ne_eq, huw, not_false_eq_true, not_true, false_and, and_false,
                  if_false, sub_zero]
            simp only [Q, Matrix.updateRow_ne huw.symm, Matrix.updateRow_self,
                  Pi.single_apply, eq_comm]
          · -- row i≠u,w: Q(i,j)=M(i,j) vs (1-A_bothDel)(i,j); both = (1-A_{G-u-w})(i,j)
            simp only [Equiv.swap_apply_of_ne_of_ne hiu hiw, Q,
                  Matrix.updateRow_ne hiu, Matrix.updateRow_ne hiw,
                  hMdef, Matrix.sub_apply, Matrix.one_apply, adjMatrix, Matrix.of_apply,
                  bothDel, vertDel_adj, ne_eq, hiu, hiw, hj, not_false_eq_true,
                  true_and, and_true]
            -- If simp leaves an iff goal, help with forward/backward
            try (constructor
                 · rintro ⟨hadj, hinu, hjnu⟩; exact ⟨hadj, hinu, hjnu, hiw, hj⟩
                 · rintro ⟨hadj, hinu, hjnu, _, _⟩; exact ⟨hadj, hinu, hjnu⟩)
    rw [hQ', Matrix.det_permute, Equiv.Perm.sign_swap huw]
    simp [Units.smul_def, smul_eq_mul]
  rw [hsimp1, hdet_M₁, hdet_cross, hdet_Q]
  simp only [bothDel]
  ring

end GraphCoprime

#print axioms GraphCoprime.fPoly_pendant
