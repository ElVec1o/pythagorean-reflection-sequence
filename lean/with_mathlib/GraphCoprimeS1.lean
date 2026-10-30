import GraphCoprimeCore

/-!
GraphCoprimeS1: delSet and fPoly_eval_subgraph (Lemma S, step 1).
Generalises `fPoly_eval_zero_vertDel` in GraphCoprime.lean (same proof shape).
-/

namespace GraphCoprime

open Classical MvPolynomial

/-- H with all edges at vertices of S removed (S vertices become isolated). -/
def delSet {n : ℕ} (H : SimpleGraph (Fin n)) (S : Finset (Fin n)) : SimpleGraph (Fin n) :=
  { Adj := fun i j => H.Adj i j ∧ i ∉ S ∧ j ∉ S
    symm := fun {i j} h => ⟨H.symm h.1, h.2.2, h.2.1⟩
    loopless := ⟨fun v h => H.loopless.irrefl v h.1⟩ }

@[simp] theorem delSet_adj {n : ℕ} (H : SimpleGraph (Fin n)) (S : Finset (Fin n)) (i j : Fin n) :
    (delSet H S).Adj i j ↔ H.Adj i j ∧ i ∉ S ∧ j ∉ S := Iff.rfl

/-- The hom sending every variable incident to S to 0, others fixed. -/
noncomputable def psiS {n : ℕ} (S : Finset (Fin n)) :
    MvPolynomial (Sym2 (Fin n)) ℤ →+* MvPolynomial (Sym2 (Fin n)) ℤ :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun e => if ∃ s ∈ S, s ∈ e then 0 else MvPolynomial.X e)

theorem psiS_X {n : ℕ} (S : Finset (Fin n)) (e : Sym2 (Fin n)) :
    psiS S (MvPolynomial.X e) = if ∃ s ∈ S, s ∈ e then 0 else MvPolynomial.X e := by
  simp [psiS, MvPolynomial.eval₂Hom_X']

theorem fPoly_eval_subgraph {n : ℕ} (H : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    psiS S (fPoly H) = fPoly (delSet H S) := by
  have hmap : (1 - adjMatrix H).map (psiS S) = 1 - adjMatrix (delSet H S) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply, adjMatrix, Matrix.of_apply,
               delSet_adj, map_sub, map_one, map_zero, apply_ite (psiS S), psiS_X]
    by_cases h1 : H.Adj i j
    · simp only [h1, if_true, true_and]
      have hiff : (∃ s ∈ S, s ∈ s(i, j)) ↔ ¬(i ∉ S ∧ j ∉ S) := by
        constructor
        · rintro ⟨s, hs, hm⟩ ⟨hi, hj⟩
          rcases Sym2.mem_iff.mp hm with rfl | rfl
          · exact hi hs
          · exact hj hs
        · intro h
          by_cases hi : i ∈ S
          · exact ⟨i, hi, Sym2.mem_mk_left _ _⟩
          · have hj : j ∈ S := by
              by_contra hj; exact h ⟨hi, hj⟩
            exact ⟨j, hj, Sym2.mem_mk_right _ _⟩
      by_cases h2 : ∃ s ∈ S, s ∈ s(i, j)
      · have hn : ¬(i ∉ S ∧ j ∉ S) := hiff.mp h2
        simp only [if_pos h2, if_neg hn]
      · have hn : (i ∉ S ∧ j ∉ S) := by
          by_contra h; exact h2 (hiff.mpr h)
        simp only [if_neg h2, if_pos hn]
    · simp only [h1, if_false, false_and]
  calc psiS S (fPoly H)
      = ((1 - adjMatrix H).map (psiS S)).det := by simp [fPoly, RingHom.map_det]
    _ = (1 - adjMatrix (delSet H S)).det := by rw [hmap]
    _ = fPoly (delSet H S) := by simp [fPoly]

end GraphCoprime

#print axioms GraphCoprime.fPoly_eval_subgraph
