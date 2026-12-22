import HKBlocks

/-!
# Words equal to 1 in the first four blocks
-/

namespace HK

open Matrix Finset

/-- The word is 1 in the first four blocks. -/
def full (u : List Lt) : Prop := (u.map mat80).prod = 1

lemma toFin_mul {a b d : ℕ} (A B : Matrix ((Fin a ⊕ Fin b) ⊕ Fin d) ((Fin a ⊕ Fin b) ⊕ Fin d) ℤ) :
    toFin A * toFin B = toFin (A * B) := submatrix_mul_equiv _ _ _ _ _

lemma toFin_one {a b d : ℕ} : toFin (1 : Matrix ((Fin a ⊕ Fin b) ⊕ Fin d) ((Fin a ⊕ Fin b) ⊕ Fin d) ℤ) = 1 :=
  submatrix_one_equiv _

lemma toFin_eq_one {a b d : ℕ} {A : Matrix ((Fin a ⊕ Fin b) ⊕ Fin d) ((Fin a ⊕ Fin b) ⊕ Fin d) ℤ} :
    toFin A = 1 ↔ A = 1 := by
  refine ⟨fun h => ?_, fun h => by rw [h, toFin_one]⟩
  rw [← toFin_one] at h
  have := congrArg (fun M => M.submatrix ((finSumFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv)
    ((finSumFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv)) h
  simpa only [toFin, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id] using this

lemma prod_toFin {α : Type*} {a b d : ℕ} (A : α → Matrix ((Fin a ⊕ Fin b) ⊕ Fin d) ((Fin a ⊕ Fin b) ⊕ Fin d) ℤ)
    (u : List α) : (u.map fun x => toFin (A x)).prod = toFin (u.map A).prod := by
  induction u with
  | nil => simp [toFin_one]
  | cons x u ih => simp only [List.map_cons, List.prod_cons, ih, toFin_mul]

lemma full_iff (u : List Lt) : full u ↔ (∀ i, (u.map (eqBlk (eqs i))).prod = 1) ∧ (u.map sixBlk).prod = 1 ∧
    (u.map heisBlk).prod = 1 ∧ (u.map sgnBlk).prod = 1 := by
  rw [full, show mat80 = fun x => mat80 x from rfl]
  unfold mat80
  simp only [prod_dsum, dsum_eq_one, prod_toFin, toFin_eq_one, Fin.forall_fin_succ, Fin.succ_zero_eq_one]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    exact ⟨⟨h0, h1, h2, h3, h4, fun i => i.elim0⟩, h5, h6, h7⟩
  · rintro ⟨⟨h0, h1, h2, h3, h4, -⟩, h5, h6, h7⟩
    exact ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩

/-! ### Blocks 3 and 4 -/

lemma heis_prod (u : List Lt) : (u.map heisBlk).prod = !![1, (hz u).1, (hz u).2.2; 0, 1, (hz u).2.1; 0, 0, 1] := by
  induction u with
  | nil => ext i j; fin_cases i <;> fin_cases j <;> rfl
  | cons x u ih =>
    rw [List.map_cons, List.prod_cons, ih]
    rcases x with i | ⟨k, e⟩
    · simp [heisBlk, hz]
    · fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [heisBlk, hz, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

lemma heis_one {u : List Lt} : (u.map heisBlk).prod = 1 ↔ hz u = (0, 0, 0) := by
  rw [heis_prod]
  constructor
  · intro h
    have h1 := congrFun (congrFun h 0) 1
    have h2 := congrFun (congrFun h 0) 2
    have h3 := congrFun (congrFun h 1) 2
    simp at h1 h2 h3
    exact Prod.ext h1 (Prod.ext h3 h2)
  · intro h
    rw [h]; ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma sgn_prod (u : List Lt) : (u.map sgnBlk).prod 0 0 = (-1) ^ (u.length - u.countP (isK 2)) := by
  induction u with
  | nil => simp
  | cons x u ih =>
    have hle : u.countP (isK 2) ≤ u.length := List.countP_le_length
    rw [List.map_cons, List.prod_cons, Matrix.mul_apply, Fin.sum_univ_one, ih, List.length_cons, List.countP_cons]
    have key : ∀ k : Fin 3, k = 2 ∨ k ≠ 2 := fun k => em _
    rcases x with i | ⟨k, e⟩
    · rw [show u.length + 1 - (u.countP (isK 2) + if isK 2 (.inl i : Lt) = true then 1 else 0) =
        (u.length - u.countP (isK 2)) + 1 by simp [isK]; omega, pow_succ']
      simp [sgnBlk]
    · rcases key k with rfl | hk
      · rw [show u.length + 1 - (u.countP (isK 2) + if isK 2 (.inr (2, e) : Lt) = true then 1 else 0) =
          (u.length - u.countP (isK 2)) by simp [isK]]
        simp [sgnBlk]
      · rw [show u.length + 1 - (u.countP (isK 2) + if isK 2 (.inr (k, e) : Lt) = true then 1 else 0) =
          (u.length - u.countP (isK 2)) + 1 by simp [isK, hk]; omega, pow_succ']
        simp [sgnBlk, hk]

lemma sgn_one {u : List Lt} : (u.map sgnBlk).prod = 1 ↔ Even (u.length - u.countP (isK 2)) := by
  rw [← neg_one_pow_eq_one_iff_even (R := ℤ) (by norm_num), ← sgn_prod]
  constructor
  · intro h; rw [h]; rfl
  · intro h; ext i j; fin_cases i; fin_cases j; exact h

end HK
