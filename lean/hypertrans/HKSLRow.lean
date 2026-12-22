import HKSLSet
import HKSLGen

/-!
# The sets and multisets in `SL(n, ℤ)` and `GL(n, ℤ)`

The matrix `zz = 1 + 3 e_{0,7} + 9 e_{0,8} + 27 e_{0,9} + 81 e_{0,10}` and its products with elementary matrices have a good
first row.
-/

namespace HS

open Finset HK Matrix

noncomputable section

/-- The first row of `zz`. -/
def Rw (k : ℕ) : ℤ := if k = 0 then 1 else if k = 7 then 3 else if k = 8 then 9 else if k = 9 then 27 else
  if k = 10 then 81 else 0

lemma Rw_cases (k : ℕ) : (k = 0 ∧ Rw k = 1) ∨ (k = 7 ∧ Rw k = 3) ∨ (k = 8 ∧ Rw k = 9) ∨ (k = 9 ∧ Rw k = 27) ∨
    (k = 10 ∧ Rw k = 81) ∨ (k ≠ 0 ∧ k ≠ 7 ∧ k ≠ 8 ∧ k ≠ 9 ∧ k ≠ 10 ∧ Rw k = 0) := by
  unfold Rw
  split_ifs <;> omega

variable {r : ℕ}

/-- `zz` as a matrix. -/
def zm (r : ℕ) : Mt (7 + (4 + r)) := Matrix.of fun i j => if (i : ℕ) = 0 then Rw j else if i = j then 1 else 0

lemma det_zm (r : ℕ) : (zm r).det = 1 := by
  rw [det_of_upperTriangular]
  · refine prod_eq_one fun i _ => ?_
    change (if (i : ℕ) = 0 then Rw i else if i = i then 1 else 0) = 1
    by_cases h : (i : ℕ) = 0
    · rw [if_pos h, h]; rfl
    · rw [if_neg h, if_pos rfl]
  · intro i j hij
    have hij' : (j : ℕ) < i := hij
    change (if (i : ℕ) = 0 then Rw j else if i = j then 1 else 0) = 0
    rw [if_neg (by omega), if_neg (by rintro rfl; omega)]

lemma zm_row (j : Fin (7 + (4 + r))) : zm r i0 j = Rw j := rfl

lemma good_of_row {A : Mt (7 + (4 + r))} (f : ℕ → ℤ) (h : ∀ j : Fin (7 + (4 + r)), A i0 j = f j) (h0 : f 0 ≠ 0)
    (h1 : ∀ j < 4, f (7 + j) ≠ 0) (h2 : ∀ i < 4, ∀ j < 4, i < j → (f (7 + i)).natAbs ≠ (f (7 + j)).natAbs) : Good7 A := by
  refine ⟨⟨0, by rw [h]; exact h0⟩, fun j => by rw [h]; exact h1 j j.2, fun i j e => ?_⟩
  rw [h, h] at e
  rcases lt_trichotomy i j with l | l | l
  · exact absurd e (h2 i i.2 j j.2 l)
  · exact l
  · exact absurd e.symm (h2 j j.2 i i.2 l)

lemma good_zm : Good7 (zm r) := by
  refine good_of_row Rw zm_row (by decide) (by decide) (by decide)

lemma good_zm_E {a b : Fin (7 + (4 + r))} (h : a ≠ b) : Good7 (zm r * transvection a b 1) := by
  have hab : (a : ℕ) ≠ b := fun e => h (Fin.ext e)
  refine good_of_row (fun j => if j = (b : ℕ) then Rw j + Rw a else Rw j) (fun j => ?_) ?_ ?_ ?_
  · by_cases e : j = b
    · beta_reduce; rw [e, mul_transvection_apply_same, zm_row, zm_row, one_mul, if_pos rfl]
    · beta_reduce; rw [mul_transvection_apply_of_ne _ _ _ _ e, zm_row, if_neg fun e' => e (Fin.ext e')]
  · have := Rw_cases a
    have h1 : Rw 0 = 1 := rfl
    dsimp only
    split_ifs <;> omega
  · intro j hj
    have := Rw_cases a
    have h7 : Rw 7 = 3 := rfl
    have h8 : Rw 8 = 9 := rfl
    have h9 : Rw 9 = 27 := rfl
    have h10 : Rw 10 = 81 := rfl
    dsimp only
    interval_cases j <;> simp only [Nat.reduceAdd, h7, h8, h9, h10] <;> split_ifs <;> omega
  · intro i hi j hj hij
    have := Rw_cases a
    have h7 : Rw 7 = 3 := rfl
    have h8 : Rw 8 = 9 := rfl
    have h9 : Rw 9 = 27 := rfl
    have h10 : Rw 10 = 81 := rfl
    dsimp only
    interval_cases j <;> interval_cases i <;> simp only [Nat.reduceAdd, h7, h8, h9, h10] <;> split_ifs <;> omega

/-- `diag(-1, 1, ..., 1)`. -/
def Dm (n : ℕ) : Mt n := diagonal fun i => if (i : ℕ) = 0 then -1 else 1

lemma Dm_sq (n : ℕ) : Dm n * Dm n = 1 := by
  rw [Dm, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext i; split_ifs <;> rfl

lemma det_Dm (m : ℕ) : (Dm (m + 1)).det = -1 := by
  rw [Dm, det_diagonal, Fin.prod_univ_succ]; simp

/-- The same in `GL`. -/
def Dg (n : ℕ) : GL (Fin n) ℤ := ⟨Dm n, Dm n, Dm_sq n, Dm_sq n⟩

lemma good_zm_D : Good7 (zm r * Dm (7 + (4 + r))) := by
  refine good_of_row (fun j => Rw j * if j = 0 then -1 else 1) (fun j => ?_) (by decide) (by decide) (by decide)
  rw [Dm, mul_diagonal, zm_row]

/-! ### Finite generation -/

/-- The elementary matrices as a finite set. -/
def Efin (n : ℕ) : Finset (SpecialLinearGroup (Fin n) ℤ) :=
  univ.image fun p : {p : Fin n × Fin n // p.1 ≠ p.2} => Ec p.1.1 p.1.2 p.2 1

lemma mem_Efin {n : ℕ} {g : SpecialLinearGroup (Fin n) ℤ} : g ∈ Efin n ↔ g ∈ Eset n := by
  rw [Efin, mem_image]
  constructor
  · rintro ⟨p, _, rfl⟩; exact ⟨_, _, p.2, rfl⟩
  · rintro ⟨a, b, h, rfl⟩; exact ⟨⟨(a, b), h⟩, mem_univ _, rfl⟩

lemma closure_Efin (n : ℕ) : Subgroup.closure (Efin n : Set (SpecialLinearGroup (Fin n) ℤ)) = ⊤ := by
  rw [← closure_E n]; congr 1; ext g; exact mem_Efin

instance (n : ℕ) : Group.FG (SpecialLinearGroup (Fin n) ℤ) := Group.fg_def.2 ⟨Efin n, closure_Efin n⟩

/-- Generators of `GL`. -/
def Gfin (n : ℕ) : Finset (GL (Fin n) ℤ) := insert (Dg n) ((Efin n).image SpecialLinearGroup.toGL)

lemma mem_Gfin {n : ℕ} {g : GL (Fin n) ℤ} (hg : g ∈ Gfin n) :
    g = Dg n ∨ ∃ a b h, g = SpecialLinearGroup.toGL (Ec a b h 1) := by
  rcases mem_insert.1 hg with h | hg
  · exact .inl h
  · obtain ⟨g₁, hg₁, rfl⟩ := mem_image.1 hg
    obtain ⟨a, b, h, rfl⟩ := mem_Efin.1 hg₁
    exact .inr ⟨a, b, h, rfl⟩

lemma closure_Gfin (m : ℕ) : Subgroup.closure (Gfin (m + 1) : Set (GL (Fin (m + 1)) ℤ)) = ⊤ := by
  rw [← closure_GL (Dg (m + 1)) (det_Dm m), Gfin, coe_insert, coe_image]
  congr 3; ext g; exact mem_Efin

lemma fg_GL (m : ℕ) : Group.FG (GL (Fin (m + 1)) ℤ) := Group.fg_def.2 ⟨Gfin _, closure_Gfin m⟩

/-! ### Multisets, `n ≥ 7` -/

theorem SL_multi_mod {n : ℕ} (hn : 7 ≤ n) : ∃ S : Multiset (SpecialLinearGroup (Fin n) ℤ), S.map (·⁻¹) = S ∧
    Subgroup.closure {g | g ∈ S} = ⊤ ∧ ∀ j, cogrowthM S (8 * j + 5) ≡ 2 ^ 13 * cnt j [MOD 2 ^ 14] := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact multi_of_core (core_SL m)

theorem GL_multi_mod {n : ℕ} (hn : 7 ≤ n) : ∃ S : Multiset (GL (Fin n) ℤ), S.map (·⁻¹) = S ∧
    Subgroup.closure {g | g ∈ S} = ⊤ ∧ ∀ j, cogrowthM S (8 * j + 5) ≡ 2 ^ 13 * cnt j [MOD 2 ^ 14] := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  haveI : Group.FG (GL (Fin (7 + m)) ℤ) := by
    have := fg_GL (6 + m)
    rwa [show 6 + m + 1 = 7 + m by omega] at this
  exact multi_of_core (core_GL m)

/-! ### Sets, `n ≥ 11` -/

/-- The inclusion of `SL` in the matrices. -/
def vS (n : ℕ) : SpecialLinearGroup (Fin n) ℤ →* Mt n where
  toFun g := g.1
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The signed permutations in `SL`. -/
def κS (r : ℕ) : Kg →* SpecialLinearGroup (Fin (7 + (4 + r))) ℤ where
  toFun k := ⟨Pm r k, det_Pm r k⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' k l := Subtype.ext (map_mul _ k l)

theorem SL_set_mod {n : ℕ} (hn : 11 ≤ n) : ∃ S : Finset (SpecialLinearGroup (Fin n) ℤ), (∀ g ∈ S, g⁻¹ ∈ S) ∧
    Subgroup.closure (S : Set (SpecialLinearGroup (Fin n) ℤ)) = ⊤ ∧
    ∀ j, cogrowth S (8 * j + 5) ≡ 2 ^ 11 * cnt j [MOD 2 ^ 12] := by
  obtain ⟨r, rfl⟩ : ∃ r, n = 7 + (4 + r) := ⟨n - 11, by omega⟩
  refine set_of_core (vS _) (fun a b h => Subtype.ext h) (core_SL (4 + r)) (fun _ => rfl) (κS r) (fun _ => rfl)
    ⟨zm r, det_zm r⟩ good_zm (Efin _) ?_ (closure_Efin _)
  intro g hg
  obtain ⟨a, b, h, rfl⟩ := mem_Efin.1 hg
  exact good_zm_E h

theorem GL_set_mod {n : ℕ} (hn : 11 ≤ n) : ∃ S : Finset (GL (Fin n) ℤ), (∀ g ∈ S, g⁻¹ ∈ S) ∧
    Subgroup.closure (S : Set (GL (Fin n) ℤ)) = ⊤ ∧
    ∀ j, cogrowth S (8 * j + 5) ≡ 2 ^ 11 * cnt j [MOD 2 ^ 12] := by
  obtain ⟨r, rfl⟩ : ∃ r, n = 7 + (4 + r) := ⟨n - 11, by omega⟩
  refine set_of_core (Units.coeHom _) (fun a b h => Units.ext h) (core_GL (4 + r)) (fun _ => rfl)
    (SpecialLinearGroup.toGL.comp (κS r)) (fun _ => rfl) (SpecialLinearGroup.toGL ⟨zm r, det_zm r⟩) good_zm (Gfin _) ?_ ?_
  · intro g hg
    rw [map_mul]
    rcases mem_Gfin hg with h | ⟨a, b, h, h2⟩
    · rw [h]; exact good_zm_D
    · rw [h2]; exact good_zm_E h
  · have := closure_Gfin (6 + (4 + r))
    rwa [show 6 + (4 + r) + 1 = 7 + (4 + r) by omega] at this

end

end HS

#print axioms HS.SL_multi_mod
#print axioms HS.GL_multi_mod
#print axioms HS.SL_set_mod
#print axioms HS.GL_set_mod
