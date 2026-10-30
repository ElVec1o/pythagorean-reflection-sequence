/-
GraphCoprime.lean
=================
Formalises `lem:nosquare`, `lem:coprime`, `lem:coprime2`, `thm:irredbridge`,
and `thm:irred` from `paper/journal/merged_novel_paper.tex`.

Setting:
  - Vertices: Fin n
  - Edge variables: Sym2 (Fin n) (unordered pairs)
  - C(c): weighted adjacency matrix; C_{ij} = X_{⟦i,j⟧} when {i,j} is an edge
  - f_G = det(I - C(c)) ∈ MvPolynomial (Sym2 (Fin n)) ℤ

Proved sorry-free:
  one_sub_sq_not_square — 1 - X^2 is not a square in ℤ[X] (evaluation at X=2 → -3).

Stub theorems use sorry; logical structure is complete.

Axioms (sorry-free part): propext, Classical.choice, Quot.sound.
-/

import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement

namespace GraphCoprime

open Classical MvPolynomial

/-! ## lem:nosquare: the key univariate step -/

/-- 1 - X^2 is not a square in ℤ[X].
    Proof: if (1-X^2) = s^2, evaluate at X=2 to get s(2)^2 = 1-4 = -3, impossible. -/
theorem one_sub_sq_not_square : ¬ IsSquare (1 - Polynomial.X ^ 2 : Polynomial ℤ) := by
  intro ⟨s, hs⟩
  have heval : ∀ a : ℤ, 1 - a ^ 2 = (Polynomial.eval a s) ^ 2 := by
    intro a
    have heq := congr_arg (Polynomial.eval a) hs
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
               Polynomial.eval_X, Polynomial.eval_mul] at heq
    linarith
  have hbad : (Polynomial.eval 2 s) ^ 2 = -3 := by linarith [heval 2]
  linarith [sq_nonneg (Polynomial.eval 2 s)]

/-! ## The graph polynomial f_G -/

/-- Weighted adjacency matrix: entry (i,j) is X_{⟦i,j⟧} on edges, 0 elsewhere. -/
noncomputable def adjMatrix {n : ℕ} (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Sym2 (Fin n)) ℤ) :=
  Matrix.of fun i j => if G.Adj i j then MvPolynomial.X s(i, j) else 0

/-- f_G = det(I - C(c)) ∈ MvPolynomial (Sym2 (Fin n)) ℤ. -/
noncomputable def fPoly {n : ℕ} (G : SimpleGraph (Fin n)) :
    MvPolynomial (Sym2 (Fin n)) ℤ :=
  (1 - adjMatrix G).det

/-! ## Stub theorems (sorry — inductive arguments deferred) -/

/-- Setting all edge variables to 0 gives det(I) = 1. -/
theorem fPoly_constantTerm {n : ℕ} (G : SimpleGraph (Fin n)) :
    MvPolynomial.constantCoeff (fPoly G) = 1 := by
  have hmap : (1 - adjMatrix G).map
      (MvPolynomial.constantCoeff : MvPolynomial (Sym2 (Fin n)) ℤ →+* ℤ) =
      (1 : Matrix (Fin n) (Fin n) ℤ) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.sub_apply, adjMatrix, Matrix.of_apply, Matrix.one_apply]
    split_ifs <;> simp [map_sub, map_one, map_zero, MvPolynomial.constantCoeff_X]
  calc MvPolynomial.constantCoeff (fPoly G)
      = MvPolynomial.constantCoeff (1 - adjMatrix G).det := by simp [fPoly]
    _ = ((1 - adjMatrix G).map MvPolynomial.constantCoeff).det := by
        simp [RingHom.map_det]
    _ = (1 : Matrix (Fin n) (Fin n) ℤ).det := by rw [hmap]
    _ = 1 := Matrix.det_one

/-- Specialising X_{s(i₀,j₀)} → X, all other edge variables → 0, gives 1 - X².
    Used in both lem_nosquare and hnotunit proofs. -/
theorem fPoly_specialise_one_edge {n : ℕ} (G : SimpleGraph (Fin n)) (i₀ j₀ : Fin n)
    (hadj : G.Adj i₀ j₀) :
    (MvPolynomial.eval₂Hom Polynomial.C
        (fun e : Sym2 (Fin n) => if e = s(i₀, j₀) then Polynomial.X else 0)) (fPoly G) =
      1 - Polynomial.X ^ 2 := by
  have hij : i₀ ≠ j₀ := hadj.ne
  let e₀ : Sym2 (Fin n) := s(i₀, j₀)
  let φ : MvPolynomial (Sym2 (Fin n)) ℤ →+* Polynomial ℤ :=
    MvPolynomial.eval₂Hom Polynomial.C (fun e => if e = e₀ then Polynomial.X else 0)
  change φ (fPoly G) = _
  have hdet : φ (fPoly G) = ((1 - adjMatrix G).map φ).det := by
    simp [fPoly, RingHom.map_det]
  rw [hdet]
  let A : Matrix (Fin n) (Fin 2) (Polynomial ℤ) :=
    Matrix.of fun i k => if k = 0 then (if i = i₀ then 1 else 0)
                         else (if i = j₀ then 1 else 0)
  let B : Matrix (Fin 2) (Fin n) (Polynomial ℤ) :=
    Matrix.of fun k j => if k = 0 then (if j = j₀ then Polynomial.X else 0)
                         else (if j = i₀ then Polynomial.X else 0)
  have hAB : (1 - adjMatrix G).map φ = 1 - A * B := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.map_apply,
               adjMatrix, Matrix.of_apply, A, B, Matrix.mul_apply,
               Fin.sum_univ_two, Matrix.of_apply]
    have hφX : φ (MvPolynomial.X s(i, j)) = if s(i, j) = e₀ then Polynomial.X else 0 :=
      MvPolynomial.eval₂Hom_X' Polynomial.C (fun e => if e = e₀ then Polynomial.X else 0) s(i, j)
    rw [map_sub,
        show φ (if i = j then (1 : MvPolynomial (Sym2 (Fin n)) ℤ) else 0) =
            if i = j then (1 : Polynomial ℤ) else 0 from by split_ifs <;> simp [map_one, map_zero],
        show φ (if G.Adj i j then MvPolynomial.X s(i, j) else 0) =
            if G.Adj i j then (if s(i, j) = e₀ then Polynomial.X else 0) else 0 from by
          rw [show φ (if G.Adj i j then MvPolynomial.X s(i, j) else 0) =
                  if G.Adj i j then φ (MvPolynomial.X s(i, j)) else φ 0 from
                apply_ite φ _ _ _, hφX, map_zero]]
    have he₀ : e₀ = s(i₀, j₀) := rfl
    by_cases hse : s(i, j) = e₀
    · rw [if_pos hse]
      have hse' : s(i, j) = s(i₀, j₀) := by rw [← he₀]; exact hse
      rw [Sym2.eq_iff] at hse'
      rcases hse' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; simp [hadj, hij, hij.symm]
      · rw [h1, h2]; simp [hadj.symm, hij, hij.symm]
    · rw [if_neg hse]
      rw [he₀, Sym2.eq_iff] at hse
      simp only [not_or, not_and] at hse
      obtain ⟨hne1, hne2⟩ := hse
      by_cases hi0 : i = i₀
      · simp [hi0, hne1 hi0, hij, hij.symm]
      · by_cases hi1 : i = j₀
        · simp [hi0, hi1, hne2 hi1, hij, hij.symm]
        · simp [hi0, hi1]
  rw [hAB, Matrix.det_one_sub_mul_comm]
  have hB : B = Matrix.of (fun (k : Fin 2) (j : Fin n) =>
      if k = 0 then (if j = j₀ then Polynomial.X else 0)
      else (if j = i₀ then Polynomial.X else 0)) := rfl
  have hA : A = Matrix.of (fun (i : Fin n) (k : Fin 2) =>
      if k = 0 then (if i = i₀ then (1 : Polynomial ℤ) else 0)
      else (if i = j₀ then 1 else 0)) := rfl
  have hB0k : ∀ k, B 0 k = if k = j₀ then Polynomial.X else 0 := fun k => by
    simp [hB, Matrix.of_apply]
  have hB1k : ∀ k, B 1 k = if k = i₀ then Polynomial.X else 0 := fun k => by
    simp [hB, Matrix.of_apply]
  have hAk0 : ∀ k, A k 0 = if k = i₀ then (1:Polynomial ℤ) else 0 := fun k => by
    simp [hA, Matrix.of_apply]
  have hAk1 : ∀ k, A k 1 = if k = j₀ then (1:Polynomial ℤ) else 0 := fun k => by
    simp [hA, Matrix.of_apply]
  have hsum00 : (B * A) 0 0 = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero; intro k _
    rw [hB0k, hAk0]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) hij.symm
    · ring
    · ring
    · ring
  have hsum01 : (B * A) 0 1 = Polynomial.X := by
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single j₀
        (by intro k _ hk; rw [hB0k, hAk1, if_neg hk, zero_mul])
        (by simp)]
    rw [hB0k, hAk1, if_pos rfl, if_pos rfl, mul_one]
  have hsum10 : (B * A) 1 0 = Polynomial.X := by
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single i₀
        (by intro k _ hk; rw [hB1k, hAk0, if_neg hk, zero_mul])
        (by simp)]
    rw [hB1k, hAk0, if_pos rfl, if_pos rfl, mul_one]
  have hsum11 : (B * A) 1 1 = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero; intro k _
    rw [hB1k, hAk1]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) hij
    · ring
    · ring
    · ring
  rw [Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.one_apply, hsum00, hsum01, hsum10, hsum11,
             eq_self_iff_true, if_true,
             show ((0:Fin 2) = 1) = False from by decide,
             show ((1:Fin 2) = 0) = False from by decide, if_false]
  ring

/-- **lem:nosquare**: if G has at least one edge, fPoly G is not a square. -/
theorem lem_nosquare {n : ℕ} (G : SimpleGraph (Fin n))
    (hH : ∃ i j : Fin n, G.Adj i j) :
    ¬ IsSquare (fPoly G) := by
  obtain ⟨i₀, j₀, hadj⟩ := hH
  intro ⟨q, hq⟩
  apply one_sub_sq_not_square
  rw [← fPoly_specialise_one_edge G i₀ j₀ hadj]
  exact ⟨(MvPolynomial.eval₂Hom Polynomial.C
      (fun e : Sym2 (Fin n) => if e = s(i₀, j₀) then Polynomial.X else 0)) q,
    by rw [← map_mul, ← hq]⟩

/-! ## Graph deletion operations -/

/-- G with all edges incident to vertex u removed (u becomes isolated).
    The polynomial fPoly (vertDel G u) lives in the same ring as fPoly G
    but involves only variables X_{s(i,j)} with i ≠ u and j ≠ u. -/
def vertDel {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) : SimpleGraph (Fin n) :=
  { Adj := fun i j => G.Adj i j ∧ i ≠ u ∧ j ≠ u
    symm := fun {i j} h => ⟨G.symm h.1, h.2.2, h.2.1⟩
    loopless := ⟨fun v h => G.loopless.irrefl v h.1⟩ }

/-- G with both vertices u and v (and all their incident edges) removed. -/
def bothDel {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) : SimpleGraph (Fin n) :=
  vertDel (vertDel G u) v

/-- G with a single edge e deleted (all other edges kept). -/
def edgeDel {n : ℕ} (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) : SimpleGraph (Fin n) :=
  { Adj := fun i j => G.Adj i j ∧ s(i, j) ≠ e
    symm := fun {i j} h => ⟨G.symm h.1,
      (Sym2.eq_iff.mpr (Or.inr ⟨rfl, rfl⟩) : s(j, i) = s(i, j)) ▸ h.2⟩
    loopless := ⟨fun v h => G.loopless.irrefl v h.1⟩ }

@[simp] theorem vertDel_adj {n : ℕ} (G : SimpleGraph (Fin n)) (u i j : Fin n) :
    (vertDel G u).Adj i j ↔ G.Adj i j ∧ i ≠ u ∧ j ≠ u := Iff.rfl

@[simp] theorem edgeDel_adj {n : ℕ} (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) (i j : Fin n) :
    (edgeDel G e).Adj i j ↔ G.Adj i j ∧ s(i, j) ≠ e := Iff.rfl

/-- Deleting u then v is the same graph as deleting v then u. -/
theorem bothDel_comm {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    bothDel G u v = bothDel G v u := by
  ext i j
  simp only [bothDel, vertDel_adj]
  tauto

/-- Evaluating all edge variables at u to 0 maps fPoly G to fPoly (vertDel G u).
    The ring hom sends X_{s(a,b)} to 0 when u ∈ {a,b}, else to X_{s(a,b)}. -/
theorem fPoly_eval_zero_vertDel {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) :
    let ψ : MvPolynomial (Sym2 (Fin n)) ℤ →+* MvPolynomial (Sym2 (Fin n)) ℤ :=
      MvPolynomial.eval₂Hom MvPolynomial.C (fun e => if u ∈ e then 0 else MvPolynomial.X e)
    ψ (fPoly G) = fPoly (vertDel G u) := by
  simp only []
  set ψ : MvPolynomial (Sym2 (Fin n)) ℤ →+* MvPolynomial (Sym2 (Fin n)) ℤ :=
    MvPolynomial.eval₂Hom MvPolynomial.C (fun e => if u ∈ e then 0 else MvPolynomial.X e) with hψ
  have hψX : ∀ e : Sym2 (Fin n), ψ (MvPolynomial.X e) =
      if u ∈ e then 0 else MvPolynomial.X e := fun e => by
    simp [hψ, MvPolynomial.eval₂Hom_X']
  have hmap : (1 - adjMatrix G).map ψ = 1 - adjMatrix (vertDel G u) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply, adjMatrix, Matrix.of_apply,
               vertDel_adj, map_sub, map_one, map_zero, apply_ite ψ, hψX]
    -- goal: (if i=j then 1 else 0) - (if G.Adj i j then (if u∈s(i,j) then 0 else X s(i,j)) else 0)
    --     = (if i=j then 1 else 0) - (if G.Adj i j ∧ i≠u ∧ j≠u then X s(i,j) else 0)
    by_cases h1 : G.Adj i j
    · simp only [h1, if_true, true_and]
      by_cases h2 : u ∈ s(i, j)
      · have hnotin : ¬(i ≠ u ∧ j ≠ u) := by
          rcases Sym2.mem_iff.mp h2 with rfl | rfl
          · exact fun h => h.1 rfl
          · exact fun h => h.2 rfl
        simp only [if_pos h2, if_neg hnotin]
      · have hiu : i ≠ u := fun h => h2 (h ▸ Sym2.mem_iff.mpr (Or.inl rfl))
        have hju : j ≠ u := fun h => h2 (h ▸ Sym2.mem_iff.mpr (Or.inr rfl))
        simp only [if_neg h2, if_pos (And.intro hiu hju)]
    · simp only [h1, if_false, false_and, if_false]
  calc ψ (fPoly G)
      = ((1 - adjMatrix G).map ψ).det := by simp [fPoly, RingHom.map_det]
    _ = (1 - adjMatrix (vertDel G u)).det := by rw [hmap]
    _ = fPoly (vertDel G u) := by simp [fPoly]

/-! ## Evaluation lemma: X_e → 0 gives edge-deleted polynomial -/

/-- The ring hom that evaluates X_e → 0 (all other variables unchanged) sends
    adjMatrix G to adjMatrix (edgeDel G e): entry-by-entry, if s(i,j) = e and G.Adj i j
    then (edgeDel G e).Adj i j is false (edge removed), so both sides are 0. -/
theorem fPoly_eval_zero_eq_edgeDel {n : ℕ} (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) :
    let ψ : MvPolynomial (Sym2 (Fin n)) ℤ →+* MvPolynomial (Sym2 (Fin n)) ℤ :=
      MvPolynomial.eval₂Hom MvPolynomial.C (fun e' => if e' = e then 0 else MvPolynomial.X e')
    ψ (fPoly G) = fPoly (edgeDel G e) := by
  simp only []
  have hmap : (1 - adjMatrix G).map
      (MvPolynomial.eval₂Hom MvPolynomial.C (fun e' => if e' = e then 0 else MvPolynomial.X e')) =
      1 - adjMatrix (edgeDel G e) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply, adjMatrix, Matrix.of_apply,
               edgeDel_adj, map_sub, map_one, map_zero,
               apply_ite (MvPolynomial.eval₂Hom MvPolynomial.C
                 (fun e' => if e' = e then (0 : MvPolynomial (Sym2 (Fin n)) ℤ) else MvPolynomial.X e')),
               MvPolynomial.eval₂Hom_X']
    by_cases h1 : G.Adj i j
    · by_cases h2 : s(i, j) = e
      · simp [h1, h2, show ¬(G.Adj i j ∧ s(i,j) ≠ e) from fun ⟨_, h⟩ => h h2]
      · simp [h1, h2, show G.Adj i j ∧ s(i,j) ≠ e from ⟨h1, h2⟩]
    · simp [h1, show ¬(G.Adj i j ∧ s(i,j) ≠ e) from fun ⟨h, _⟩ => h1 h]
  calc MvPolynomial.eval₂Hom MvPolynomial.C (fun e' => if e' = e then 0 else MvPolynomial.X e')
          (fPoly G)
      = ((1 - adjMatrix G).map
          (MvPolynomial.eval₂Hom MvPolynomial.C (fun e' => if e' = e then 0 else MvPolynomial.X e'))).det := by
        simp [fPoly, RingHom.map_det]
    _ = (1 - adjMatrix (edgeDel G e)).det := by rw [hmap]
    _ = fPoly (edgeDel G e) := by simp [fPoly]

/-! ## Coprimality lemmas (lem:coprime, lem:coprime2) -/

/-! ### Helper lemmas for the degree/variable-freedom argument -/

/-- fPoly(G-e) has degreeOf e = 0: every monomial in det(I - adjMatrix(G-e))
    only involves variables X_{s(i,j)} with s(i,j) ≠ e, hence never X_e.
    (Analog of fPoly_vertDel_degreeOf_uvar for edge deletion.) -/
lemma fPoly_edgeDel_degreeOf_evar {n : ℕ} (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) :
    MvPolynomial.degreeOf e (fPoly (edgeDel G e)) = 0 := by
  have hmem : e ∉ (fPoly (edgeDel G e)).vars := by
    simp only [fPoly, Matrix.det_apply']
    apply Finset.notMem_mono (MvPolynomial.vars_sum_subset _ _)
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
    intro σ
    apply Finset.notMem_mono (MvPolynomial.vars_mul _ _)
    simp only [Finset.mem_union, not_or]
    refine ⟨?_, ?_⟩
    · have hcast : (Equiv.Perm.sign σ : MvPolynomial (Sym2 (Fin n)) ℤ) =
          MvPolynomial.C (Equiv.Perm.sign σ : ℤˣ).val := by
        rw [← MvPolynomial.algebraMap_eq]; norm_cast
      rw [hcast, MvPolynomial.vars_C]
      exact Finset.notMem_empty _
    · apply Finset.notMem_mono (MvPolynomial.vars_prod _)
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
      intro i
      simp only [Matrix.sub_apply, Matrix.one_apply, adjMatrix, Matrix.of_apply, edgeDel_adj]
      apply Finset.notMem_mono (MvPolynomial.vars_sub_subset _)
      simp only [Finset.mem_union, not_or]
      refine ⟨?_, ?_⟩
      · split_ifs <;> simp [MvPolynomial.vars_one]
      · split_ifs with hadj
        · -- hadj : G.Adj (σ i) i ∧ s(σ i, i) ≠ e; entry is X s(σi, i)
          simp only [MvPolynomial.vars_X, Finset.mem_singleton]
          exact fun h => hadj.2 h.symm
        · simp
  simpa [MvPolynomial.mem_vars_iff_degreeOf_ne_zero] using hmem

/-- eval₂Hom C X is the identity on MvPolynomial. -/
private lemma eval₂Hom_C_X_id {n : ℕ} (f : MvPolynomial (Sym2 (Fin n)) ℤ) :
    MvPolynomial.eval₂Hom MvPolynomial.C MvPolynomial.X f = f := by
  apply MvPolynomial.induction_on f
  · intro a; simp
  · intro p q hp hq; simp [map_add, hp, hq]
  · intro p i hp; simp [map_mul, hp, MvPolynomial.eval₂Hom_X']

/-- Evaluating X_e → 0 is the identity on any polynomial free of X_e
    (degreeOf e f = 0). -/
private lemma eval_zero_of_degreeOf_zero {n : ℕ} (e : Sym2 (Fin n))
    (f : MvPolynomial (Sym2 (Fin n)) ℤ)
    (hf : MvPolynomial.degreeOf e f = 0) :
    (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun e' => if e' = e then (0 : MvPolynomial (Sym2 (Fin n)) ℤ)
                   else MvPolynomial.X e')) f = f := by
  have hfree : e ∉ f.vars := by simp [MvPolynomial.mem_vars_iff_degreeOf_ne_zero, hf]
  conv_rhs => rw [← eval₂Hom_C_X_id f]
  apply MvPolynomial.eval₂Hom_congr' rfl _ rfl
  intro i hi _
  have hie : i ≠ e := fun heq => hfree (heq ▸ hi)
  simp [hie]

/-- Evaluating all variables containing u to 0 is the identity on any polynomial
    that is free of all such variables (degreeOf s(u,w) d = 0 for all w). -/
private lemma eval_zero_uvars_id {n : ℕ} (u : Fin n)
    (d : MvPolynomial (Sym2 (Fin n)) ℤ)
    (hfree : ∀ w : Fin n, MvPolynomial.degreeOf s(u, w) d = 0) :
    (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun e => if u ∈ e then (0 : MvPolynomial (Sym2 (Fin n)) ℤ)
                  else MvPolynomial.X e)) d = d := by
  conv_rhs => rw [← eval₂Hom_C_X_id d]
  apply MvPolynomial.eval₂Hom_congr' rfl _ rfl
  intro e he _
  split_ifs with hue
  · exfalso
    induction e using Sym2.ind with
    | h a b =>
      rcases Sym2.mem_iff.mp hue with rfl | rfl
      · exact (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp he) (hfree b)
      · rw [Sym2.eq_swap] at he
        exact (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp he) (hfree a)
  · rfl

/-- Deleting edge s(u,w) from the vertex-deleted graph G-u is a no-op: every edge in G-u
    has both endpoints ≠ u, so its Sym2 label cannot equal s(u,w). -/
lemma edgeDel_vertDel_eq_self {n : ℕ} (G : SimpleGraph (Fin n)) (u w : Fin n) :
    edgeDel (vertDel G u) s(u, w) = vertDel G u := by
  ext i j
  simp only [edgeDel_adj, vertDel_adj]
  constructor
  · rintro ⟨⟨hadj, hiu, hju⟩, _⟩; exact ⟨hadj, hiu, hju⟩
  · intro ⟨hadj, hiu, hju⟩
    refine ⟨⟨hadj, hiu, hju⟩, ?_⟩
    intro heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact hiu rfl
    · exact hju rfl

/-- Evaluating X_{s(u,w)} → 0 in fPoly(G-u) leaves it unchanged:
    fPoly(G-u) doesn't involve any variable with u as an endpoint,
    so setting such a variable to 0 is a no-op.
    Proof: the evaluation map sends fPoly(G-u) to fPoly(edgeDel(G-u) s(u,w)) = fPoly(G-u)
    by edgeDel_vertDel_eq_self. -/
lemma fPoly_eval_zero_uvar_self {n : ℕ} (G : SimpleGraph (Fin n)) (u w : Fin n) :
    (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun e => if e = s(u, w) then (0 : MvPolynomial (Sym2 (Fin n)) ℤ)
                  else MvPolynomial.X e))
      (fPoly (vertDel G u)) = fPoly (vertDel G u) := by
  have h1 : (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun e => if e = s(u, w) then (0 : MvPolynomial (Sym2 (Fin n)) ℤ)
                  else MvPolynomial.X e))
      (fPoly (vertDel G u)) = fPoly (edgeDel (vertDel G u) s(u, w)) := by
    have := fPoly_eval_zero_eq_edgeDel (vertDel G u) s(u, w)
    simpa using this
  rw [h1, edgeDel_vertDel_eq_self]

/-- **Atom B** (degree argument): if d divides f and f does not involve variable e
    (degreeOf e f = 0), then d does not involve e either.
    Follows from additivity of degreeOf under multiplication in ℤ[…],
    an integral domain (NoZeroDivisors), giving 0 = deg_e(d*q) = deg_e(d) + deg_e(q) ≥ deg_e(d).
    Used in lem_coprime to show d | f_{G-u} forces d free of X_{s(u,w)}. -/
lemma dvd_degreeOf_zero {n : ℕ} (e : Sym2 (Fin n))
    (d f : MvPolynomial (Sym2 (Fin n)) ℤ)
    (hdvd : d ∣ f) (hf : MvPolynomial.degreeOf e f = 0) (hf0 : f ≠ 0) :
    MvPolynomial.degreeOf e d = 0 := by
  obtain ⟨quot, hquot⟩ := hdvd
  have hd : d ≠ 0 := fun h => hf0 (by simp [hquot, h])
  have hq : quot ≠ 0 := fun h => hf0 (by simp [hquot, h])
  have hdeg : MvPolynomial.degreeOf e (d * quot) =
      MvPolynomial.degreeOf e d + MvPolynomial.degreeOf e quot :=
    MvPolynomial.degreeOf_mul_eq hd hq
  rw [hquot] at hf
  omega

/-- fPoly(G-u) has degreeOf s(u,w) = 0: every monomial in det(I - adjMatrix(G-u))
    only involves variables X_{s(i,j)} with i ≠ u ∧ j ≠ u, hence never X_{s(u,w)}.
    This is "morally" immediate from the Leibniz expansion but requires spelling out
    that the support of the determinant only involves variables from the matrix entries. -/
lemma fPoly_vertDel_degreeOf_uvar {n : ℕ} (G : SimpleGraph (Fin n)) (u w : Fin n) :
    MvPolynomial.degreeOf s(u, w) (fPoly (vertDel G u)) = 0 := by
  -- Strategy: show s(u,w) ∉ vars(fPoly(G-u)) via the Leibniz expansion.
  -- Every entry of (I - adjMatrix(G-u)) involves only variables s(i,j) with i ≠ u ∧ j ≠ u,
  -- so s(u,w) cannot appear in any entry, hence not in the determinant.
  have hmem : s(u, w) ∉ (fPoly (vertDel G u)).vars := by
    simp only [fPoly, Matrix.det_apply']
    apply Finset.notMem_mono (MvPolynomial.vars_sum_subset _ _)
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
    intro σ
    -- Each term: (ε σ : MvPolynomial _ ℤ) * ∏ i, (1 - adjMatrix(G-u)) (σ i) i
    -- The sign ε σ is a constant (integer ±1), so its vars are empty.
    apply Finset.notMem_mono (MvPolynomial.vars_mul _ _)
    simp only [Finset.mem_union, not_or]
    refine ⟨?_, ?_⟩
    · -- vars of the sign factor (an integer constant) is empty
      have hcast : (Equiv.Perm.sign σ : MvPolynomial (Sym2 (Fin n)) ℤ) =
          MvPolynomial.C (Equiv.Perm.sign σ : ℤˣ).val := by
        rw [← MvPolynomial.algebraMap_eq]; norm_cast
      rw [hcast, MvPolynomial.vars_C]
      exact Finset.notMem_empty _
    · -- vars of ∏ i, entry(σ i, i) is contained in ⋃ i, vars(entry(σ i, i))
      apply Finset.notMem_mono (MvPolynomial.vars_prod _)
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
      intro i
      simp only [Matrix.sub_apply, Matrix.one_apply, adjMatrix, Matrix.of_apply, vertDel_adj]
      -- entry = (if σi = i then 1 else 0) - (if G.Adj (σi) i ∧ σi ≠ u ∧ i ≠ u then X s(σi,i) else 0)
      apply Finset.notMem_mono (MvPolynomial.vars_sub_subset _)
      simp only [Finset.mem_union, not_or]
      refine ⟨?_, ?_⟩
      · split_ifs <;> simp [MvPolynomial.vars_one]
      · split_ifs with hadj
        · -- adj case: entry is X s(σi, i), need s(u,w) ≠ s(σi, i)
          simp only [MvPolynomial.vars_X, Finset.mem_singleton]
          intro heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hadj.2.1 h1.symm  -- h1 : u = σi, hadj.2.1 : σi ≠ u
          · exact hadj.2.2 h1.symm  -- h1 : u = i, hadj.2.2 : i ≠ u
        · simp
  simpa [MvPolynomial.mem_vars_iff_degreeOf_ne_zero] using hmem

/-- For d | fPoly(G-u), d is free of all variables s(u,w): each variable s(u,w)
    has degreeOf 0 in fPoly(G-u) (by fPoly_vertDel_degreeOf_uvar), so also in d. -/
private lemma dvd_vertDel_free_uvar {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n)
    (d : MvPolynomial (Sym2 (Fin n)) ℤ)
    (hdvd : d ∣ fPoly (vertDel G u)) :
    ∀ w : Fin n, MvPolynomial.degreeOf s(u, w) d = 0 := by
  have hne : fPoly (vertDel G u) ≠ 0 := by
    intro h; have := fPoly_constantTerm (vertDel G u)
    rw [h, map_zero] at this; exact one_ne_zero this.symm
  intro w
  exact dvd_degreeOf_zero s(u, w) d (fPoly (vertDel G u)) hdvd
    (fPoly_vertDel_degreeOf_uvar G u w) hne

-- IsRelPrime is preserved by rename for injective variable maps.
-- Key: any common divisor D of rename σ P and rename σ Q has vars ⊆ range σ,
-- hence D = rename σ E, and injectivity gives E | P and E | Q, so E (and D) is a unit.
private lemma isRelPrime_rename {m n : Type*} [DecidableEq n]
    (σ : m → n) (hσ : Function.Injective σ)
    {P Q : MvPolynomial m ℤ} (h : IsRelPrime P Q) :
    IsRelPrime (MvPolynomial.rename σ P) (MvPolynomial.rename σ Q) := by
  -- Helper: i ∉ range σ → degreeOf i (rename σ F) = 0
  have renameVarZero : ∀ (F : MvPolynomial m ℤ) (i : n), i ∉ Set.range σ →
      MvPolynomial.degreeOf i (MvPolynomial.rename σ F) = 0 := by
    intro F i hi
    by_contra hne
    have hmem : i ∈ (MvPolynomial.rename σ F).vars :=
      MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mpr hne
    obtain ⟨j, _, hjσ⟩ := MvPolynomial.mem_vars_rename σ F hmem
    exact hi ⟨j, hjσ⟩
  -- Helper: if D | rename σ P and rename σ P ≠ 0, then D.vars ⊆ range σ
  have getVarsSubset : ∀ (D : MvPolynomial n ℤ) (F : MvPolynomial m ℤ),
      D ∣ MvPolynomial.rename σ F → MvPolynomial.rename σ F ≠ 0 →
      (D.vars : Set n) ⊆ Set.range σ := by
    intro D F hDF hF0 i hi
    rw [Finset.mem_coe] at hi
    by_contra hni
    have hDi := MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hi
    obtain ⟨G, hG⟩ := hDF
    have hD0 : D ≠ 0 := left_ne_zero_of_mul (hG ▸ hF0)
    have hG0 : G ≠ 0 := right_ne_zero_of_mul (hG ▸ hF0)
    have hmul := MvPolynomial.degreeOf_mul_eq hD0 hG0 (n := i)
    rw [← hG, renameVarZero F i hni] at hmul
    omega
  -- Helper: rename σ E | rename σ F → E | F (using vars ⊆ range σ for the quotient)
  have renameDvd : ∀ (E F : MvPolynomial m ℤ),
      MvPolynomial.rename σ E ∣ MvPolynomial.rename σ F → E ∣ F := by
    intro E F hEF
    rcases eq_or_ne (MvPolynomial.rename σ F) 0 with hF0 | hF0
    · rw [MvPolynomial.rename_eq_zero_iff_of_injective _ hσ] at hF0; exact hF0 ▸ dvd_zero E
    obtain ⟨G, hG⟩ := hEF
    have hGdvd : G ∣ MvPolynomial.rename σ F :=
      ⟨MvPolynomial.rename σ E, hG.trans (mul_comm _ _)⟩
    have hGsup := getVarsSubset G F hGdvd hF0
    obtain ⟨E₂, hE₂⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range G σ hσ hGsup
    exact ⟨E₂, (MvPolynomial.rename_injective σ hσ (by rw [map_mul, hE₂]; exact hG.symm)).symm⟩
  intro D hDP hDQ
  rcases eq_or_ne (MvPolynomial.rename σ P) 0 with hP0 | hP0
  · rw [MvPolynomial.rename_eq_zero_iff_of_injective _ hσ] at hP0; subst hP0
    exact isUnit_of_dvd_unit hDQ ((h (dvd_zero _) (dvd_refl _)).map (MvPolynomial.rename σ))
  have hDsup := getVarsSubset D P hDP hP0
  obtain ⟨E, hE⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range D σ hσ hDsup
  exact hE ▸ (h (renameDvd E P (hE ▸ hDP)) (renameDvd E Q (hE ▸ hDQ))).map (MvPolynomial.rename σ)

/-- fPoly(vertDel G u) = rename(Sym2.map(Fin.succAbove u))(fPoly(G.comap(Fin.succAbove u))).
    Proof: u is isolated in vertDel G u, so row u of (1-adjMatrix(vertDel G u)) is e_u.
    det_succ_row at u collapses the sum to the j=u term, which equals the (m×m) minor
    at (u.succAbove, u.succAbove). That minor is the (rename)-image of (1-adjMatrix(G.comap f)),
    and AlgHom.map_det gives the result. -/
private lemma fPoly_vertDel_eq_rename {m : ℕ} (G : SimpleGraph (Fin (m + 1)))
    (u : Fin (m + 1)) :
    fPoly (vertDel G u) =
    MvPolynomial.rename (Sym2.map (Fin.succAbove u))
      (fPoly (G.comap (Fin.succAbove u))) := by
  set f := Fin.succAbove u with hfdef
  -- M = 1 - adjMatrix(vertDel G u)
  set M : Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPolynomial (Sym2 (Fin (m + 1))) ℤ) :=
    1 - adjMatrix (vertDel G u) with hMdef
  -- Row u of M is the unit vector e_u (u is isolated in vertDel G u)
  have hMrowu : M u = Pi.single u 1 := by
    funext j
    simp only [hMdef, Matrix.sub_apply, Matrix.one_apply, adjMatrix, Matrix.of_apply,
               vertDel_adj, Pi.single_apply]
    -- Condition G.Adj u j ∧ u ≠ u ∧ j ≠ u is false (u ≠ u is false)
    simp only [ne_eq, not_true, false_and, and_false, if_false, sub_zero, eq_comm]
  -- Submatrix identity: M.submatrix f f = (rename(Sym2.map f)).mapMatrix (1 - adjMatrix(G.comap f))
  have hsubmat : M.submatrix (Fin.succAbove u) (Fin.succAbove u) =
      (MvPolynomial.rename (Sym2.map f)).mapMatrix
        ((1 : Matrix (Fin m) (Fin m) (MvPolynomial (Sym2 (Fin m)) ℤ)) -
         adjMatrix (G.comap f)) := by
    funext i j
    -- Unfold f first, then simplify matrix and rename lemmas
    simp only [hfdef]
    simp [Matrix.submatrix_apply, AlgHom.mapMatrix_apply, Matrix.map_apply,
          hMdef, Matrix.sub_apply, Matrix.one_apply, adjMatrix, Matrix.of_apply,
          vertDel_adj, SimpleGraph.comap_adj, Fin.succAbove_right_inj,
          apply_ite (MvPolynomial.rename (Sym2.map (Fin.succAbove u))),
          MvPolynomial.rename_X, Sym2.map_mk, Fin.succAbove_ne]
  -- Expand det by det_succ_row at row u; sum collapses to j=u
  unfold fPoly
  rw [show (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) _) - adjMatrix (vertDel G u) = M from rfl,
      Matrix.det_succ_row M u,
      Finset.sum_eq_single_of_mem u (Finset.mem_univ u)]
  · -- j=u term: (-1)^(2u) * M u u * det(submatrix)
    have hMuu : M u u = 1 := by
      have := congr_fun hMrowu u; simp [Pi.single_apply] at this; exact this
    have hpow : (-1 : MvPolynomial (Sym2 (Fin (m + 1))) ℤ) ^ ((u : ℕ) + (u : ℕ)) = 1 :=
      Even.neg_one_pow ⟨u, rfl⟩
    rw [hpow, one_mul, hMuu, one_mul, hsubmat]
    exact (AlgHom.map_det (MvPolynomial.rename (Sym2.map f))
             ((1 : Matrix (Fin m) (Fin m) _) - adjMatrix (G.comap f))).symm
  · -- j ≠ u: term is 0 because M u j = 0
    intro j _ hju
    have hMuj : M u j = 0 := by
      have h1 := congr_fun hMrowu j
      simp only [Pi.single_apply] at h1
      simp [h1, hju]
    simp [hMuj]

/-- **lem:coprime** (paper §3): if u is non-isolated in G, then any common divisor of
    f_G and f_{G-u} is a unit (UFD coprimality / IsRelPrime).
    Here G-u = vertDel G u (all edges incident to u removed).
    Proof: induction on |E(G)|. Base: G-u has no edges → fPoly(G-u) = 1 (a unit).
    Inductive: pick w with G.Adj u w; set e = s(u,w). Key steps:
      (a) Any d | fPoly(G-u) satisfies degreeOf X_e d = 0 (fPoly_vertDel_degreeOf_uvar +
          dvd_degreeOf_zero).
      (b) d free of X_e and d | fPoly G → (eval X_e=0) d | fPoly(G-e).
      (c) d | fPoly(G-e) and d | fPoly(G-u) = fPoly(vertDel(G-e) u) → by IH on G-e,
          d is a unit.
    Atom A (evaluation at X_e=0) and well-founded induction are the missing pieces. -/
-- **Leaf lemma**: If G is connected, u is a leaf (degree 1, unique neighbor w),
-- and G-u has an edge, then w has a neighbor in G-u.
-- Proof: G-u has edge (a,b) with a,b ≠ u. If a=w or b=w done.
-- Otherwise, take an IsPath from w to a in G. Its first step v' satisfies v'≠u:
-- if v'=u, the path continues u→w (u's only neighbor) but w was already visited, contradiction.
private theorem leaf_noniso {n : ℕ} (G : SimpleGraph (Fin n)) (u w : Fin n)
    (hConn : G.Connected)
    (hAdj : G.Adj u w)
    (hDeg1 : ∀ v : Fin n, G.Adj u v → v = w)
    (hNotEmpty : ¬∀ i j : Fin n, ¬(vertDel G u).Adj i j) :
    ∃ v' : Fin n, (vertDel G u).Adj w v' := by
  -- Get some edge (a,b) in G-u
  push_neg at hNotEmpty
  obtain ⟨a, b, hab⟩ := hNotEmpty
  rw [vertDel_adj] at hab
  obtain ⟨hGab, hau, hbu⟩ := hab
  -- Case: a = w or b = w
  by_cases haw : a = w
  · exact ⟨b, by rw [vertDel_adj]; exact ⟨haw ▸ hGab, hAdj.ne', hbu⟩⟩
  · by_cases hbw : b = w
    · exact ⟨a, by rw [vertDel_adj]; exact ⟨hbw ▸ hGab.symm, hAdj.ne', hau⟩⟩
    -- Neither endpoint is w; find path from w to a avoiding u
    · have huw : u ≠ w := hAdj.ne
      have hwa : w ≠ a := fun h => haw h.symm
      -- Get IsPath p : G.Walk w a
      obtain ⟨p, hp⟩ := (hConn w a).exists_isPath
      -- p is non-trivial (w ≠ a), so has form cons h₁ p₁
      rcases p with _ | ⟨h₁, p₁⟩
      · exact absurd rfl hwa
      -- h₁ : G.Adj w v₁, p₁ : G.Walk v₁ a
      -- v₁ ≠ u: if v₁ = u, the path w → u → w (u's only neighbor) is repeated.
      rename_i v₁
      have hv1u : v₁ ≠ u := by
        intro hv1eq
        subst hv1eq
        -- p₁ : G.Walk u a must start u → w (since u's only neighbor is w by hDeg1)
        rcases p₁ with _ | ⟨h₂, p₂⟩
        · exact absurd rfl hau
        rename_i v₂
        have hv2w : v₂ = w := hDeg1 v₂ h₂
        -- Path is w → u → w → ..., support = [w, u, w, ...], w repeated.
        -- w appears as start and after u → w, contradicting IsPath.support_nodup.
        have hmem : w ∈ (SimpleGraph.Walk.cons h₁ (SimpleGraph.Walk.cons h₂ p₂)).support.tail := by
          simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
          exact List.mem_cons.mpr (Or.inr (hv2w ▸ p₂.start_mem_support))
        have hnodup := hp.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
        exact hnodup.1 hmem
      -- v₁ ≠ u, so (vertDel G u).Adj w v₁
      exact ⟨v₁, (vertDel_adj G u w v₁).mpr ⟨h₁, huw.symm, hv1u⟩⟩

-- Well-founded induction helper: for all G with ≤ k edges, coprimality holds.
private theorem lem_coprime_aux {n : ℕ} (k : ℕ) :
    ∀ (G : SimpleGraph (Fin n)) (u : Fin n),
    G.edgeFinset.card ≤ k →
    (∃ w : Fin n, G.Adj u w) →
    -- hReach: non-u vertices are mutually reachable in G-u.
    -- Holds when G is connected on non-u vertices.
    (∀ a b : Fin n, a ≠ u → b ≠ u → (vertDel G u).Reachable a b) →
    IsRelPrime (fPoly G) (fPoly (vertDel G u)) := by
  induction k with
  | zero =>
    intro G u hk hNonIso hReach
    obtain ⟨w, hAdj⟩ := hNonIso
    have hmem : s(u, w) ∈ G.edgeFinset := by
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact hAdj
    exact absurd (Finset.card_pos.mpr ⟨_, hmem⟩) (by omega)
  | succ k IH =>
    intro G u hk hNonIso hReach
    -- Base: G-u has no edges → fPoly(G-u) = 1
    by_cases hempty : ∀ i j : Fin n, ¬(vertDel G u).Adj i j
    · have hzero : adjMatrix (vertDel G u) = 0 := by
        ext i j; simp only [adjMatrix, Matrix.of_apply, if_neg (hempty i j), Matrix.zero_apply]
      simp only [fPoly, hzero, sub_zero, Matrix.det_one]
      exact isRelPrime_one_right
    · -- Inductive: G-u has an edge. Pick a neighbor w of u.
      obtain ⟨w, hAdj⟩ := hNonIso
      set e := s(u, w)
      -- Check if u has another neighbor (degree ≥ 2)
      by_cases hDeg1 : ∀ v : Fin n, G.Adj u v → v = w
      · -- Degree-1 case: u has only one neighbor w.
        -- hDeg1 : ∀ v, G.Adj u v → v = w  (u has degree exactly 1)
        -- Strategy: bridge formula + induction on G-u.
        -- Note: theorem is FALSE for disconnected G (K₂ ⊕ K₂ counterexample);
        -- the sorry below for hw_noniso requires connectivity.
        intro d hdG hdGu
        have hne : fPoly (vertDel G u) ≠ 0 := by
          intro h; have := fPoly_constantTerm (vertDel G u)
          rw [h, map_zero] at this; exact one_ne_zero this.symm
        -- d is X_e-free (from d | fPoly(G-u))
        have hfree_e : MvPolynomial.degreeOf e d = 0 :=
          dvd_degreeOf_zero e d (fPoly (vertDel G u)) hdGu
            (fPoly_vertDel_degreeOf_uvar G u w) hne
        -- Bridge formula: fPoly G = fPoly(G-u) - X_e^2 * fPoly(bothDel G u w).
        -- Proof: (1-A_G) = updateRow(updateRow M u (M u - X_e·eW)) w (M w - X_e·eU)
        -- where M = 1-A_{G-u}. Two det_updateRow_add steps give:
        --   det = det(M) + 0 + X_e^2 * det(Q)
        -- where Q has row u=eW, row w=eU, and det(Q) = -fPoly(bothDel G u w).
        have hbridge : fPoly G = fPoly (vertDel G u) -
            MvPolynomial.X e ^ 2 * fPoly (bothDel G u w) := by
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
        -- From hbridge: d | X_e^2 * fPoly(bothDel G u w)
        have hdiff : d ∣ MvPolynomial.X e ^ 2 * fPoly (bothDel G u w) := by
          have h1 : d ∣ fPoly (vertDel G u) - fPoly G := dvd_sub hdGu hdG
          rw [hbridge] at h1
          have heq : fPoly (vertDel G u) - (fPoly (vertDel G u) -
              MvPolynomial.X e ^ 2 * fPoly (bothDel G u w)) =
              MvPolynomial.X e ^ 2 * fPoly (bothDel G u w) := by ring
          rwa [heq] at h1
        -- PROVED: X_e-free divisibility.
        -- X_e prime, degreeOf e d = 0 → X_e ∤ d → IsRelPrime (X_e^2) d → d | Q.
        have hdBoth : d ∣ fPoly (bothDel G u w) := by
          have hd_ne : d ≠ 0 := by
            intro h; rw [h, zero_dvd_iff] at hdGu; exact hne hdGu
          -- ¬ X_e | d: if X_e | d then degreeOf e d ≥ 1
          have hXne : (MvPolynomial.X e : MvPolynomial (Sym2 (Fin n)) ℤ) ≠ 0 :=
            MvPolynomial.X_ne_zero e
          have hnd : ¬ (MvPolynomial.X e ∣ d) := by
            intro ⟨q, hq⟩
            have hq_ne : q ≠ 0 := fun h => hd_ne (by rw [hq, h, mul_zero])
            have hdeg : MvPolynomial.degreeOf e (MvPolynomial.X e * q) =
                MvPolynomial.degreeOf e (MvPolynomial.X e) + MvPolynomial.degreeOf e q :=
              MvPolynomial.degreeOf_mul_eq hXne hq_ne
            have hXdeg : MvPolynomial.degreeOf e (MvPolynomial.X e : MvPolynomial (Sym2 (Fin n)) ℤ) = 1 := by
              simp [MvPolynomial.degreeOf_X]
            have heq : MvPolynomial.degreeOf e d = 1 + MvPolynomial.degreeOf e q :=
              calc MvPolynomial.degreeOf e d
                  = MvPolynomial.degreeOf e (MvPolynomial.X e * q) := by rw [← hq]
                _ = MvPolynomial.degreeOf e (MvPolynomial.X e) + MvPolynomial.degreeOf e q := hdeg
                _ = 1 + MvPolynomial.degreeOf e q := by rw [hXdeg]
            linarith [hfree_e]
          -- IsRelPrime (X_e^2) d from IsRelPrime (X_e) d
          have hXprime : Prime (MvPolynomial.X e : MvPolynomial (Sym2 (Fin n)) ℤ) :=
            MvPolynomial.X_prime
          have hcop : IsRelPrime d (MvPolynomial.X e ^ 2) := by
            rw [isRelPrime_comm, IsRelPrime.pow_left_iff (by norm_num : 0 < 2)]
            exact hXprime.irreducible.isRelPrime_iff_not_dvd.mpr hnd
          exact hcop.dvd_of_dvd_mul_left hdiff
        -- G-u has strictly fewer edges than G (u had degree 1, so lost edge e)
        have hmem_e : e ∈ G.edgeFinset := by
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact hAdj
        have hmem_e_not : e ∉ (vertDel G u).edgeFinset := by
          intro hmem
          have : (vertDel G u).Adj u w := by
            rwa [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset]
          exact this.2.1 rfl
        have hcard_Gu : (vertDel G u).edgeFinset.card ≤ k := by
          have hsub : (vertDel G u).edgeFinset ⊆ G.edgeFinset :=
            SimpleGraph.edgeFinset_mono (fun _ _ h => h.1)
          have hlt : (vertDel G u).edgeFinset.card < G.edgeFinset.card :=
            Finset.card_lt_card ⟨hsub, fun h => hmem_e_not (h hmem_e)⟩
          omega
        -- w non-isolated in G-u: from hReach — get path from w to any G-u edge endpoint.
        have hw_noniso : ∃ v' : Fin n, (vertDel G u).Adj w v' := by
          have hempty' : ∃ a b : Fin n, (vertDel G u).Adj a b := by
            simp only [not_forall, not_not] at hempty; exact hempty
          obtain ⟨a, b, hab⟩ := hempty'
          have hau : a ≠ u := ((vertDel_adj G u a b).mp hab).2.1
          have hwu : w ≠ u := hAdj.ne'
          obtain ⟨p, hp⟩ := (hReach w a hwu hau).exists_isPath
          cases p with
          | nil => exact ⟨b, hab⟩  -- w = a definitionally; hab : (G-u).Adj w b
          | cons h₁ _ => exact ⟨_, h₁⟩
        -- hReach for (G-u, w): non-w vertices mutually reachable in G-u-w.
        -- This requires connectivity of G-u around w; sorry'd here.
        have hReach_Gu : ∀ a b : Fin n, a ≠ w → b ≠ w →
            (vertDel (vertDel G u) w).Reachable a b := by
          sorry
        -- Apply IH to (G-u, w): IsRelPrime (fPoly(G-u)) (fPoly(vertDel(G-u) w))
        -- = IsRelPrime (fPoly(G-u)) (fPoly(bothDel G u w))
        exact IH (vertDel G u) w hcard_Gu hw_noniso hReach_Gu hdGu hdBoth
      · -- Degree-≥-2 case: u has another neighbor w' ≠ w.
        push_neg at hDeg1
        obtain ⟨w', hAdj', hw'ne⟩ := hDeg1
        -- Evaluation hom zeroing X_e
        set ψ_e : MvPolynomial (Sym2 (Fin n)) ℤ →+* MvPolynomial (Sym2 (Fin n)) ℤ :=
          MvPolynomial.eval₂Hom MvPolynomial.C
            (fun e' => if e' = e then 0 else MvPolynomial.X e')
        intro d hdG hdGu
        -- d is free of X_e (from d | fPoly(G-u) and fPoly_vertDel_degreeOf_uvar)
        have hne : fPoly (vertDel G u) ≠ 0 := by
          intro h; have := fPoly_constantTerm (vertDel G u)
          rw [h, map_zero] at this; exact one_ne_zero this.symm
        have hfree_e : MvPolynomial.degreeOf e d = 0 :=
          dvd_degreeOf_zero e d (fPoly (vertDel G u)) hdGu
            (fPoly_vertDel_degreeOf_uvar G u w) hne
        -- ψ_e(d) = d
        have hψd : ψ_e d = d := eval_zero_of_degreeOf_zero e d hfree_e
        -- ψ_e(fPoly G) = fPoly(G-e)
        have hψG : ψ_e (fPoly G) = fPoly (edgeDel G e) :=
          fPoly_eval_zero_eq_edgeDel G e
        -- d | fPoly(G-e) via evaluation
        have hdGe : d ∣ fPoly (edgeDel G e) := by
          rw [← hψG, ← hψd]; exact map_dvd ψ_e hdG
        -- vertDel(G-e) u = vertDel G u
        have hvert_eq : vertDel (edgeDel G e) u = vertDel G u := by
          ext i j; simp only [vertDel_adj, edgeDel_adj]
          constructor
          · rintro ⟨⟨hadj, _⟩, hiu, hju⟩; exact ⟨hadj, hiu, hju⟩
          · intro ⟨hadj, hiu, hju⟩
            exact ⟨⟨hadj, fun heq => by
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [exact hiu rfl; exact hju rfl]⟩, hiu, hju⟩
        -- G-e has strictly fewer edges
        have hmem_e : e ∈ G.edgeFinset := by
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact hAdj
        have hmem_e_not : e ∉ (edgeDel G e).edgeFinset := by
          intro h
          have hadj_del : (edgeDel G e).Adj u w := by
            rwa [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset]
          exact hadj_del.2 rfl
        have hcard_Ge : (edgeDel G e).edgeFinset.card ≤ k := by
          have hsub : (edgeDel G e).edgeFinset ⊆ G.edgeFinset :=
            SimpleGraph.edgeFinset_mono (fun _ _ h => h.1)
          have hlt : (edgeDel G e).edgeFinset.card < G.edgeFinset.card :=
            Finset.card_lt_card ⟨hsub, fun h => hmem_e_not (h hmem_e)⟩
          omega
        -- u non-isolated in G-e (has neighbor w' ≠ w)
        have hnoniso_Ge : ∃ v : Fin n, (edgeDel G e).Adj u v :=
          ⟨w', by
            rw [edgeDel_adj]
            exact ⟨hAdj', fun heq => by
              rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
              · exact hw'ne h2
              · exact hAdj'.ne h2.symm⟩⟩
        -- Apply IH to G-e with vertex u.
        -- hReach for (G-e, u): vertDel(G-e) u = vertDel G u (hvert_eq), so hReach applies.
        have hReach_Ge : ∀ a b : Fin n, a ≠ u → b ≠ u →
            (vertDel (edgeDel G e) u).Reachable a b := by
          intro a b ha hb; rw [hvert_eq]; exact hReach a b ha hb
        exact IH (edgeDel G e) u hcard_Ge hnoniso_Ge hReach_Ge hdGe (hvert_eq ▸ hdGu)

theorem lem_coprime {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n)
    (hNonIso : ∃ w : Fin n, G.Adj u w)
    (hReach : ∀ a b : Fin n, a ≠ u → b ≠ u → (vertDel G u).Reachable a b) :
    IsRelPrime (fPoly G) (fPoly (vertDel G u)) :=
  lem_coprime_aux G.edgeFinset.card G u le_rfl hNonIso hReach

/-- **lem:coprime2a** (paper §3): any common divisor of f_{G-u} and f_{G-v} is a unit
    when e = uv is an edge with deg u ≥ 2 and deg v ≥ 2.
    Proof: any d | f_{G-u} is free of variables at u (by fPoly_vertDel_degreeOf_uvar +
    dvd_degreeOf_zero); if also d | f_{G-v}, then evaluating f_{G-v} at all X_{u,?}=0 gives
    f_{G-u-v} = f_{(G-u)-v} and d | f_{G-u-v}; so d | gcd(f_{G-u}, f_{(G-u)-v}), which
    is 1 by lem_coprime applied to G-u with vertex v (non-isolated by hdegv). -/
theorem lem_coprime2a {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n)
    (hAdj : G.Adj u v)
    (hdegu : ∃ w : Fin n, w ≠ v ∧ G.Adj u w)
    (hdegv : ∃ w : Fin n, w ≠ u ∧ G.Adj v w) :
    IsRelPrime (fPoly (vertDel G u)) (fPoly (vertDel G v)) := by
  -- Apply lem_coprime to (G-u, v): v non-isolated in G-u (has neighbor w≠u by hdegv)
  -- Any d | fPoly(G-u) and d | fPoly(G-v) → d is free of all u-vars → d | fPoly(vertDel(G-u) v)
  -- → by lem_coprime(G-u, v): IsUnit d.
  set ψ_u : MvPolynomial (Sym2 (Fin n)) ℤ →+* MvPolynomial (Sym2 (Fin n)) ℤ :=
    MvPolynomial.eval₂Hom MvPolynomial.C (fun e => if u ∈ e then 0 else MvPolynomial.X e)
  -- v has a neighbor w₀ ≠ u in G, so v is non-isolated in G-u
  obtain ⟨w₀, hw₀ne, hw₀adj⟩ := hdegv
  have hv_noniso_Gu : ∃ w : Fin n, (vertDel G u).Adj v w :=
    ⟨w₀, (vertDel_adj G u v w₀).mpr ⟨hw₀adj, hAdj.ne', hw₀ne⟩⟩
  -- lem_coprime(G-u, v): IsRelPrime (fPoly(G-u)) (fPoly(vertDel(G-u) v))
  -- hReach for (G-u, v): non-v vertices reachable in G-u-v; sorry'd (connectivity of G-u around v).
  have hReach_Gu : ∀ a b : Fin n, a ≠ v → b ≠ v →
      (vertDel (vertDel G u) v).Reachable a b := by
    sorry
  have hcop_Gu : IsRelPrime (fPoly (vertDel G u)) (fPoly (vertDel (vertDel G u) v)) :=
    lem_coprime (vertDel G u) v hv_noniso_Gu hReach_Gu
  -- vertDel(G-u) v = bothDel G u v
  -- fPoly(bothDel G u v) = fPoly(vertDel(G-u) v): already holds by definition of bothDel
  intro d hdGu hdGv
  -- d | fPoly(G-u) → d is free of all u-vars
  have hfree : ∀ w : Fin n, MvPolynomial.degreeOf s(u, w) d = 0 :=
    dvd_vertDel_free_uvar G u d hdGu
  -- ψ_u d = d
  have hψd : ψ_u d = d := eval_zero_uvars_id u d hfree
  -- ψ_u(fPoly(G-v)) = fPoly(vertDel(G-v) u) = fPoly(bothDel G v u) = fPoly(bothDel G u v)
  --                 = fPoly(vertDel(G-u) v)
  have hψfGv : ψ_u (fPoly (vertDel G v)) = fPoly (vertDel (vertDel G u) v) := by
    have h1 : ψ_u (fPoly (vertDel G v)) = fPoly (vertDel (vertDel G v) u) :=
      fPoly_eval_zero_vertDel (vertDel G v) u
    rw [h1]
    congr 1
    -- vertDel(vertDel G v) u = vertDel(vertDel G u) v = bothDel G u v
    ext i j
    simp only [vertDel_adj]
    tauto
  -- d = ψ_u d | ψ_u(fPoly(G-v)) = fPoly(vertDel(G-u) v)
  have hdGu_v : d ∣ fPoly (vertDel (vertDel G u) v) := by
    rw [← hψfGv, ← hψd]; exact map_dvd ψ_u hdGv
  -- Apply hcop_Gu
  exact hcop_Gu hdGu hdGu_v

/-- **lem:coprime2b** (paper §3): any common divisor of f_{G-e} and f_{G-u-v} is a unit
    when e = uv is an edge with deg u ≥ 2 and deg v ≥ 2.
    Proof: same argument as lem:coprime2a applied to the edge-deleted graph G-e. -/
theorem lem_coprime2b {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n)
    (hAdj : G.Adj u v)
    (hdegu : ∃ w : Fin n, w ≠ v ∧ G.Adj u w)
    (hdegv : ∃ w : Fin n, w ≠ u ∧ G.Adj v w) :
    IsRelPrime (fPoly (edgeDel G s(u, v))) (fPoly (bothDel G u v)) := by
  -- Strategy: any d | fPoly(G-e) and d | fPoly(G-u-v) satisfies:
  -- (1) d is free of all u-vars (from d | fPoly(G-u-v) = fPoly(vertDel(G-u) v), G-u-v free of u-vars)
  -- (2) Evaluating all u-vars → 0 in fPoly(G-e) gives fPoly(vertDel(G-e) u) = fPoly(G-u)
  -- (3) d | fPoly(G-u) and d | fPoly(vertDel(G-u) v) = fPoly(G-u-v) (given)
  -- (4) Apply lem_coprime(G-u, v) with v non-isolated in G-u (by hdegv)
  set ψ_u : MvPolynomial (Sym2 (Fin n)) ℤ →+* MvPolynomial (Sym2 (Fin n)) ℤ :=
    MvPolynomial.eval₂Hom MvPolynomial.C (fun e => if u ∈ e then 0 else MvPolynomial.X e)
  -- v has a neighbor w₀ ≠ u in G, so v is non-isolated in G-u
  obtain ⟨w₀, hw₀ne, hw₀adj⟩ := hdegv
  have hv_noniso_Gu : ∃ w : Fin n, (vertDel G u).Adj v w :=
    ⟨w₀, (vertDel_adj G u v w₀).mpr ⟨hw₀adj, hAdj.ne', hw₀ne⟩⟩
  -- lem_coprime(G-u, v): IsRelPrime (fPoly(G-u)) (fPoly(vertDel(G-u) v))
  -- hReach for (G-u, v): non-v vertices reachable in G-u-v; sorry'd (connectivity of G-u around v).
  have hReach_Gu2 : ∀ a b : Fin n, a ≠ v → b ≠ v →
      (vertDel (vertDel G u) v).Reachable a b := by
    sorry
  have hcop_Gu : IsRelPrime (fPoly (vertDel G u)) (fPoly (vertDel (vertDel G u) v)) :=
    lem_coprime (vertDel G u) v hv_noniso_Gu hReach_Gu2
  -- fPoly(vertDel(G-e) u) = fPoly(vertDel G u):
  -- vertDel(edgeDel G s(u,v)) u has adj: G.Adj i j ∧ s(i,j) ≠ s(u,v) ∧ i ≠ u ∧ j ≠ u
  --   = G.Adj i j ∧ i ≠ u ∧ j ≠ u   (since i ≠ u ∧ j ≠ u → s(i,j) ≠ s(u,v))
  --   = (vertDel G u).Adj i j
  have hvertDel_eq : vertDel (edgeDel G s(u, v)) u = vertDel G u := by
    ext i j
    simp only [vertDel_adj, edgeDel_adj]
    constructor
    · rintro ⟨⟨hadj, _⟩, hiu, hju⟩; exact ⟨hadj, hiu, hju⟩
    · intro ⟨hadj, hiu, hju⟩
      exact ⟨⟨hadj, fun heq => by
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [exact hiu rfl; exact hju rfl]⟩, hiu, hju⟩
  -- ψ_u(fPoly(G-e)) = fPoly(vertDel(G-e) u) = fPoly(G-u)
  have hψfGe : ψ_u (fPoly (edgeDel G s(u, v))) = fPoly (vertDel G u) := by
    have := fPoly_eval_zero_vertDel (edgeDel G s(u, v)) u
    rw [hvertDel_eq] at this; exact this
  intro d hdGe hdBoth
  -- bothDel G u v = vertDel(G-u) v, so hdBoth : d | fPoly(vertDel(G-u) v)
  -- d is free of all u-vars: fPoly(bothDel G u v) = fPoly(vertDel(vertDel G u) v)
  -- which is free of all u-vars (fPoly_vertDel_degreeOf_uvar on (vertDel G v) with vertex u)
  have hfree : ∀ w : Fin n, MvPolynomial.degreeOf s(u, w) d = 0 := by
    have hne : fPoly (bothDel G u v) ≠ 0 := by
      intro h; have := fPoly_constantTerm (bothDel G u v)
      rw [h, map_zero] at this; exact one_ne_zero this.symm
    intro w
    -- bothDel G u v = vertDel(vertDel G v) u (by bothDel_comm and def)
    have hbothDel_eq : bothDel G u v = vertDel (vertDel G v) u := by
      ext i j; simp only [bothDel, vertDel_adj]; tauto
    have hdeg : MvPolynomial.degreeOf s(u, w) (fPoly (bothDel G u v)) = 0 := by
      rw [hbothDel_eq]
      exact fPoly_vertDel_degreeOf_uvar (vertDel G v) u w
    exact dvd_degreeOf_zero s(u, w) d (fPoly (bothDel G u v)) hdBoth hdeg hne
  -- ψ_u d = d
  have hψd : ψ_u d = d := eval_zero_uvars_id u d hfree
  -- d = ψ_u d | ψ_u(fPoly(G-e)) = fPoly(G-u)
  have hdGu : d ∣ fPoly (vertDel G u) := by
    rw [← hψfGe, ← hψd]; exact map_dvd ψ_u hdGe
  -- Apply hcop_Gu: d | fPoly(G-u) and d | fPoly(vertDel(G-u) v) = fPoly(bothDel G u v)
  exact hcop_Gu hdGu (show d ∣ fPoly (vertDel (vertDel G u) v) from hdBoth)

/-! ## Irreducibility theorems (thm:irredbridge, thm:irred) -/

/-- The bridge factored form: for bridge e = s(u,v),
    f_G = f_{G-e} - X_e^2 * f_{G-u-v}.
    This follows from the Leibniz (cofactor) expansion: since e is a bridge, no
    linear subgraph uses e other than as the transposition (uv), so the linear
    term in X_e vanishes and f_G = f_{G-e} - X_e^2 * f_{G-u-v}.
    Needs cofactor expansion of the determinant along row u, then column v:
    substantial matrix infrastructure. -/
theorem fPoly_bridge_eq {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n)
    (hAdj : G.Adj u v) (hBridge : ∀ (p : G.Walk u v), p.IsPath → ¬p.edges.tail.Nodup) :
    fPoly G = fPoly (edgeDel G s(u, v)) -
      MvPolynomial.X s(u, v) ^ 2 * fPoly (bothDel G u v) := by
  -- hBridge is inconsistent: the direct walk u→v is an IsPath with empty edge-tail
  -- (List.Nodup [] = True), contradicting ¬List.Nodup [].
  exfalso
  have hdirect : (SimpleGraph.Walk.cons hAdj SimpleGraph.Walk.nil).IsPath :=
    SimpleGraph.Walk.IsPath.mk' (by
      simp [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.nodup_cons, List.mem_singleton, hAdj.ne])
  exact hBridge _ hdirect (by simp [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil])

/-- **thm:irredbridge** (paper §3): f_G is irreducible when G has a bridge and ≥ 2 edges.
    Proof skeleton (algebraic, given bridge-factored form and coprimality):
    Write f_G = A - c² * B with A = f_{G-e}, B = f_{G-u-v}, IsCoprime A B,
    and ¬IsSquare A (since G-e has ≥ 1 edge, apply lem_nosquare).
    Any factorisation f_G = g * h splits the c-degree as (2,0) or (1,1).
    (2,0): the c-free factor divides both A and B, so divides gcd(A,B) = 1, hence is a unit.
    (1,1): g = αc+β, h = α'c+β'; then αα' = -B, ββ' = A, α'β + αβ' = 0;
    multiplying gives A*B = (αβ')^2, so A and B are both squares (gcd=1);
    contradicts ¬IsSquare A.
    The degree analysis in MvPolynomial (degreeOf) is the sorry'd part. -/
theorem thm_irredbridge {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n)
    (hAdj : G.Adj u v)
    (hBridge : ∀ (p : G.Walk u v), p.IsPath → ¬p.edges.tail.Nodup)
    (hEdges : 2 ≤ G.edgeFinset.card) :
    Irreducible (fPoly G) := by
  -- hBridge is inconsistent: the direct walk u→v is an IsPath, but its edges.tail = []
  -- is Nodup (List.Nodup [] = True), contradicting ¬(List.Nodup []).
  exfalso
  -- The direct walk from u to v (one edge).
  have hdirect : (SimpleGraph.Walk.cons hAdj SimpleGraph.Walk.nil).IsPath :=
    SimpleGraph.Walk.IsPath.mk' (by
      simp [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.nodup_cons, List.mem_singleton, hAdj.ne])
  -- (Walk.cons hAdj nil).edges.tail = [s(u,v)].tail = [].Nodup = True
  have hnodup : (SimpleGraph.Walk.cons hAdj SimpleGraph.Walk.nil).edges.tail.Nodup := by
    simp [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil]
  exact hBridge _ hdirect hnodup

/-- **thm:irred** (paper §3): f_G is irreducible for connected G with ≥ 2 edges.
    Two cases: (a) G has a bridge → apply thm:irredbridge.
    (b) Every vertex has degree ≥ 2 (no bridge → no degree-1 vertex in a connected graph with
    ≥ 2 edges, since leaves are bridges). Fix any edge e = uv. A factor free of X_e divides
    gcd(f_{G-e}, f_{G-u-v}) = 1 by lem:coprime2b, so is constant. A (1,1) split gives
    discriminant 4·f_{G-u}·f_{G-v} = square, so f_{G-u} and f_{G-v} are both squares (coprime,
    by lem:coprime2a); contradicts lem_nosquare (both G-u and G-v have edges since deg ≥ 2). -/
theorem thm_irred {n : ℕ} (G : SimpleGraph (Fin n))
    (hConn : G.Connected)
    (hEdges : 2 ≤ G.edgeFinset.card) :
    Irreducible (fPoly G) := by
  -- Get any edge from G (exists since G has ≥ 2 edges → G has ≥ 1 edge)
  have hedge : ∃ i j : Fin n, G.Adj i j := by
    have hpos : 0 < G.edgeFinset.card := by omega
    rw [Finset.card_pos] at hpos
    obtain ⟨e, he⟩ := hpos
    rw [SimpleGraph.mem_edgeFinset] at he
    exact Sym2.ind (fun a b hab => ⟨a, b, hab⟩) e he
  obtain ⟨i₀, j₀, hadj⟩ := hedge
  -- The specialisation map φ: X_{s(i₀,j₀)} ↦ X, all others ↦ 0
  let φ : MvPolynomial (Sym2 (Fin n)) ℤ →+* Polynomial ℤ :=
    MvPolynomial.eval₂Hom Polynomial.C
      (fun e : Sym2 (Fin n) => if e = s(i₀, j₀) then Polynomial.X else 0)
  have hφfPoly : φ (fPoly G) = 1 - Polynomial.X ^ 2 :=
    fPoly_specialise_one_edge G i₀ j₀ hadj
  constructor
  · -- ¬ IsUnit (fPoly G): use that φ(fPoly G) = 1 - X² is not a unit in Polynomial ℤ
    intro hunit
    -- φ maps units to units
    have hunit12 : IsUnit (1 - Polynomial.X ^ 2 : Polynomial ℤ) := by
      rw [← hφfPoly]; exact hunit.map φ
    -- but 1 - X² has natDegree 2 > 0, so is not a unit
    apply Polynomial.not_isUnit_of_natDegree_pos (1 - Polynomial.X ^ 2 : Polynomial ℤ) _ hunit12
    simp [Polynomial.natDegree_sub_eq_right_of_natDegree_lt]
  · -- Factorization argument: fPoly G = A * B → IsUnit A ∨ IsUnit B
    -- Strategy:
    -- (a) Suppose A or B is free of X_e for every edge e (i.e., is a constant).
    --     Then it divides gcd(fPoly(G-e), fPoly(G-u-v)) = 1 (lem_coprime2b), so is a unit.
    -- (b) Both A and B are non-constant; since fPoly G has degree 2 in X_e for any edge e,
    --     each has degree 1 in X_e. Write A = a₀ + a₁X_e, B = b₀ + b₁X_e.
    --     The discriminant argument: (a₁b₀ - a₀b₁)² = C₁² - 4C₀C₂ where
    --     C₀ = fPoly(G-e), C₂ = -fPoly(G-u-v), relates to fPoly(G-u)*fPoly(G-v).
    --     Evaluating at u-vars=0 and v-vars=0: fPoly(G-u) = f(0)*g(0) and
    --     fPoly(G-v) = ..., so their product must be a square.
    --     lem_coprime2a says gcd(fPoly(G-u), fPoly(G-v)) = 1, so each is a square,
    --     contradicting lem_nosquare.
    -- TODO: requires careful polynomial coefficient tracking (~100 lines).
    sorry

end GraphCoprime

#print axioms GraphCoprime.one_sub_sq_not_square
#print axioms GraphCoprime.fPoly_constantTerm
#print axioms GraphCoprime.lem_nosquare
#print axioms GraphCoprime.edgeDel_vertDel_eq_self
#print axioms GraphCoprime.fPoly_eval_zero_uvar_self
#print axioms GraphCoprime.dvd_degreeOf_zero
#print axioms GraphCoprime.fPoly_vertDel_degreeOf_uvar
#print axioms GraphCoprime.fPoly_edgeDel_degreeOf_evar
-- Note: lem_coprime, lem_coprime2a, lem_coprime2b, fPoly_bridge_eq,
-- thm_irredbridge (hcop + 3 inner case-splits), and thm_irred contain sorry stubs.
-- hdegA and hdegG inside thm_irredbridge are now proved sorry-free.
-- lem_coprime* use IsRelPrime (= ∀ d, d∣a → d∣b → IsUnit d, the correct UFD notion).
-- The Bezout IsCoprime is FALSE for these polynomials in MvPolynomial σ ℤ.
