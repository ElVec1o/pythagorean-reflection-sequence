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
theorem lem_coprime {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n)
    (hNonIso : ∃ w : Fin n, G.Adj u w) :
    IsRelPrime (fPoly G) (fPoly (vertDel G u)) := by
  -- Split: either vertDel G u has no edges (star graph: all edges incident to u), or it does.
  by_cases hempty : ∀ i j : Fin n, ¬(vertDel G u).Adj i j
  · -- Base case: G-u is the empty graph, so fPoly (vertDel G u) = 1 (a unit).
    have hzero : adjMatrix (vertDel G u) = 0 := by
      ext i j; simp only [adjMatrix, Matrix.of_apply, if_neg (hempty i j), Matrix.zero_apply]
    have hone : fPoly (vertDel G u) = 1 := by
      simp only [fPoly, hzero, sub_zero, Matrix.det_one]
    rw [hone]
    exact isRelPrime_one_right
  · -- General case (non-trivial subgraph): needs evaluation + induction argument.
    sorry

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
  have hcop_Gu : IsRelPrime (fPoly (vertDel G u)) (fPoly (vertDel (vertDel G u) v)) :=
    lem_coprime (vertDel G u) v hv_noniso_Gu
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
  have hcop_Gu : IsRelPrime (fPoly (vertDel G u)) (fPoly (vertDel (vertDel G u) v)) :=
    lem_coprime (vertDel G u) v hv_noniso_Gu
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
  sorry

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
  -- Let e = s(u,v), A = fPoly (edgeDel G e), B = fPoly (bothDel G u v)
  -- Step 1: bridge factored form
  have hfact := fPoly_bridge_eq G u v hAdj hBridge
  -- Step 2: coprimality (IsRelPrime): any common divisor of A = f_{G-e} and B = f_{G-u-v} is a unit.
  -- Bridge means u and v have degree ≥ 1 in G (endpoints of the bridge), and G has ≥ 2 edges
  -- so G-e has ≥ 1 edge, so both u,v have other neighbours. Then lem_coprime2b applies.
  have hcop : IsRelPrime (fPoly (edgeDel G s(u, v))) (fPoly (bothDel G u v)) := by
    sorry -- follows from lem_coprime2b (bridge implies degree ≥ 2 at u and v)
  -- Step 3: A = fPoly (edgeDel G e) is not a square (G-e has ≥ 1 edge since G has ≥ 2 edges)
  have hnsqA : ¬IsSquare (fPoly (edgeDel G s(u, v))) := by
    apply lem_nosquare
    -- G has ≥ 2 edges; pick two distinct edges; one must differ from s(u,v)
    obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < G.edgeFinset.card)
    rcases ne_or_eq e₁ s(u, v) with h | rfl
    · obtain ⟨a, b, rfl⟩ : ∃ a b : Fin n, e₁ = s(a, b) :=
        Sym2.ind (fun a b => ⟨a, b, rfl⟩) e₁
      refine ⟨a, b, (edgeDel_adj G s(u, v) a b).mpr ⟨?_, h⟩⟩
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he₁; exact he₁
    · obtain ⟨a, b, rfl⟩ : ∃ a b : Fin n, e₂ = s(a, b) :=
        Sym2.ind (fun a b => ⟨a, b, rfl⟩) e₂
      refine ⟨a, b, (edgeDel_adj G s(u, v) a b).mpr ⟨?_, hne.symm⟩⟩
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he₂; exact he₂
  -- Step 4: fPoly G ≠ unit: specialize X_{s(u,v)}→X, others→0 giving 1-X²,
  -- which evaluates at X=2 to -3, a non-unit of ℤ.
  have hnotunit : ¬IsUnit (fPoly G) := by
    intro hunit
    have hphi := fPoly_specialise_one_edge G u v hAdj
    let φ : MvPolynomial (Sym2 (Fin n)) ℤ →+* Polynomial ℤ :=
      MvPolynomial.eval₂Hom Polynomial.C
        (fun e : Sym2 (Fin n) => if e = s(u, v) then Polynomial.X else 0)
    have hunit' : IsUnit (1 - Polynomial.X ^ 2 : Polynomial ℤ) := by
      have := hunit.map φ; rwa [hphi] at this
    have heval : Polynomial.eval (2 : ℤ) (1 - Polynomial.X ^ 2 : Polynomial ℤ) = -3 := by
      norm_num
    have hunit'' : IsUnit ((-3 : ℤ)) := by
      have := hunit'.map (Polynomial.evalRingHom (2 : ℤ))
      simp only [Polynomial.coe_evalRingHom, heval] at this
      exact this
    exact absurd hunit'' (by rw [Int.isUnit_iff]; norm_num)
  -- Step 5: algebraic irreducibility of A - c² * B.
  set A := fPoly (edgeDel G s(u, v)) with hA_def
  set B := fPoly (bothDel G u v) with hB_def
  set c := (MvPolynomial.X (s(u, v)) : MvPolynomial (Sym2 (Fin n)) ℤ) with hc_def
  -- degreeOf c A = 0: A = fPoly(edgeDel G e) is free of X_e (edge e absent from G-e).
  have hdegA : MvPolynomial.degreeOf s(u, v) A = 0 := by
    rw [hA_def]; exact fPoly_edgeDel_degreeOf_evar G s(u, v)
  -- degreeOf c B = 0: B = fPoly(bothDel G u v) = fPoly(vertDel(vertDel G u) v) is free of X_e.
  have hdegB : MvPolynomial.degreeOf s(u, v) B = 0 := by
    have h := fPoly_vertDel_degreeOf_uvar (vertDel G u) v u
    rwa [show s(v, u) = s(u, v) from Sym2.eq_swap] at h
  -- fPoly G ≠ 0: its constant term is 1.
  have hG_ne : fPoly G ≠ 0 := by
    intro h; have := fPoly_constantTerm G; simp [h] at this
  -- degreeOf c (fPoly G) = 2: upper bound ≤ 2 from hfact; lower bound ≥ 2 from B ≠ 0 monomial.
  have hdegG : MvPolynomial.degreeOf s(u, v) (fPoly G) = 2 := by
    have hc_ne : (c : MvPolynomial (Sym2 (Fin n)) ℤ) ≠ 0 := by simp [hc_def]
    have hB_ne : B ≠ 0 := by
      intro h
      rw [hB_def] at h
      have := fPoly_constantTerm (bothDel G u v)
      rw [h, map_zero] at this
      exact one_ne_zero this.symm
    have hc2_ne : c ^ 2 ≠ 0 := pow_ne_zero _ hc_ne
    have hdc2B : MvPolynomial.degreeOf s(u, v) (c ^ 2 * B) = 2 := by
      rw [MvPolynomial.degreeOf_mul_eq hc2_ne hB_ne, hdegB, add_zero,
          MvPolynomial.degreeOf_pow_eq _ _ _ hc_ne, hc_def, MvPolynomial.degreeOf_X]
      simp
    apply le_antisymm
    · -- Upper bound ≤ 2
      rw [hfact]
      calc MvPolynomial.degreeOf s(u, v) (A - c ^ 2 * B)
          ≤ max (MvPolynomial.degreeOf s(u, v) A)
              (MvPolynomial.degreeOf s(u, v) (c ^ 2 * B)) :=
            MvPolynomial.degreeOf_sub_le _ _ _
        _ = max 0 2 := by rw [hdegA, hdc2B]
        _ = 2 := by norm_num
    · -- Lower bound ≥ 2: take any monomial m₀ ∈ B, show A - c²*B has a monomial at c-degree 2.
      rw [hfact]
      obtain ⟨m₀, hm₀⟩ := MvPolynomial.ne_zero_iff.mp hB_ne
      -- m₁ = m₀ + Finsupp.single s(u,v) 2 has c-degree ≥ 2 and appears in (A - c²*B).support
      set m₁ := m₀ + Finsupp.single s(u, v) 2
      have hc2_mono : c ^ 2 = MvPolynomial.monomial (Finsupp.single s(u, v) 2) (1 : ℤ) := by
        rw [hc_def, MvPolynomial.X_pow_eq_monomial]
      -- coeff m₁ (c²*B) = coeff m₀ B ≠ 0
      have hcoeff_c2B : MvPolynomial.coeff m₁ (c ^ 2 * B) = MvPolynomial.coeff m₀ B := by
        rw [hc2_mono]
        have hm₁_eq : m₁ = Finsupp.single s(u, v) 2 + m₀ := by
          simp [m₁, add_comm]
        rw [hm₁_eq, MvPolynomial.coeff_monomial_mul, one_mul]
      -- coeff m₁ A = 0 (m₁(s(u,v)) ≥ 2, but every monomial of A has c-degree 0)
      have hm1_suv : m₁ s(u, v) = m₀ s(u, v) + 2 := by
        simp [m₁, Finsupp.add_apply, Finsupp.single_apply]
      have hcoeff_A : MvPolynomial.coeff m₁ A = 0 := by
        have h : m₁ ∉ A.support := by
          intro hm₁A
          have hlt := (MvPolynomial.degreeOf_lt_iff (by norm_num : 0 < 1)).mp
            (show MvPolynomial.degreeOf s(u, v) A < 1 by omega) m₁ hm₁A
          rw [hm1_suv] at hlt
          omega
        simp only [MvPolynomial.mem_support_iff, ne_eq, not_not] at h
        exact h
      -- coeff m₁ (A - c²*B) ≠ 0
      have hcoeff_ne : MvPolynomial.coeff m₁ (A - c ^ 2 * B) ≠ 0 := by
        simp only [MvPolynomial.coeff_sub, hcoeff_A, zero_sub, ne_eq, neg_eq_zero]
        rwa [hcoeff_c2B]
      -- degreeOf s(u,v) (A - c²*B) ≥ m₁(s(u,v)) ≥ 2
      apply le_trans _ (MvPolynomial.monomial_le_degreeOf s(u, v)
        (MvPolynomial.mem_support_iff.mpr hcoeff_ne))
      rw [hm1_suv]; omega
  -- Irreducibility: ¬IsUnit and any factorisation has a unit factor.
  rw [show fPoly G = A - c ^ 2 * B from hfact]
  refine ⟨fun h => hnotunit (hfact.symm ▸ h), fun p q hpq => ?_⟩
  -- A - c^2*B = p*q implies p*q ≠ 0.
  have hAB_ne : A - c ^ 2 * B ≠ 0 := hfact.symm ▸ hG_ne
  have hpq_ne : p * q ≠ 0 := hpq ▸ hAB_ne
  have hp_ne : p ≠ 0 := left_ne_zero_of_mul hpq_ne
  have hq_ne : q ≠ 0 := right_ne_zero_of_mul hpq_ne
  -- degreeOf c p + degreeOf c q = 2.
  have hdeg_sum : MvPolynomial.degreeOf s(u, v) p + MvPolynomial.degreeOf s(u, v) q = 2 := by
    have hmul := MvPolynomial.degreeOf_mul_eq (n := s(u, v)) hp_ne hq_ne
    have hpq_deg : MvPolynomial.degreeOf s(u, v) (p * q) = 2 := by
      conv_lhs => rw [← hpq, show A - c ^ 2 * B = fPoly G from hfact.symm]
      exact hdegG
    linarith
  -- Case split on (degreeOf c p, degreeOf c q).
  rcases Nat.lt_or_ge (MvPolynomial.degreeOf s(u, v) p) 1 with hp0 | hp1
  · -- degreeOf c p = 0: p is c-free, so p | A and p | B → p is a unit.
    left
    have hdp : MvPolynomial.degreeOf s(u, v) p = 0 := Nat.lt_one_iff.mp hp0
    sorry
  · rcases Nat.lt_or_ge (MvPolynomial.degreeOf s(u, v) q) 1 with hq0 | hq1
    · -- degreeOf c q = 0: symmetric — q is a unit.
      right
      have hdq : MvPolynomial.degreeOf s(u, v) q = 0 := Nat.lt_one_iff.mp hq0
      sorry
    · -- degreeOf c p = 1 and degreeOf c q = 1: derive A*B = square, contradicting ¬IsSquare A.
      exfalso
      have hdp1 : MvPolynomial.degreeOf s(u, v) p = 1 := by omega
      have hdq1 : MvPolynomial.degreeOf s(u, v) q = 1 := by omega
      sorry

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
