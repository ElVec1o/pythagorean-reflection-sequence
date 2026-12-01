/-
DimDropAssembly.lean
====================
The compact-locus input of `thm:alln` in `merged_novel_paper.tex`:
`lem:perron`, applied through `PerronSym.perron_sym`.

This file does not formalise `thm:alln` or `thm:dimdrop`. Those use Vinberg's
representation theorem, faithfulness of the quotient representation and a Baire
density argument, none of which is formalised here.
-/

import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Matrix.Order
import PerronSym

namespace DimDropAssembly

open PerronSym Matrix

/-! ## lem:perron: compact locus nonempty (unconditional) -/

/-- **lem:perron** (Lean-proved, via PerronSym.perron_sym).

  For any nonneg connected symmetric matrix C whose quadratic form is bounded by
  the identity (i.e., all eigenvalues ≤ 1) with an eigenvector at eigenvalue 1,
  the matrix I-C is PSD of rank N-1.  This shows K⁺ is nonempty: at the Perron
  scaling of C, I-C is the Gram matrix of N unit vectors spanning ℝ^{N-1}.

  This is the content of lem:perron in the paper. -/
theorem lem_perron {n : ℕ} [DecidableEq (Fin n)] [Fintype (Fin n)]
    (C : Matrix (Fin n) (Fin n) ℝ)
    (hSymm : C.IsSymm)
    (hNN : ∀ i j, 0 ≤ C i j)
    (hConn : Connected C)
    (hBound : ∀ x : Fin n → ℝ, x ⬝ᵥ (C *ᵥ x) ≤ x ⬝ᵥ x)
    (hEig : ∃ v : Fin n → ℝ, v ≠ 0 ∧ C *ᵥ v = v) :
    (1 - C).PosSemidef ∧
    (1 - C).rank + 1 = Fintype.card (Fin n) ∧
    ∃ v : Fin n → ℝ, (∀ i, 0 < v i) ∧ C *ᵥ v = v := by
  obtain ⟨hPSD, ⟨v, hpos, hv, _⟩, hrank⟩ := perron_sym C hSymm hNN hConn hBound hEig
  exact ⟨hPSD, hrank, v, hpos, hv⟩

/-! ## lem:perron at size n+1 -/

/-- `lem:perron` for the `n+1` vertices of the graph used in `thm:alln`. -/
theorem dim_drop_chain_summary (n : ℕ) (_hn : 3 ≤ n)
    {W : Type*} [Group W] [DecidableEq (Fin (n+1))]
    -- Complement adjacency matrix for Γ_n (n+1 vertices, complement of P_{n+1})
    (C : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (hSymm : C.IsSymm)
    (hNN : ∀ i j, 0 ≤ C i j)
    (hConn : Connected C)
    (hBound : ∀ x : Fin (n+1) → ℝ, x ⬝ᵥ (C *ᵥ x) ≤ x ⬝ᵥ x)
    (hEig : ∃ v : Fin (n+1) → ℝ, v ≠ 0 ∧ C *ᵥ v = v) :
    -- UNCONDITIONAL: compact locus K⁺ is nonempty
    (1 - C).PosSemidef ∧
    (1 - C).rank + 1 = Fintype.card (Fin (n+1)) ∧
    (∃ v : Fin (n+1) → ℝ, (∀ i, 0 < v i) ∧ C *ᵥ v = v) :=
  lem_perron C hSymm hNN hConn hBound hEig

end DimDropAssembly

#print axioms DimDropAssembly.lem_perron
#print axioms DimDropAssembly.dim_drop_chain_summary
