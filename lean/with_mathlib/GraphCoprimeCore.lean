import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! GraphCoprimeCore: minimal prelude copied verbatim from GraphCoprime.lean (narrow imports). -/

namespace GraphCoprime

open Classical MvPolynomial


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

end GraphCoprime

#print axioms GraphCoprime.fPoly_constantTerm
#print axioms GraphCoprime.fPoly_eval_zero_vertDel
#print axioms GraphCoprime.dvd_vertDel_free_uvar
#print axioms GraphCoprime.fPoly_edgeDel_degreeOf_evar
