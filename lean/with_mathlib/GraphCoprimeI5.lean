import GraphCoprimeI3
import GraphCoprimeI4

/-! GraphCoprimeI5: thm_irred' : connected graph with at least two edges has irreducible f_G. -/

namespace GraphCoprime

open Classical

theorem exists_two_nbrs {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (hE : 2 ≤ G.edgeFinset.card) : ∃ u w w', w ≠ w' ∧ G.Adj u w ∧ G.Adj u w' := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨e1, he1, e2, he2, hne⟩ := Finset.one_lt_card.1 hE
  induction e1 using Sym2.ind with | h a b => ?_
  induction e2 using Sym2.ind with | h c d => ?_
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he1 he2
  have uniq : ∀ x y, G.Adj x y → ∀ z, G.Adj x z → z = y := by
    intro x y hxy z hxz
    by_contra hz
    exact hcon x z y hz hxz hxy
  have closed : ∀ v x (p : G.Walk v x), (v = a ∨ v = b) → (x = a ∨ x = b) := by
    intro v x p
    induction p with
    | nil => exact id
    | cons h p ih =>
      intro hv
      apply ih
      rcases hv with h1 | h1
      · rw [h1] at h; right; exact uniq _ _ he1 _ h
      · rw [h1] at h; left; exact uniq _ _ he1.symm _ h
  obtain ⟨pc⟩ := hG.preconnected a c
  obtain ⟨pd⟩ := hG.preconnected a d
  have hc := closed _ _ pc (Or.inl rfl)
  have hd := closed _ _ pd (Or.inl rfl)
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
  · exact he2.ne rfl
  · exact hne rfl
  · exact hne Sym2.eq_swap
  · exact he2.ne rfl

theorem thm_irred' {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (hE : 2 ≤ G.edgeFinset.card) : Irreducible (fPoly G) := by
  obtain ⟨u, w, w', hne, hw, hw'⟩ := exists_two_nbrs G hG hE
  obtain ⟨h0, h2⟩ := rho_data G u w w' hw hw' hne
  exact irred_of_data G u ⟨w, hw⟩ (fun i _ _ => Or.inl (hG.preconnected i u))
    (rhoH u w w') h0 h2

end GraphCoprime

#print axioms GraphCoprime.thm_irred'
