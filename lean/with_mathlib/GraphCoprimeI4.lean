import GraphCoprimeI3
import GraphCoprimeS3

/-! GraphCoprimeI4: the specialisation rho : Z[X_e] -> Z (x_uw, x_uw' -> 1, rest -> 0). -/

namespace GraphCoprime

open Classical

theorem rho_congr {n : ℕ} (G H : SimpleGraph (Fin n)) (ρ : MvPolynomial (Sym2 (Fin n)) ℤ →+* ℤ)
    (h : ∀ i j, ρ (adjMatrix G i j) = ρ (adjMatrix H i j)) : ρ (fPoly G) = ρ (fPoly H) := by
  have key : ∀ K : SimpleGraph (Fin n), ρ (fPoly K) = ((1 - adjMatrix K).map ρ).det := by
    intro K; simp [fPoly, RingHom.map_det]
  rw [key, key]
  congr 1
  refine Matrix.ext fun i j => ?_
  simp [Matrix.sub_apply, Matrix.one_apply, h i j]

noncomputable def rhoH {n : ℕ} (u w w' : Fin n) : MvPolynomial (Sym2 (Fin n)) ℤ →+* ℤ :=
  MvPolynomial.eval (fun e => if e = s(u, w) ∨ e = s(u, w') then (1 : ℤ) else 0)

theorem rhoH_X {n : ℕ} (u w w' : Fin n) (e : Sym2 (Fin n)) :
    rhoH u w w' (MvPolynomial.X e) = if e = s(u, w) ∨ e = s(u, w') then 1 else 0 := by
  simp [rhoH]

/-- the two-edge star subgraph of G -/
def starH {n : ℕ} (G : SimpleGraph (Fin n)) (u w w' : Fin n) : SimpleGraph (Fin n) where
  Adj i j := G.Adj i j ∧ (s(i, j) = s(u, w) ∨ s(i, j) = s(u, w'))
  symm := fun {i j} h => ⟨G.symm h.1, by rw [Sym2.eq_swap]; exact h.2⟩
  loopless := ⟨fun v h => G.loopless.irrefl v h.1⟩

theorem starH_adj_iff {n : ℕ} (G : SimpleGraph (Fin n)) (u w w' : Fin n)
    (hw : G.Adj u w) (hw' : G.Adj u w') (x y : Fin n) :
    (starH G u w w').Adj x y ↔
      (x = u ∧ (y = w ∨ y = w')) ∨ (y = u ∧ (x = w ∨ x = w')) := by
  simp only [starH, Sym2.eq_iff]
  constructor
  · rintro ⟨_, (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩
    · exact Or.inl ⟨h1, Or.inl h2⟩
    · exact Or.inr ⟨h2, Or.inl h1⟩
    · exact Or.inl ⟨h1, Or.inr h2⟩
    · exact Or.inr ⟨h2, Or.inr h1⟩
  · rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩)
    · exact ⟨hw, Or.inl (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨hw', Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨hw.symm, Or.inl (Or.inr ⟨rfl, rfl⟩)⟩
    · exact ⟨hw'.symm, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩

theorem rho_adj {n : ℕ} (K : SimpleGraph (Fin n)) (ρ : MvPolynomial (Sym2 (Fin n)) ℤ →+* ℤ)
    (i j : Fin n) :
    ρ (adjMatrix K i j) = if K.Adj i j then ρ (MvPolynomial.X s(i, j)) else 0 := by
  simp only [adjMatrix, Matrix.of_apply]
  by_cases h : K.Adj i j
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, map_zero]

theorem rho_vertDel {n : ℕ} (G : SimpleGraph (Fin n)) (u w w' : Fin n) :
    rhoH u w w' (fPoly (vertDel G u)) = 1 := by
  have h := rho_congr (vertDel G u) ⊥ (rhoH u w w') (by
    intro i j
    rw [rho_adj, rho_adj]
    by_cases ha : (vertDel G u).Adj i j
    · have hne : ¬ (s(i, j) = s(u, w) ∨ s(i, j) = s(u, w')) := by
        simp only [Sym2.eq_iff]
        have h1 := ha.2.1
        have h2 := ha.2.2
        tauto
      rw [if_pos ha, if_neg (by simp), rhoH_X, if_neg hne]
    · rw [if_neg ha, if_neg (by simp)])
  rw [h, fPoly_edgeless ⊥ (by simp)]
  simp

theorem rho_G_eq_star {n : ℕ} (G : SimpleGraph (Fin n)) (u w w' : Fin n) :
    rhoH u w w' (fPoly G) = rhoH u w w' (fPoly (starH G u w w')) := by
  refine rho_congr _ _ _ (fun i j => ?_)
  rw [rho_adj, rho_adj]
  by_cases ha : G.Adj i j
  · by_cases hc : (s(i, j) = s(u, w) ∨ s(i, j) = s(u, w'))
    · rw [if_pos ha, if_pos (show (starH G u w w').Adj i j from ⟨ha, hc⟩)]
    · rw [if_pos ha, if_neg (show ¬ (starH G u w w').Adj i j from fun h => hc h.2),
        rhoH_X, if_neg hc]
  · rw [if_neg ha, if_neg (show ¬ (starH G u w w').Adj i j from fun h => ha h.1)]

theorem rho_star {n : ℕ} (G : SimpleGraph (Fin n)) (u w w' : Fin n)
    (hw : G.Adj u w) (hw' : G.Adj u w') (hne : w ≠ w') :
    rhoH u w w' (fPoly (starH G u w w')) = -1 := by
  set H := starH G u w w' with hH
  have hiff := starH_adj_iff G u w w' hw hw'
  have huw : u ≠ w := hw.ne
  have huw' : u ≠ w' := hw'.ne
  have hAw : H.Adj w u := (hiff w u).2 (Or.inr ⟨rfl, Or.inl rfl⟩)
  have hAw' : H.Adj w' u := (hiff w' u).2 (Or.inr ⟨rfl, Or.inr rfl⟩)
  have hDw : ∀ v, H.Adj w v → v = u := by
    intro v hv
    rcases (hiff w v).1 hv with ⟨h, _⟩ | ⟨h, _⟩
    · exact absurd h.symm huw
    · exact h
  have e1 := fPoly_pendant H w u hAw hDw
  have e0 : fPoly (bothDel H w u) = 1 := by
    refine fPoly_edgeless _ ?_
    intro i j h
    simp only [bothDel, vertDel_adj] at h
    obtain ⟨⟨h1, _, _⟩, hiu, hju⟩ := h
    rcases (hiff i j).1 h1 with ⟨h, _⟩ | ⟨h, _⟩
    · exact hiu h
    · exact hju h
  set K := vertDel H w with hK
  have hKa : K.Adj w' u := ⟨hAw', hne.symm, huw⟩
  have hKd : ∀ v, K.Adj w' v → v = u := by
    intro v hv
    rcases (hiff w' v).1 hv.1 with ⟨h, _⟩ | ⟨h, _⟩
    · exact absurd h.symm huw'
    · exact h
  have e2 := fPoly_pendant K w' u hKa hKd
  have e3 : fPoly (vertDel K w') = 1 := by
    refine fPoly_edgeless _ ?_
    intro i j h
    simp only [hK, vertDel_adj] at h
    obtain ⟨⟨h1, hiw, hjw⟩, hiw', hjw'⟩ := h
    rcases (hiff i j).1 h1 with ⟨h, h'⟩ | ⟨h, h'⟩
    · rcases h' with h' | h'
      · exact hjw h'
      · exact hjw' h'
    · rcases h' with h' | h'
      · exact hiw h'
      · exact hiw' h'
  have e4 : fPoly (bothDel K w' u) = 1 := by
    refine fPoly_edgeless _ ?_
    intro i j h
    simp only [bothDel, hK, vertDel_adj] at h
    obtain ⟨⟨⟨h1, _, _⟩, _, _⟩, hiu, hju⟩ := h
    rcases (hiff i j).1 h1 with ⟨h, _⟩ | ⟨h, _⟩
    · exact hiu h
    · exact hju h
  rw [e1, e0, e2, e3, e4]
  have r1 : rhoH u w w' (MvPolynomial.X s(w, u)) = 1 := by
    rw [rhoH_X, if_pos (Or.inl Sym2.eq_swap)]
  have r2 : rhoH u w w' (MvPolynomial.X s(w', u)) = 1 := by
    rw [rhoH_X, if_pos (Or.inr Sym2.eq_swap)]
  simp [r1, r2]

theorem rho_data {n : ℕ} (G : SimpleGraph (Fin n)) (u w w' : Fin n)
    (hw : G.Adj u w) (hw' : G.Adj u w') (hne : w ≠ w') :
    rhoH u w w' (fPoly (vertDel G u)) = 1 ∧
      rhoH u w w' (fPoly G - fPoly (vertDel G u)) = -2 := by
  refine ⟨rho_vertDel G u w w', ?_⟩
  rw [map_sub, rho_G_eq_star, rho_star G u w w' hw hw' hne, rho_vertDel]
  norm_num

end GraphCoprime

#print axioms GraphCoprime.rho_data
