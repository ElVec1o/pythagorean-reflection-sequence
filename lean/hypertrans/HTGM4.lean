import HTGM1

/-!
# HTGM4: the marked metric of `Γ` (hull enlarged by a set of marked edges)

`E : Int → Prop` is a set of marked edges (for `prop:label`: the edges with a nontrivial label).  `hull(g, E)` is the
smallest interval of vertices containing `hull(g)` and both ends of every marked edge, and
`ellE g E = Σ_{j ∈ hull(g,E)} w(x_j) + V(g)`.  Statements here: the exact step formulas (`stepAE`, `stepAiE`,
`stepNuE`), valid for ANY change of the mark of the crossed edge, and the 1-Lipschitz property.  No `F`, core Lean only.
-/

namespace HTGM4

open HTGM1 Classical

/-- a set of edges inside the window `[-N, N)` -/
def SuppP (E : Int → Prop) (N : Nat) : Prop :=
  ∀ j : Int, ((N : Int) ≤ j ∨ j < -(N : Int)) → ¬ E j

/-- marked vertices: those of `HTGM1.Mk`, and both ends of every marked edge -/
def MkE (g : G) (E : Int → Prop) (v : Int) : Prop := Mk g v ∨ E v ∨ E (v - 1)

/-- edge `j` lies in `hull(g, E)` -/
def InHullE (g : G) (E : Int → Prop) (j : Int) : Prop :=
  (∃ u, u ≤ j ∧ MkE g E u) ∧ (∃ v, j + 1 ≤ v ∧ MkE g E v)

/-- edge term: `w(x_j)` on the edges of `hull(g, E)`, `0` elsewhere -/
noncomputable def eTE (g : G) (E : Int → Prop) (j : Int) : Nat :=
  if xf g j = 0 then (if InHullE g E j then 2 else 0) else (xf g j).natAbs

/-- `Σ_{j ∈ hull(g,E)} w(x_j) + V(g)` -/
noncomputable def ellE (g : G) (E : Int → Prop) : Nat := fsum (eTE g E) + fsum (vT g)

/-- remove the mark of the edge `e` -/
def clear (E : Int → Prop) (e : Int) : Int → Prop := fun j => E j ∧ j ≠ e

theorem ellE_congr {g : G} {E E' : Int → Prop} (h : ∀ j, E j ↔ E' j) : ellE g E = ellE g E' := by
  have : E = E' := funext fun j => propext (h j)
  rw [this]

theorem SuppP.agree {E E' : Int → Prop} {N : Nat} (h : SuppP E N) (e : Int)
    (hA : ∀ j, j ≠ e → (E' j ↔ E j)) : SuppP E' (N + e.natAbs + 1) := by
  intro j hj hE'
  exact h j (by omega) ((hA j (by omega)).1 hE')

theorem supp_eTE (g : G) {E : Int → Prop} (hE : ∃ N, SuppP E N) : ∃ N, SuppNat (eTE g E) N := by
  obtain ⟨N, hN⟩ := g.fin
  obtain ⟨M, hM⟩ := hE
  refine ⟨N + M + g.k.natAbs + 2, fun j hj => ?_⟩
  have hx : xf g j = 0 := xf_zero g hN j (by omega)
  have hH : ¬ InHullE g E j := by
    rintro ⟨⟨u, hu, hmu⟩, ⟨v, hv, hmv⟩⟩
    rcases hj with hj | hj
    · rcases hmv with (h | h | h | h) | h | h
      · omega
      · omega
      · exact h (xf_zero g hN v (by omega))
      · exact h (xf_zero g hN (v - 1) (by omega))
      · exact hM v (by omega) h
      · exact hM (v - 1) (by omega) h
    · rcases hmu with (h | h | h | h) | h | h
      · omega
      · omega
      · exact h (xf_zero g hN u (by omega))
      · exact h (xf_zero g hN (u - 1) (by omega))
      · exact hM u (by omega) h
      · exact hM (u - 1) (by omega) h
  unfold eTE
  rw [if_pos hx, if_neg hH]

theorem MkE_iff {g h : G} {E E' : Int → Prop} {e v : Int}
    (hx : ∀ j, j ≠ e → xf g j = xf h j) (hE : ∀ j, j ≠ e → (E j ↔ E' j))
    (hg : e ≤ g.k ∧ g.k ≤ e + 1) (hh : e ≤ h.k ∧ h.k ≤ e + 1) (hv : v + 1 ≤ e ∨ e + 2 ≤ v) :
    MkE g E v ↔ MkE h E' v := by
  unfold MkE
  rw [Mk_iff hx hg hh hv, hE v (by omega), hE (v - 1) (by omega)]

theorem MkE_k (g : G) (E : Int → Prop) : MkE g E g.k := Or.inl (Or.inr (Or.inl rfl))

/-- Hulls agree off the edge `e` that was crossed, whatever happens to the mark of `e`. -/
theorem hullE_iff {g h : G} {E E' : Int → Prop} {e j : Int}
    (hx : ∀ j, j ≠ e → xf g j = xf h j) (hE : ∀ j, j ≠ e → (E j ↔ E' j))
    (hg : e ≤ g.k ∧ g.k ≤ e + 1) (hh : e ≤ h.k ∧ h.k ≤ e + 1) (hj : j ≠ e) :
    InHullE g E j ↔ InHullE h E' j := by
  unfold InHullE
  by_cases hje : j < e
  · have L : (∃ u, u ≤ j ∧ MkE g E u) ↔ (∃ u, u ≤ j ∧ MkE h E' u) :=
      ⟨fun ⟨u, hu, hm⟩ => ⟨u, hu, (MkE_iff hx hE hg hh (by omega)).1 hm⟩,
       fun ⟨u, hu, hm⟩ => ⟨u, hu, (MkE_iff hx hE hg hh (by omega)).2 hm⟩⟩
    have Rg : ∃ v, j + 1 ≤ v ∧ MkE g E v := ⟨g.k, by omega, MkE_k g E⟩
    have Rh : ∃ v, j + 1 ≤ v ∧ MkE h E' v := ⟨h.k, by omega, MkE_k h E'⟩
    rw [L]
    exact ⟨fun ⟨a, _⟩ => ⟨a, Rh⟩, fun ⟨a, _⟩ => ⟨a, Rg⟩⟩
  · have R : (∃ v, j + 1 ≤ v ∧ MkE g E v) ↔ (∃ v, j + 1 ≤ v ∧ MkE h E' v) :=
      ⟨fun ⟨v, hv, hm⟩ => ⟨v, hv, (MkE_iff hx hE hg hh (by omega)).1 hm⟩,
       fun ⟨v, hv, hm⟩ => ⟨v, hv, (MkE_iff hx hE hg hh (by omega)).2 hm⟩⟩
    have Lg : ∃ u, u ≤ j ∧ MkE g E u := ⟨g.k, by omega, MkE_k g E⟩
    have Lh : ∃ u, u ≤ j ∧ MkE h E' u := ⟨h.k, by omega, MkE_k h E'⟩
    rw [R]
    exact ⟨fun ⟨_, b⟩ => ⟨Lh, b⟩, fun ⟨_, b⟩ => ⟨Lg, b⟩⟩

theorem eTE_congr {g h : G} {E E' : Int → Prop} {e : Int}
    (hx : ∀ j, j ≠ e → xf g j = xf h j) (hE : ∀ j, j ≠ e → (E j ↔ E' j))
    (hg : e ≤ g.k ∧ g.k ≤ e + 1) (hh : e ≤ h.k ∧ h.k ≤ e + 1) (j : Int) (hj : j ≠ e) :
    eTE g E j = eTE h E' j := by
  have hH := hullE_iff hx hE hg hh hj
  unfold eTE
  rw [hx j hj]
  by_cases h1 : InHullE g E j
  · rw [if_pos h1, if_pos (hH.1 h1)]
  · rw [if_neg h1, if_neg (fun h2 => h1 (hH.2 h2))]

/-- exact step formula for `a`; the mark of the crossed edge `k` may change in any way -/
theorem stepAE (g : G) {E E' : Int → Prop} (hE : ∃ N, SuppP E N)
    (hA : ∀ j, j ≠ g.k → (E' j ↔ E j)) :
    ellE (actA g) E' + eTE g E g.k = ellE g E + eTE (actA g) E' g.k := by
  have hV : vT (actA g) = vT g := funext (vT_actA g)
  have hE' : ∃ N, SuppP E' N := by
    obtain ⟨N, hN⟩ := hE
    exact ⟨_, hN.agree g.k hA⟩
  obtain ⟨N1, h1⟩ := supp_eTE g hE
  obtain ⟨N2, h2⟩ := supp_eTE (actA g) hE'
  have hx : ∀ j, j ≠ g.k → xf g j = xf (actA g) j := fun j hj => by
    rw [xf_actA, if_neg hj]; omega
  have := fsum_point h1 h2 g.k (fun j hj =>
    eTE_congr hx (fun j hj => (hA j hj).symm) ⟨Int.le_refl _, by omega⟩
      (show g.k ≤ g.k + 1 ∧ g.k + 1 ≤ g.k + 1 from ⟨by omega, by omega⟩) j hj)
  unfold ellE
  rw [hV]
  omega

/-- exact step formula for `a⁻¹`; the mark of the crossed edge `k - 1` may change in any way -/
theorem stepAiE (g : G) {E E' : Int → Prop} (hE : ∃ N, SuppP E N)
    (hA : ∀ j, j ≠ g.k - 1 → (E' j ↔ E j)) :
    ellE (actAi g) E' + eTE g E (g.k - 1) = ellE g E + eTE (actAi g) E' (g.k - 1) := by
  have hV : vT (actAi g) = vT g := funext (vT_actAi g)
  have hE' : ∃ N, SuppP E' N := by
    obtain ⟨N, hN⟩ := hE
    exact ⟨_, hN.agree (g.k - 1) hA⟩
  obtain ⟨N1, h1⟩ := supp_eTE g hE
  obtain ⟨N2, h2⟩ := supp_eTE (actAi g) hE'
  have hx : ∀ j, j ≠ g.k - 1 → xf g j = xf (actAi g) j := fun j hj => by
    rw [xf_actAi, if_neg hj]; omega
  have := fsum_point h1 h2 (g.k - 1) (fun j hj =>
    eTE_congr hx (fun j hj => (hA j hj).symm)
      (show g.k - 1 ≤ g.k ∧ g.k ≤ g.k - 1 + 1 from ⟨by omega, by omega⟩)
      (show g.k - 1 ≤ g.k - 1 ∧ g.k - 1 ≤ g.k - 1 + 1 from ⟨by omega, by omega⟩) j hj)
  unfold ellE
  rw [hV]
  omega

theorem stepNuE (g : G) (E : Int → Prop) :
    ellE (actNu g) E + vT g g.k = ellE g E + vT (actNu g) g.k := by
  have hE : eTE (actNu g) E = eTE g E := rfl
  obtain ⟨N1, h1⟩ := supp_vT g
  obtain ⟨N2, h2⟩ := supp_vT (actNu g)
  have := fsum_point h1 h2 g.k (fun j hj => by
    show (cc g j + (if j = g.k then (bif g.s then 1 else 0) else 0)).natAbs
      = (cc g j + (if j = g.k then (bif !g.s then 1 else 0) else 0)).natAbs
    rw [if_neg hj, if_neg hj])
  unfold ellE
  rw [hE]
  omega

theorem eTE_ne {g : G} {E : Int → Prop} {j : Int} (h : xf g j ≠ 0) : eTE g E j = (xf g j).natAbs := by
  unfold eTE; rw [if_neg h]

theorem eTE_in {g : G} {E : Int → Prop} {j : Int} (h : xf g j = 0) (hH : InHullE g E j) :
    eTE g E j = 2 := by
  unfold eTE; rw [if_pos h, if_pos hH]

theorem eTE_out {g : G} {E : Int → Prop} {j : Int} (h : xf g j = 0) (hH : ¬ InHullE g E j) :
    eTE g E j = 0 := by
  unfold eTE; rw [if_pos h, if_neg hH]

theorem eTE_zero_cases {g : G} {E : Int → Prop} {j : Int} (h : xf g j = 0) :
    eTE g E j = 0 ∨ eTE g E j = 2 := by
  by_cases hH : InHullE g E j
  · exact Or.inr (eTE_in h hH)
  · exact Or.inl (eTE_out h hH)

theorem eTE_step {g h : G} {E E' : Int → Prop} {j : Int}
    (hd : xf h j = xf g j + 1 ∨ xf h j = xf g j - 1) : eTE h E' j ≤ eTE g E j + 1 := by
  by_cases h1 : xf g j = 0
  · have h2 : xf h j ≠ 0 := by omega
    rw [eTE_ne h2]
    rcases eTE_zero_cases (E := E) h1 with e | e <;> rw [e] <;> omega
  · by_cases h2 : xf h j = 0
    · rw [eTE_ne h1]
      rcases eTE_zero_cases (E := E') h2 with e | e <;> rw [e] <;> omega
    · rw [eTE_ne h1, eTE_ne h2]; omega

/-- `ellE` is 1-Lipschitz along `a`, for any change of the mark of the crossed edge -/
theorem ellE_A_le (g : G) {E E' : Int → Prop} (hE : ∃ N, SuppP E N)
    (hA : ∀ j, j ≠ g.k → (E' j ↔ E j)) : ellE (actA g) E' ≤ ellE g E + 1 := by
  have h := stepAE g hE hA
  have hs := eTE_step (g := g) (h := actA g) (E := E) (E' := E') (j := g.k) (by
    rw [xf_actA, if_pos rfl]; rcases sg_cases g.s with e | e <;> rw [e] <;> omega)
  omega

theorem ellE_Ai_le (g : G) {E E' : Int → Prop} (hE : ∃ N, SuppP E N)
    (hA : ∀ j, j ≠ g.k - 1 → (E' j ↔ E j)) : ellE (actAi g) E' ≤ ellE g E + 1 := by
  have h := stepAiE g hE hA
  have hs := eTE_step (g := g) (h := actAi g) (E := E) (E' := E') (j := g.k - 1) (by
    rw [xf_actAi, if_pos rfl]; rcases sg_cases g.s with e | e <;> rw [e] <;> omega)
  omega

theorem ellE_Nu_le (g : G) (E : Int → Prop) : ellE (actNu g) E ≤ ellE g E + 1 := by
  have h := stepNuE g E
  have hs := vT_nu_le g
  omega

/-- with no marks, `ellE one = 0` -/
theorem ellE_one {E : Int → Prop} (hE : ∀ j, ¬ E j) : ellE one E = 0 := by
  have hEd : ∀ j, eTE one E j = 0 := by
    intro j
    have hH : ¬ InHullE one E j := by
      rintro ⟨⟨u, hu, hmu⟩, ⟨v, hv, hmv⟩⟩
      have hu0 : u = 0 := by
        rcases hmu with h | h | h
        · exact Mk_one h
        · exact absurd h (hE _)
        · exact absurd h (hE _)
      have hv0 : v = 0 := by
        rcases hmv with h | h | h
        · exact Mk_one h
        · exact absurd h (hE _)
        · exact absurd h (hE _)
      omega
    exact eTE_out (xf_one j) hH
  have h0 := ell_one
  unfold ell at h0
  unfold ellE
  rw [fsum_zero hEd]
  omega

end HTGM4

#print axioms HTGM4.stepAE
#print axioms HTGM4.stepAiE
#print axioms HTGM4.stepNuE
#print axioms HTGM4.ellE_A_le
