import HTWM3h

/-!
# HTWM3j: the trivial states `k = 0`, `y = 0` (L20)
-/
namespace HTWM

open M3Port M3Port.EvalZeta M3Port.Cayley ComplexConjugate EltBridge RJPhi

namespace St
variable (X : St)

theorem trivial_AB (hk : X.k = 0) (hy : ∀ j, X.y j = 0) : X.gM.A = 0 ∧ X.gM.B = -1 := by
  have hno : ∀ j, ¬ X.gM.occ j := by
    intro j hj
    rcases hj with h | h
    · exact h (by rw [gM_d]; exact hy _)
    · apply h
      show M3.trav X.gM.k j = 0
      rw [gM_k, hk]; unfold M3.trav; split <;> omega
  constructor
  · exact (X.gM.A_unique 0 le_rfl (fun j hj => absurd hj (hno j)) (fun h => absurd h (by omega))).symm
  · exact (X.gM.B_unique (-1) le_rfl (fun j hj => absurd hj (hno j)) (fun h => absurd h (by omega))).symm

theorem trivial_value (hk : X.k = 0) (hy : ∀ j, X.y j = 0) :
    X.gM.lRTrue + 2 * X.gM.cTrue = if X.d = -1 then 1 else if X.e = 1 then 0 else 2 := by
  obtain ⟨hA, hB⟩ := X.trivial_AB hk hy
  have hSF : ¬ X.gM.SFb := by
    rw [M3.Elt.SFb_iff]
    rintro ⟨_, _, _, j, _, hj⟩
    exact hj (by rw [gM_d]; exact hy _)
  have hc : X.gM.cTrue = 0 := by
    unfold M3.Elt.cTrue
    rw [hA, hB]
    simp [M3.nsum, hSF]
  have hl : X.gM.lRTrue = X.gM.site 0 := by
    unfold M3.Elt.lRTrue
    rw [hA, hB]
    simp [M3.nsum]
  rw [hc, hl]
  have hd := X.hd; have he := X.he
  unfold M3.Elt.site M3.Elt.alpha M3.Elt.beta M3.Elt.vArr M3.Elt.vL M3.Elt.vR M3.Elt.vD
  have hk' : X.gM.k = 0 := by rw [gM_k, hk]; rfl
  have hdel : X.gM.delta = decide (X.d = -1) := rfl
  have heps : X.gM.eps = X.e * X.d := rfl
  rw [hdel, heps, hk']
  simp only [gM_d, hy]
  rcases hd with h | h <;> rcases he with h' | h' <;> simp [h, h']

end St
end HTWM
