import HTWM3f
import M3Port.EvalZetaGrowth

/-!
# HTWM3g: Proposition 2.1 and the length of a state (L14 ofElt, L15, L16)
-/
namespace HTWM

open M3Port M3Port.EvalZeta M3Port.Cayley ComplexConjugate EltBridge RJPhi

theorem affC_word {ζ : ℂ} (hn : ‖ζ‖ = 1) (h : EltBridge.Elt) :
    ∃ w : List G3, evalW w = (RJPhi.Phi h).act ∧ evalC ζ w = affC ζ h := by
  obtain ⟨w, hw⟩ := Phi_mem h
  refine ⟨w, hw, ?_⟩
  rw [evalC_runW hn]
  have h1 := RJPhi.injective (runW w) h (by rw [(runW_spec w).2]; exact hw)
  exact affC_congr (ne_zero_of_norm hn) h1

theorem length_affC {ζ : ℂ} (hn : ‖ζ‖ = 1) (ht : Transcendental ℤ ζ) (h : EltBridge.Elt) :
    cayleyLengthC ζ (affC ζ h) = h.wordLength := by
  obtain ⟨w, hw, hc⟩ := affC_word hn h
  have e : evalZ ζ ⟨(RJPhi.Phi h).act, Phi_mem h⟩ = affC ζ h := by
    rw [evalZ_word hn ht hw, hc]
  rw [← e, cayleyLengthC_evalZ hn ht]
  exact cayleyLength_Phi h

theorem ofElt (h : EltBridge.Elt) : ∃ X : St, EltBridge.Elt.SameElt X.toElt h := by
  have hd : (if h.delta then (-1 : ℤ) else 1) = 1 ∨ (if h.delta then (-1 : ℤ) else 1) = -1 := by
    split <;> simp
  refine ⟨⟨-h.kstar, fun j => h.d (-j - 1), if h.delta then -1 else 1,
    h.eps * (if h.delta then -1 else 1), hd, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · have := h.heps
    rcases hd with h1 | h1 <;> rcases this with h2 | h2 <;> simp [h1, h2]
  · intro j
    show h.d (-j - 1) % 2 = 1 ↔ _
    have hp := h.hpar (-j - 1)
    rw [← trav_eq] at hp
    unfold M3.trav at hp
    split at hp <;> (try split at hp) <;> omega
  · refine Set.Finite.subset ((h.supp.finite_toSet).image (fun i : ℤ => -i - 1)) ?_
    intro j hj
    refine ⟨-j - 1, ?_, by simp only; omega⟩
    by_contra hn
    exact hj (by simpa using (h.hsupp (-j - 1) hn).1)
  · show -(-h.kstar) = h.kstar
    omega
  · show (h.eps * (if h.delta then -1 else 1)) * (if h.delta then -1 else 1) = h.eps
    have := h.heps
    split <;> simp
  · show decide ((if h.delta then (-1 : ℤ) else 1) = -1) = h.delta
    cases h.delta <;> simp
  · funext i
    show h.d (-(-i - 1) - 1) = h.d i
    congr 1; omega


theorem Wuniv_eq_states {ζ : ℂ} (hn : ‖ζ‖ = 1) (ht : Transcendental ℤ ζ) :
    Wuniv ζ = {F | ∃ X : St, X.map ζ⁻¹ = F} := by
  have hz := ne_zero_of_norm hn
  ext F
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨X, hX⟩ := ofElt (runW w)
    refine ⟨X, ?_⟩
    rw [X.map_eq hz, evalC_runW hn]
    exact affC_congr hz hX
  · rintro ⟨X, rfl⟩
    obtain ⟨w, _, hw⟩ := affC_word hn X.toElt
    exact ⟨w, by rw [hw, X.map_eq hz]⟩

theorem state_unique {ζ : ℂ} (hn : ‖ζ‖ = 1) (ht : Transcendental ℤ ζ) {X Y : St}
    (h : X.map ζ⁻¹ = Y.map ζ⁻¹) : X.k = Y.k ∧ X.y = Y.y ∧ X.d = Y.d ∧ X.e = Y.e := by
  have hz := ne_zero_of_norm hn
  rw [X.map_eq hz, Y.map_eq hz] at h
  obtain ⟨h1, h2, h3, h4⟩ := affC_inj hn ht h
  have hk : X.k = Y.k := by
    have : -X.k = -Y.k := h1
    omega
  have hdd : X.d = Y.d := by
    have h3' : decide (X.d = -1) = decide (Y.d = -1) := h3
    have := X.hd; have := Y.hd
    rcases X.hd with a | a <;> rcases Y.hd with b | b <;> simp [a, b] at h3' ⊢
  have he : X.e = Y.e := by
    have h2' : X.e * X.d = Y.e * Y.d := h2
    rw [hdd] at h2'
    rcases Y.hd with b | b <;> rw [b] at h2' <;> omega
  refine ⟨hk, ?_, hdd, he⟩
  funext j
  have := congrFun h4 (-j - 1)
  have e : -(-j - 1) - 1 = j := by omega
  simpa [St.toElt_d, e] using this

end HTWM
