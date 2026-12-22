import HTGeoMain
import M3Port.EvalZetaGrowth

/-!
# HTGeoLink: `Geo` in terms of the Cayley length `cayleyLengthC` that defines the growth series `growthSeriesC`
-/

namespace HTGeo

open M3Port.Cayley M3Port.EvalZeta

theorem evalG_genC (ζ : ℂ) (w : List G3) : evalG (genC ζ) w = evalC ζ w := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [evalG, evalC, ih]

/-- Geodesic means: the length of the word is the Cayley length. -/
theorem isGeod_iff (ζ : ℂ) (w : List G3) :
    IsGeod (genC ζ) w ↔ w.length = cayleyLengthC ζ (evalC ζ w) := by
  have hmem : w.length ∈ {n | ∃ v : List G3, v.length = n ∧ evalC ζ v = evalC ζ w} := ⟨w, rfl, rfl⟩
  constructor
  · intro h
    refine le_antisymm ?_ (Nat.sInf_le hmem)
    obtain ⟨v, hv, he⟩ := Nat.sInf_mem ⟨_, hmem⟩
    have := h v (by rw [evalG_genC, evalG_genC, he])
    unfold cayleyLengthC
    omega
  · intro h v hv
    rw [evalG_genC, evalG_genC] at hv
    rw [h]
    exact Nat.sInf_le ⟨v, rfl, hv⟩

/-- The language of `geo_not_contextFree`, by the Cayley length used for the growth series. -/
theorem Geo_eq (ζ : ℂ) : Geo (genC ζ) = {w | w.length = cayleyLengthC ζ (evalC ζ w)} :=
  Set.ext fun w => isGeod_iff ζ w

/-- **The words whose length is the Cayley length of their map do not form a context-free language.** -/
theorem geo_not_contextFree' {ζ : ℂ} (hn : ‖ζ‖ = 1) (ht : Transcendental ℤ ζ) :
    ¬ Language.IsContextFree ({w | w.length = cayleyLengthC ζ (evalC ζ w)} : Language G3) := by
  rw [← Geo_eq]; exact geo_not_contextFree hn ht

end HTGeo

#print axioms HTGeo.geo_not_contextFree'
