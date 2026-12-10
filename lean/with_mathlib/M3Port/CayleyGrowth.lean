/-
M3Port/CayleyGrowth.lean
========================
`Phi` induces a bijection from `SameElt`-classes of `Elt` onto `W_gen`, and the Cayley
growth series of `W_gen` w.r.t. `{x, y, h}` equals `uSeries`, hence `diagSubst m3Series`.

No sorry, no native_decide, no axioms.
-/
import M3Port.CayleyLength
import M3Port.PowerSeriesU

namespace M3Port.Cayley

open EltBridge EltBridge.Elt RJPhi

theorem Phi_mem (g : Elt) : (Phi g).act ∈ Wgen := Phi_mem_of_reachable (allReach g)

/-- `SameElt` on all of `Elt`. -/
def eltSetoid : Setoid Elt where
  r := SameElt
  iseqv := ⟨SameElt.refl, SameElt.symm, SameElt.trans⟩

/-- `Phi` on group elements. -/
noncomputable def phiCls : Quotient eltSetoid → Wgen :=
  Quotient.lift (fun g => (⟨(Phi g).act, Phi_mem g⟩ : Wgen))
    (fun _ _ h => Subtype.ext (by simp only [Phi_congr h]))

/-- **`Phi` is a bijection from `SameElt`-classes onto `W_gen`.** -/
theorem phiCls_bijective : Function.Bijective phiCls := by
  constructor
  · intro p q
    induction p using Quotient.inductionOn
    induction q using Quotient.inductionOn
    intro hpq
    exact Quotient.sound (injective _ _ (congrArg Subtype.val hpq))
  · rintro ⟨f, hf⟩
    obtain ⟨g, _, hg⟩ := Wgen_eq_Phi hf
    exact ⟨Quotient.mk _ g, Subtype.ext hg⟩

/-- Elements of `W_gen` of Cayley length `N`. -/
def sphere (N : ℕ) : Type := {f : L → L // f ∈ Wgen ∧ cayleyLength f = N}

/-- The sphere is finite: a minimal word is an injective code into words of length `N`. -/
instance sphere_finite (N : ℕ) : Finite (sphere N) := by
  have hc : ∀ f : sphere N, ∃ w : List G3, w.length = N ∧ evalW w = f.1 := fun f => by
    obtain ⟨w, hl, hw⟩ := exists_word_cayleyLength f.2.1
    exact ⟨w, hl.trans f.2.2, hw⟩
  choose c hcl hce using hc
  let code : sphere N → List.Vector G3 N := fun f => ⟨c f, hcl f⟩
  refine Finite.of_injective code ?_
  intro f f' h
  apply Subtype.ext
  rw [← hce f, ← hce f']
  exact congrArg (fun v : List.Vector G3 N => evalW v.1) h

/-- The number of elements of `W_gen` of Cayley length `N`. -/
noncomputable def cayleyCount (N : ℕ) : ℕ := Nat.card (sphere N)

theorem cayleyCount_eq_countU (N : ℕ) : cayleyCount N = countU N := by
  let F : Cls (fun g => Elt.wordLength g = N) → sphere N :=
    Quotient.lift (fun a => (⟨(Phi a.1).act, Phi_mem a.1, by rw [cayleyLength_Phi, a.2]⟩ :
      sphere N))
      (fun _ _ h => Subtype.ext (by simp only [Phi_congr h]))
  have hF : Function.Bijective F := by
    constructor
    · intro p q
      induction p using Quotient.inductionOn
      induction q using Quotient.inductionOn
      intro hpq
      exact Quotient.sound (injective _ _ (congrArg Subtype.val hpq))
    · rintro ⟨f, hf, hN⟩
      obtain ⟨g, _, hg⟩ := Wgen_eq_Phi hf
      have hgN : Elt.wordLength g = N := by rw [← cayleyLength_Phi, hg, hN]
      exact ⟨Quotient.mk _ ⟨g, hgN⟩, Subtype.ext hg⟩
  exact (Nat.card_eq_of_bijective F hF).symm

/-- **The Cayley growth series of `W_gen`** w.r.t. `{x, y, h}`. -/
noncomputable def growthSeries : PowerSeries ℤ :=
  PowerSeries.mk fun N => (cayleyCount N : ℤ)

theorem growthSeries_eq_uSeries : growthSeries = uSeries := by
  ext N
  simp only [growthSeries, uSeries, PowerSeries.coeff_mk, cayleyCount_eq_countU]

/-- **The growth series of `W_gen` is `W(x, x²)`.** -/
theorem growthSeries_eq : growthSeries = diagSubst m3Series := by
  rw [growthSeries_eq_uSeries, uSeries_eq]

end M3Port.Cayley

#print axioms M3Port.Cayley.phiCls_bijective
#print axioms M3Port.Cayley.sphere_finite
#print axioms M3Port.Cayley.cayleyCount_eq_countU
#print axioms M3Port.Cayley.growthSeries_eq
