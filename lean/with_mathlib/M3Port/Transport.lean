/-
M3Port/Transport.lean
=====================
`M3.M3prime_exists` (thm:M3prime, paper2b app:M3prime) restated in the Mathlib world: about
`EltBridge.Elt`, `CorrectedSpan.lRTrue`, `CorrectedSpan.cTrue` and `EltBridge.Elt.SameElt`.

`M3.M3prime_exists` is taken from `M3Port.Prime`, the v4.30.0 port of `../M3Prime.lean`
(see the `M3PortChain` lib in lakefile.toml): its statement is about `M3.Elt`, `M3.Elt.lRTrue`,
`M3.Elt.cTrue` of the UNCOPIED `../M3Defs.lean`.  The coefficient on the right is the same
`M3.add (M3.add (M3.Wp M3.Pc) (M3.Wm M3.Pc)) (M3.W0 M3.Pc)` as there.

No sorry, no native_decide, no axioms.
-/
import M3Port.Values
import M3Port.Prime

namespace M3Port

variable {g1 g2 : M3.Elt} {h1 h2 : EltBridge.Elt}

/-- `M3.Elt.Same` is `EltBridge.Elt.SameElt` across `Agree` -/
theorem same_iff (H1 : Agree g1 h1) (H2 : Agree g2 h2) :
    M3.Elt.Same g1 g2 ↔ EltBridge.Elt.SameElt h1 h2 := by
  unfold M3.Elt.Same EltBridge.Elt.SameElt
  rw [H1.k, H2.k, H1.eps, H2.eps, H1.delta, H2.delta]
  constructor
  · rintro ⟨a, b, c, hd⟩
    exact ⟨a, b, c, funext fun j => by rw [← H1.d, ← H2.d]; exact hd j⟩
  · rintro ⟨a, b, c, hd⟩
    exact ⟨a, b, c, fun j => by rw [H1.d, H2.d, hd]⟩

/-- **thm:M3prime for `CorrectedSpan`.**  For every weight `(n, m)` there is a list of
pairwise distinct (`¬ SameElt`) group elements, each of corrected length `n` and corrected
defect `m`, containing a representative of every element of that weight, whose length is the
coefficient `[x^n y^m](W_+ + W_- + W_0)`. -/
theorem M3prime_exists_correctedSpan (n m : ℕ) :
    ∃ gs : List EltBridge.Elt,
      ((gs.length : ℕ) : ℤ) = (M3.add (M3.add (M3.Wp M3.Pc) (M3.Wm M3.Pc)) (M3.W0 M3.Pc)) n m ∧
      (∀ g, g ∈ gs → CorrectedSpan.lRTrue g = n ∧ CorrectedSpan.cTrue g = m) ∧
      (∀ g : EltBridge.Elt, CorrectedSpan.lRTrue g = n → CorrectedSpan.cTrue g = m →
        ∃ g', g' ∈ gs ∧ EltBridge.Elt.SameElt g' g) ∧
      gs.Pairwise (fun a b => ¬ EltBridge.Elt.SameElt a b) := by
  obtain ⟨gs, hlen, hval, hcov, hpw⟩ := M3.M3prime_exists n m
  refine ⟨gs.map toE, by rw [List.length_map]; exact hlen, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hg
    rw [lRTrue_toE, cTrue_toE]
    exact hval x hx
  · intro g hn hm
    obtain ⟨g', hg', hs⟩ :=
      hcov (ofE g) (by rw [lRTrue_ofE]; exact hn) (by rw [cTrue_ofE]; exact hm)
    exact ⟨toE g', List.mem_map_of_mem hg', (same_iff (agree_toE g') (agree_ofE g)).1 hs⟩
  · rw [List.pairwise_map]
    exact hpw.imp (fun hab hs => hab ((same_iff (agree_toE _) (agree_toE _)).2 hs))

end M3Port

#print axioms M3Port.same_iff
#print axioms M3Port.M3prime_exists_correctedSpan
#print axioms M3.M3prime_exists
