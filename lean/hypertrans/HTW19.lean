import HTTransfer
import Mathlib.Analysis.Complex.Basic

/-!
# HTW19: the Galois twist (Lemmas 8.2, 8.3(a) of the hand write-up)

`of_embedding`: let `S` be a family of power series, one for each parameter in each ring, compatible with ring
homomorphisms.  Let `F ⊂ K` be fields, `x ∈ F`, and `φ : F → L` a ring homomorphism into a third field (in the
application `L = ℂ` and `φ` is a second embedding of the number field `F = ℚ(a)`).  If `S (φ x)` is
hypertranscendental over `L`, then `S x` is hypertranscendental over `K`.

The twist is `Hypertranscendental.of_map` along `φ` (an equation over `F` is transported by `φ`, which is
injective), and the passage from `F` to `K` is `Hypertranscendental.extend` (Lemma 8.2: an equation over `K`
gives one over `F`); both are in `HTTransfer.lean`.  No continuity of `φ` is used.
-/

namespace HT.W

noncomputable section

theorem of_embedding (S : ∀ {R : Type} [CommRing R], R → PowerSeries R)
    (hS : ∀ {R R' : Type} [CommRing R] [CommRing R'] (i : R →+* R') (a : R),
      PowerSeries.map i (S a) = S (i a))
    {F K L : Type} [Field F] [Field K] [Field L] [Algebra F K] (x : F) (φ : F →+* L)
    (H : Hypertranscendental (S (φ x))) : Hypertranscendental (S (algebraMap F K x)) := by
  rw [← hS] at H
  have h2 := (H.of_map φ.injective).extend (L := K)
  rwa [hS] at h2

end

end HT.W

#print axioms HT.W.of_embedding
