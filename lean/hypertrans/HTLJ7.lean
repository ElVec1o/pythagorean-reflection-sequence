import HTLJ5
import HTLJ6
import HTPlaces

/-!
# HTLJ7: the Witt-vector instance of the local data
-/

namespace HT.LJ

open Polynomial HT

noncomputable section

section Witt

variable (p : ℕ) [hp : Fact p.Prime] (k : Type*) [Field k] [CharP k p] [IsAlgClosed k]

/-- `Pl` for `W(k)` with uniformiser `p`. -/
def plWitt : Pl (WittVector p k) where
  π := (p : WittVector p k)
  hπ0 := (WittVector.irreducible p (k := k)).ne_zero
  hsep := dvr_sep (WittVector.irreducible p (k := k))
  hred := fun y hy => by
    have hirr : Irreducible (p : WittVector p k) := WittVector.irreducible p
    rcases eq_or_ne y 0 with rfl | hy0
    · exact absurd (dvd_zero _) hy
    · obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hy0 hirr
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · exact absurd (Dvd.dvd.mul_left (dvd_pow_self _ hn.ne') _) hy
  hnu := (WittVector.irreducible p (k := k)).not_isUnit

lemma plWitt_pi : (plWitt p k).π = (p : WittVector p k) := rfl

theorem witt_roots (N : ℕ) (hN : ¬ p ∣ N) (hN1 : 1 ≤ N) :
    ∃ Z : Finset (WittVector p k), Z.card = Nat.totient N ∧
      (∀ z ∈ Z, z ^ N = 1 ∧ ∀ m, ¬ N ∣ m → IsUnit (1 - z ^ m)) ∧
      ∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → IsUnit (a - b) := by
  classical
  have : NeZero ((N : ℕ) : k) := ⟨by rw [Ne, CharP.cast_eq_zero_iff k p]; exact hN⟩
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k N
  have hinj : Function.Injective (WittVector.teichmuller p : k → WittVector p k) := fun a b h => by
    have := congrArg WittVector.constantCoeff h
    simpa [WittVector.teichmuller_coeff_zero] using this
  refine ⟨(primitiveRoots N k).image (WittVector.teichmuller p), ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, hξ.card_primitiveRoots]
  · intro z hz
    obtain ⟨ξ', hξ', rfl⟩ := Finset.mem_image.1 hz
    have hξ'' := (mem_primitiveRoots (by omega)).1 hξ'
    refine ⟨?_, fun m hm => ?_⟩
    · rw [← map_pow, hξ''.pow_eq_one, map_one]
    · apply WittVector.isUnit_of_coeff_zero_ne_zero
      change WittVector.constantCoeff (1 - WittVector.teichmuller p ξ' ^ m) ≠ 0
      rw [map_sub, map_one, ← map_pow]
      have : WittVector.constantCoeff (WittVector.teichmuller p (ξ' ^ m)) = ξ' ^ m :=
        WittVector.teichmuller_coeff_zero p _
      rw [this, sub_ne_zero]
      exact fun h => hm (hξ''.dvd_of_pow_eq_one m h.symm)
  · intro a ha b hb hab
    obtain ⟨ξ1, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨ξ2, -, rfl⟩ := Finset.mem_image.1 hb
    apply WittVector.isUnit_of_coeff_zero_ne_zero
    change WittVector.constantCoeff (WittVector.teichmuller p ξ1 - WittVector.teichmuller p ξ2) ≠ 0
    have e1 : ∀ ξ : k, WittVector.constantCoeff (WittVector.teichmuller p ξ) = ξ :=
      fun ξ => WittVector.teichmuller_coeff_zero p ξ
    rw [map_sub, e1, e1, sub_ne_zero]
    exact fun h => hab (h ▸ rfl)

end Witt

end

end HT.LJ
