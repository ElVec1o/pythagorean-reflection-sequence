import HTWM3a
import M3Port.Values
import M3Port.EvalZeta

/-!
# HTWM3f: states as affine maps of `ℂ` (L14 ofElt, L15 map_eq)
-/
namespace HTWM

open M3Port M3Port.EvalZeta M3Port.Cayley ComplexConjugate

namespace St
variable (X : St)

/-- the affine map of the state, at `t` -/
noncomputable def map (t : ℂ) (z : ℂ) : ℂ :=
  ((X.e * X.d : ℤ) : ℂ) * t ^ X.k * (if X.d = 1 then z else starRingEnd ℂ z) +
    (1 - t) * ∑ j ∈ X.hfin.toFinset, (X.y j : ℂ) * t ^ j

/-- the element of `EltBridge.Elt` -/
noncomputable def toElt : EltBridge.Elt := M3Port.toE X.gM

theorem toElt_kstar : X.toElt.kstar = -X.k := rfl
theorem toElt_eps : X.toElt.eps = X.e * X.d := rfl
theorem toElt_delta : X.toElt.delta = decide (X.d = -1) := rfl
theorem toElt_d (i : ℤ) : X.toElt.d i = X.y (-i - 1) := rfl

theorem map_eq {ζ : ℂ} (hz : ζ ≠ 0) : X.map ζ⁻¹ = affC ζ X.toElt := by
  funext z
  unfold map affC
  have hd := X.hd
  have h1 : ((X.e * X.d : ℤ) : ℂ) * (ζ⁻¹) ^ X.k * (if X.d = 1 then z else starRingEnd ℂ z) =
      (X.toElt.eps : ℂ) * ζ ^ X.toElt.kstar * cj X.toElt.delta z := by
    rw [toElt_eps, toElt_kstar, toElt_delta, inv_zpow']
    rcases hd with h | h <;> simp [h, cj]
  have h2 : (1 - ζ⁻¹) * ∑ j ∈ X.hfin.toFinset, (X.y j : ℂ) * (ζ⁻¹) ^ j = (ζ - 1) * Dz ζ X.toElt := by
    unfold Dz
    rw [Finset.mul_sum, Finset.mul_sum]
    symm
    refine Finset.sum_bij_ne_zero (fun i _ _ => -i - 1) ?_ ?_ ?_ ?_
    · intro i hi hne
      have : X.y (-i - 1) ≠ 0 := by
        intro h0
        apply hne
        simp [toElt_d, h0]
      simpa using this
    · intro a _ _ b _ _ h; simp only at h; omega
    · intro j hj hne
      refine ⟨-j - 1, ?_, ?_, by simp only; omega⟩
      · by_contra hn
        have := (X.toElt.hsupp (-j - 1) hn).1
        rw [toElt_d] at this
        have e : -(-j - 1) - 1 = j := by omega
        rw [e] at this
        apply hne
        simp [this]
      · intro h0
        rw [toElt_d] at h0
        have e : -(-j - 1) - 1 = j := by omega
        rw [e] at h0
        have hy : X.y j ≠ 0 := fun h => hne (by simp [h])
        have h1' : 1 - ζ⁻¹ ≠ 0 := fun h => hne (by simp [h])
        have hz1 : ζ - 1 ≠ 0 := by
          intro h
          have : ζ = 1 := by linear_combination h
          apply h1'; rw [this]; simp
        exact mul_ne_zero hz1 (mul_ne_zero (by exact_mod_cast hy) (zpow_ne_zero _ hz)) h0
    · intro i _ _
      rw [toElt_d, inv_zpow']
      have e : -(-i - 1) = i + 1 := by omega
      rw [e, zpow_add_one₀ hz]
      field_simp
  rw [h1, h2]

end St
end HTWM
