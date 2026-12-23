import HTQuasimodQ
import HTLaurentDeriv

/-!
# HTQuasimodD: the field `𝔔` is stable under `d/dx` (Theorem `thm:quasimod`, claim 1)

`ld` is `d/dx` on `K((x))` (HTLaurentDeriv).  `fieldQ_stable`: `z ∈ 𝔔 → dz/dx ∈ 𝔔`.
Proof: on the ring `K[x][E_i(x^m)]` the operator `x d/dx` is `SQ_stable` (Ramanujan's three equations), `x⁻¹ ∈ K(x)`, and
the Leibniz and inverse rules pass to the generated field.
-/

namespace HT.UN

open PowerSeries
open scoped RatFunc

noncomputable section

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [CharZero K]

local notation "𝔸" => PowerSeries K
local notation "𝕃" => LaurentSeries K

/-- for `y` in the ring `K[x][E_i(x^m)]`, the derivative of `y` lies in `𝔔` -/
theorem ld_coe_mem_fieldQ {y : 𝔸} (hy : y ∈ Algebra.adjoin (Polynomial K) (SQ K)) :
    ld (y : 𝕃) ∈ fieldQ K := by
  have h1 : ((Dq y : 𝔸) : 𝕃) ∈ fieldQ K := coe_mem_genField (SQ K) (SQ_stable hy)
  have hX : ((X : 𝔸) : 𝕃) ∈ fieldQ K := coe_mem_genField (SQ K) (by
    have := Subalgebra.algebraMap_mem (Algebra.adjoin (Polynomial K) (SQ K)) Polynomial.X
    rwa [algMap_poly, Polynomial.coe_X] at this)
  have h2 : ((Dq y : 𝔸) : 𝕃) = ((X : 𝔸) : 𝕃) * ld (y : 𝕃) := by
    rw [ld_coe]
    exact map_mul (HahnSeries.ofPowerSeries ℤ K) _ _
  have hX0 : ((X : 𝔸) : 𝕃) ≠ 0 := by
    intro h
    exact PowerSeries.X_ne_zero (HahnSeries.ofPowerSeries_injective (h.trans (map_zero _).symm))
  have h3 : ld (y : 𝕃) = ((X : 𝔸) : 𝕃)⁻¹ * ((Dq y : 𝔸) : 𝕃) := by
    rw [h2, ← mul_assoc, inv_mul_cancel₀ hX0, one_mul]
  rw [h3]
  exact mul_mem (inv_mem hX) h1

theorem poly_mem_fieldQ (p : Polynomial K) :
    ((p : 𝔸) : 𝕃) ∈ fieldQ K ∧ ld ((p : 𝔸) : 𝕃) ∈ fieldQ K := by
  have hp : (p : 𝔸) ∈ Algebra.adjoin (Polynomial K) (SQ K) := by
    have := Subalgebra.algebraMap_mem (Algebra.adjoin (Polynomial K) (SQ K)) p
    rwa [algMap_poly] at this
  exact ⟨coe_mem_genField (SQ K) hp, ld_coe_mem_fieldQ hp⟩

/-- **Claim 1 of `thm:quasimod`.**  The field `𝔔` is stable under `d/dx`. -/
theorem fieldQ_stable {z : LaurentSeries K} (hz : z ∈ fieldQ K) : ld z ∈ fieldQ K := by
  have key : ∀ z : 𝕃, z ∈ IntermediateField.adjoin (RatFunc K)
      ((fun f : 𝔸 => (f : 𝕃)) '' SQ K) → ld z ∈ fieldQ K := by
    intro z hz
    induction hz using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨f, hf, rfl⟩ := hx
      exact ld_coe_mem_fieldQ (Algebra.subset_adjoin hf)
    | algebraMap r =>
      induction r using RatFunc.induction_on with
      | f p q hq =>
        rw [map_div₀, ← coe_poly_eq, ← coe_poly_eq, div_eq_mul_inv, ld_mul, ld_inv]
        obtain ⟨p1, p2⟩ := poly_mem_fieldQ p
        obtain ⟨q1, q2⟩ := poly_mem_fieldQ q
        exact add_mem (mul_mem p2 (inv_mem q1))
          (mul_mem p1 (neg_mem (mul_mem (mul_mem q2 (inv_mem q1)) (inv_mem q1))))
    | add x y _ _ hx hy => rw [ld_add]; exact add_mem hx hy
    | inv x hx' hx =>
      have hx'' : x ∈ fieldQ K := hx'
      rw [ld_inv]
      exact neg_mem (mul_mem (mul_mem hx (inv_mem hx'')) (inv_mem hx''))
    | mul x y hx' hy' hx hy =>
      have hx'' : x ∈ fieldQ K := hx'
      have hy'' : y ∈ fieldQ K := hy'
      rw [ld_mul]
      exact add_mem (mul_mem hx hy'') (mul_mem hx'' hy)
  exact key z hz

end

end HT.UN
#print axioms HT.UN.fieldQ_stable
