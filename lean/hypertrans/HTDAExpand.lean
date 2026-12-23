import HTDAClosure
import Mathlib.RingTheory.PowerSeries.Expand

/-!
# HTDAExpand: differentially algebraic series are stable under `x ↦ x^m`

`PowerSeries.expand m hm f` is `f(x^m)`.  `DA.expand`: if `f` is differentially algebraic, so is `f(x^m)`.
Together with HTDAClosure: the algebra `DAalg K` is stable under `d/dx`, under `x ↦ x^m`, and algebraically closed
in `K⟦x⟧`.
-/

namespace HT.UN

open PowerSeries

noncomputable section

set_option linter.unusedSectionVars false

/-- `x d/dx (f(x^m)) = m (x d/dx f)(x^m)` -/
theorem Dq_expand {R : Type*} [CommRing R] (m : ℕ) (hm : m ≠ 0) (f : R⟦X⟧) :
    Dq (PowerSeries.expand m hm f) = (m : R⟦X⟧) * PowerSeries.expand m hm (Dq f) := by
  ext N
  have hc : ((m : R⟦X⟧) * PowerSeries.expand m hm (Dq f)) = C (m : R) * PowerSeries.expand m hm (Dq f) := by
    simp
  rw [hc, coeff_Dq, coeff_C_mul, coeff_expand, coeff_expand]
  split_ifs with h
  · obtain ⟨c, rfl⟩ := h
    rw [Nat.mul_div_cancel_left c (Nat.pos_of_ne_zero hm), coeff_Dq]
    push_cast; ring
  · simp

theorem expand_injective {R : Type*} [CommRing R] (m : ℕ) (hm : m ≠ 0) :
    Function.Injective (PowerSeries.expand m hm : R⟦X⟧ → R⟦X⟧) := by
  intro f g h
  ext n
  have := congrArg (coeff (m * n)) h
  rwa [coeff_expand_mul, coeff_expand_mul] at this

variable {K : Type} [Field K] [CharZero K]

local notation "𝔸" => PowerSeries K

theorem dq_expand (m : ℕ) (hm : m ≠ 0) (f : 𝔸) :
    HT.dq (PowerSeries.expand m hm f) = (m : 𝔸) * X ^ (m - 1) * PowerSeries.expand m hm (HT.dq f) := by
  have h := Dq_expand m hm f
  unfold Dq at h
  rw [map_mul, expand_X] at h
  refine mul_left_cancel₀ (PowerSeries.X_ne_zero (R := K)) ?_
  have hX : (X : 𝔸) ^ m = X * X ^ (m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hm)]
  rw [hX] at h
  linear_combination h

theorem expand_coe_poly (m : ℕ) (hm : m ≠ 0) (p : Polynomial K) :
    PowerSeries.expand m hm (p : 𝔸) = ((Polynomial.expand K m p : Polynomial K) : 𝔸) := by
  ext n
  rw [coeff_expand, Polynomial.coeff_coe, Polynomial.coeff_coe,
    Polynomial.coeff_expand (Nat.pos_of_ne_zero hm)]

theorem expand_adjoin (m : ℕ) (hm : m ≠ 0) {s : Set 𝔸} {y : 𝔸}
    (hy : y ∈ Algebra.adjoin (Polynomial K) s) :
    PowerSeries.expand m hm y ∈ Algebra.adjoin (Polynomial K) (PowerSeries.expand m hm '' s) := by
  induction hy using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
  | algebraMap p =>
    have : PowerSeries.expand m hm (algebraMap (Polynomial K) 𝔸 p)
        = algebraMap (Polynomial K) 𝔸 (Polynomial.expand K m p) := by
      rw [PowerSeries.algebraMap_apply', PowerSeries.algebraMap_apply', Algebra.algebraMap_self,
        PowerSeries.map_id]
      exact expand_coe_poly m hm p
    rw [this]; exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ h h' => rw [map_add]; exact add_mem h h'
  | mul x y _ _ h h' => rw [map_mul]; exact mul_mem h h'

theorem Cl.expand {s : Set 𝔸} {y : 𝔸} (m : ℕ) (hm : m ≠ 0) (h : HT.Cl s y) :
    HT.Cl (PowerSeries.expand m hm '' s) (PowerSeries.expand m hm y) := by
  let g : 𝔸 →+* 𝔸 := (PowerSeries.expand m hm : 𝔸 →ₐ[K] 𝔸)
  let φ : Algebra.adjoin (Polynomial K) s →+* Algebra.adjoin (Polynomial K) (PowerSeries.expand m hm '' s) :=
    (g.comp (algebraMap (Algebra.adjoin (Polynomial K) s) 𝔸)).codRestrict
      (Algebra.adjoin (Polynomial K) (PowerSeries.expand m hm '' s)) fun x => expand_adjoin m hm x.2
  refine IsAlgebraic.ringHom_of_comp_eq φ g h ?_ rfl
  intro a b hab
  have h1 : PowerSeries.expand m hm (a : 𝔸) = PowerSeries.expand m hm (b : 𝔸) := congrArg Subtype.val hab
  exact Subtype.ext (expand_injective m hm h1)

theorem Cl.natCast (s : Set 𝔸) (n : ℕ) : HT.Cl s (n : 𝔸) := HT.Cl.of_adjoin (natCast_mem _ _)

theorem Cl.X (s : Set 𝔸) : HT.Cl s (X : 𝔸) := by
  have := HT.Cl.poly s (Polynomial.X : Polynomial K)
  rwa [Polynomial.coe_X] at this

/-- **`DA` is stable under `x ↦ x^m`.** -/
theorem DA.expand {f : 𝔸} (m : ℕ) (hm : m ≠ 0) (hf : DA f) : DA (PowerSeries.expand m hm f) := by
  obtain ⟨s, hs, hd, h⟩ := hf.exists_closed
  refine DA.of_closed (hs.image _) ?_ (Cl.expand m hm h)
  rintro _ ⟨x, hx, rfl⟩
  refine Cl.dq_of_Dq ?_
  rw [Dq_expand]
  have h1 : HT.Cl s (HT.UN.Dq x) := (Cl.X s).mul (hd x hx)
  exact (Cl.natCast _ m).mul (Cl.expand m hm h1)

end

end HT.UN
#print axioms HT.UN.DA.expand
#print axioms HT.UN.dq_expand
