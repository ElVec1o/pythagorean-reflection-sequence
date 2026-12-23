import HTLL12
import HTUN10
import HTAL1

/-!
# HTLL13: the cogrowth series of `F ≀ ℤ` is hypertranscendental
-/

namespace LL

open PowerSeries

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

local notation "𝔸" => PowerSeries ℚ

lemma DA_poly (p : Polynomial ℚ) : HT.UN.DA (p : 𝔸) :=
  HT.UN.DA.of_closed (s := ∅) Set.finite_empty (by simp) (HT.Cl.poly _ p)

lemma DA_C (c : ℚ) : HT.UN.DA (C c : 𝔸) := by
  have := DA_poly (Polynomial.C c)
  rwa [Polynomial.coe_C] at this

lemma DA_Q_ne : HT.UN.DA ((1 - (X : 𝔸) ^ 2)⁻¹) := by
  refine HT.UN.DA.inv ?_ (by simp)
  have := DA_poly (1 - Polynomial.X ^ 2)
  simpa using this

lemma DA_kap : HT.UN.DA kap := by
  have h1 : HT.UN.DA (1 + (X : 𝔸) ^ 2) := by
    have := DA_poly (1 + Polynomial.X ^ 2); simpa using this
  exact HT.UN.DA.mul h1 DA_Q_ne

lemma DA_psi : HT.UN.DA psi := by
  have h1 : HT.UN.DA ((X : 𝔸) ^ 2) := by
    have := DA_poly (Polynomial.X ^ 2); simpa using this
  exact HT.UN.DA.mul h1 DA_Q_ne

lemma kap_ne : kap ≠ 0 := by
  intro h
  have := congrArg constantCoeff h
  simp [kap] at this

lemma Ys_alg : HT.Cl (∅ : Set 𝔸) Ys := by
  have h1 : HT.Cl (∅ : Set 𝔸) ((1 + (X : 𝔸) ^ 2)) := by
    have := HT.Cl.poly (∅ : Set 𝔸) (1 + Polynomial.X ^ 2); simpa using this
  have h2 : HT.Cl (∅ : Set 𝔸) (X : 𝔸) := by
    have := HT.Cl.poly (∅ : Set 𝔸) Polynomial.X; simpa using this
  refine IsAlgebraic.of_mul (y := (1 + (X : 𝔸) ^ 2)) (mem_nonZeroDivisors_of_ne_zero ?_) h1 ?_
  · intro h; have := congrArg constantCoeff h; simp at this
  · rw [mul_comm, Ys_mul]; exact h2

lemma dqYs_eq : (1 + (X : 𝔸) ^ 2) ^ 2 * HT.dq Ys = 1 - X ^ 2 := by
  have e := congrArg HT.dq (Ys_mul : Ys * (1 + (X : 𝔸) ^ 2) = X)
  simp only [HT.dq, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, map_add, map_one,
    PowerSeries.derivative_X, Derivation.map_one_eq_zero] at e
  have h := Ys_mul
  simp at e
  linear_combination ((1 + (X : 𝔸) ^ 2)) * e - 2 * X * h

lemma dqYs_alg : HT.Cl (∅ : Set 𝔸) (HT.dq Ys) := by
  have h1 : HT.Cl (∅ : Set 𝔸) ((1 + (X : 𝔸) ^ 2) ^ 2) := by
    have := HT.Cl.poly (∅ : Set 𝔸) ((1 + Polynomial.X ^ 2) ^ 2); simpa using this
  have h2 : HT.Cl (∅ : Set 𝔸) (1 - (X : 𝔸) ^ 2) := by
    have := HT.Cl.poly (∅ : Set 𝔸) (1 - Polynomial.X ^ 2); simpa using this
  refine IsAlgebraic.of_mul (y := (1 + (X : 𝔸) ^ 2) ^ 2) (mem_nonZeroDivisors_of_ne_zero ?_) h1 ?_
  · intro h; have := congrArg constantCoeff h; simp at this
  · rw [dqYs_eq]; exact h2

end

end LL
