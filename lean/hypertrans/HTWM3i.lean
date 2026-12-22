import HTWM3j
import HTWM3e

/-!
# HTWM3i: Theorem 2.4, Corollary 2.5 and the trivial states (L18, L19, L20), proof terms only
-/
namespace HTWM

open M3Port M3Port.EvalZeta M3Port.Cayley

/-- Corollary 2.5 with the table `κ` (hkappa) -/
theorem length_kappa {ζ : ℂ} (hn : ‖ζ‖ = 1) (ht : Transcendental ℤ ζ) (X : St)
    (hX : ¬ (X.k = 0 ∧ ∀ j, X.y j = 0)) :
    cayleyLengthC ζ (X.map ζ⁻¹) + (if X.d = -1 then 1 else 0) =
      2 * (∑ᶠ j, X.wt j +
        ∑ᶠ v, (if v = 0 ∨ v = X.k then 0 else (X.wt v - X.wt (v - 1)) / 2) + X.kappa) := by
  rw [X.length_eq hn ht]
  exact X.weight_form hX

/-- Theorem 2.4: the printed word metric -/
theorem word_metric {ζ : ℂ} (hn : ‖ζ‖ = 1) (ht : Transcendental ℤ ζ) (X : St)
    (hX : ¬ (X.k = 0 ∧ ∀ j, X.y j = 0)) :
    ∃ n, IsLeast X.costs n ∧
      cayleyLengthC ζ (X.map ζ⁻¹) + (if X.d = -1 then 1 else 0) = 2 * (∑ᶠ j, X.wt j + n) := by
  rw [X.length_eq hn ht]
  exact X.word_metric_formal hX

theorem length_trivial {ζ : ℂ} (hn : ‖ζ‖ = 1) (ht : Transcendental ℤ ζ) (X : St)
    (hk : X.k = 0) (hy : ∀ j, X.y j = 0) :
    cayleyLengthC ζ (X.map ζ⁻¹) = if X.d = -1 then 1 else if X.e = 1 then 0 else 2 := by
  rw [X.length_eq hn ht]
  exact X.trivial_value hk hy

end HTWM

#print axioms HTWM.word_metric
#print axioms HTWM.length_kappa
#print axioms HTWM.length_trivial
