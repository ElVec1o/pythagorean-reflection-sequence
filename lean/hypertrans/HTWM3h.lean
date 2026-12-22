import HTWM3g
import RJMetricAll

/-!
# HTWM3h: the formal metric of a state (L15, length_eq)
-/
namespace HTWM

open M3Port M3Port.EvalZeta M3Port.Cayley ComplexConjugate EltBridge RJPhi

namespace St
variable (X : St)

theorem length_eq {ζ : ℂ} (hn : ‖ζ‖ = 1) (ht : Transcendental ℤ ζ) :
    cayleyLengthC ζ (X.map ζ⁻¹) = X.gM.lRTrue + 2 * X.gM.cTrue := by
  rw [X.map_eq (ne_zero_of_norm hn), length_affC hn ht]
  have h := metricAll X.toElt
  have a := M3Port.lRTrue_toE X.gM
  have b := M3Port.cTrue_toE X.gM
  unfold toElt at h
  rw [a, b] at h
  exact_mod_cast h

end St

end HTWM
