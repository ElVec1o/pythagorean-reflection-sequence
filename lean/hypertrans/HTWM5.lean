import HTWM4e
import SF11a
import M3Port.EvalZetaGrowth

/-!
# HTWM5: Theorem 3.1, the transfer formula for the growth series (L25)

Proof term only: the imports alone are close to the memory cap.
-/

namespace HT

open PowerSeries

theorem transfer_formula {ζ : ℂ} (hn : ‖ζ‖ = 1) (ht : Transcendental ℤ ζ) (D : Disp ℂ) :
    2 * X * PowerSeries.map (Int.castRingHom ℂ) (M3Port.EvalZeta.growthSeriesC ζ) =
      (qsum fun s => lamD D.P D.g s * D.v s) + 2 * X * W0D D :=
  (congrArg (fun F => 2 * X * F) (((diagφ_eq ℂ).trans (congrArg (PowerSeries.map (Int.castRingHom ℂ))
    (M3Port.EvalZeta.growthSeriesC_eq hn ht).symm)).symm)).trans (transfer_disp D)

end HT
#print axioms HT.transfer_formula
