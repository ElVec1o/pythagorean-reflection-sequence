import M3Port.PowerSeriesU

/-!
# SF11a: M3's array against `m3Series` and `elementSeries`

The left sides are `diagφ L Warr` and `Vser L` written out, so that this file needs few imports.
-/

namespace HT

open PowerSeries

theorem diagφ_eq (L : Type) [Field L] :
    (PowerSeries.mk fun N => ((∑ m ∈ Finset.range (N / 2 + 1), M3Port.W (N - 2 * m) m : ℤ) : L)) =
      PowerSeries.map (Int.castRingHom L) (M3Port.diagSubst M3Port.m3Series) := by
  ext N
  rw [coeff_mk, coeff_map, M3Port.diagSubst, coeff_mk]
  exact congrArg _ (Finset.sum_congr rfl fun m _ => (M3Port.coeff_m3Series _ _).symm)

theorem Vser_eq (L : Type) [Field L] :
    (PowerSeries.mk fun n => ((∑ m ∈ Finset.range (n + 2), M3Port.W n m : ℤ) : L)) =
      PowerSeries.map (Int.castRingHom L) (PowerSeries.map (Polynomial.evalRingHom 1) M3Port.elementSeries) := by
  ext n
  rw [coeff_mk, coeff_map, coeff_map, M3Port.elementSeries_eq_m3Series, M3Port.m3Series, coeff_mk,
    M3Port.ySum, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun m _ => ?_)
  simp

end HT
#print axioms HT.diagφ_eq
#print axioms HT.Vser_eq
