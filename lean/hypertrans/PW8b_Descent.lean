import HTW17
import HTW19
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.RootsOfUnity.Minpoly

/-!
# PW8b: from an algebraically closed field to any field of characteristic `0`

`serR_ht_of_diff`: over `ℂ`, `serR 1 a - serR 1 a⁻¹` hypertranscendental implies `serR 1 a` hypertranscendental.
`serR_ht_descend`: if `serR 1 b` is hypertranscendental for every primitive `m`-th root of unity `b` in one
algebraically closed field `L` of characteristic `0`, then so
is `serR 1 a` for a primitive `m`-th root of unity `a` in any field of characteristic `0`. No analysis is imported.
`PW8_Final` uses `L = ℂ` and discharges the hypothesis `H`.
-/

namespace HT.R.PW

open Complex HT.W HT.R
open scoped Real

noncomputable section

/-- `∑ (a^k + a^{-k}) l q^{kl} = serR 1 a + serR 1 a⁻¹`. -/
theorem Xs_eq (a : ℂ) (h0 : a ≠ 0) (h1 : a ≠ 1) :
    HT.UN.Xs (HT.UN.pK a h0 h1) = serR 1 a + serR 1 a⁻¹ := by
  rw [serR_one, serR_one, ← HT.UN.dsum_add]
  unfold HT.UN.Xs
  congr 1
  funext k n
  simp only [HT.UN.Par.e, HT.UN.pK_a, HT.UN.pK_b]
  ring

/-- `∑ (a^k - a^{-k}) l q^{kl} = serR 1 a - serR 1 a⁻¹`. -/
theorem dsum_diff (a : ℂ) :
    HT.UN.dsum (fun k l : ℕ => (a ^ k - a⁻¹ ^ k) * (l : ℂ)) = serR 1 a - serR 1 a⁻¹ := by
  rw [serR_one, serR_one]
  ext n
  rw [map_sub]
  unfold HT.UN.dsum
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- If the odd part of `serR 1 a` is hypertranscendental, so is `serR 1 a` (the even part is `DA_Xs`). -/
theorem serR_ht_of_diff {a : ℂ} (ha0 : a ≠ 0) (ha1 : a ≠ 1)
    (hg : HT.Hypertranscendental (serR 1 a - serR 1 a⁻¹)) : HT.Hypertranscendental (serR 1 a) := by
  by_contra hcon
  have d1 : HT.UN.DA (serR 1 a) := hcon
  have d2 : HT.UN.DA (serR 1 a⁻¹) := by
    have h := HT.UN.DA.sub (HT.UN.DA_Xs a ha0 ha1) d1
    rwa [Xs_eq a ha0 ha1, add_sub_cancel_left] at h
  have d3 : HT.UN.DA (serR 1 a - serR 1 a⁻¹) := HT.UN.DA.sub d1 d2
  exact d3 hg

open scoped IntermediateField

variable {K : Type} [Field K] [CharZero K] {L : Type} [Field L] [CharZero L] [IsAlgClosed L]

/-- Descent from `L` by an embedding of `ℚ(a)`. -/
theorem serR_ht_descend {a : K} {m : ℕ} (ha : IsPrimitiveRoot a m) (hm : 3 ≤ m)
    (H : ∀ b : L, IsPrimitiveRoot b m → HT.Hypertranscendental (serR 1 b)) :
    HT.Hypertranscendental (serR 1 a) := by
  have hint : IsIntegral ℚ a := (ha.isIntegral (by omega)).tower_top
  haveI : FiniteDimensional ℚ ℚ⟮a⟯ := IntermediateField.adjoin.finiteDimensional hint
  haveI : Algebra.IsAlgebraic ℚ ℚ⟮a⟯ := Algebra.IsAlgebraic.of_finite ℚ ℚ⟮a⟯
  let φ : ℚ⟮a⟯ →+* L := (IsAlgClosed.lift : ℚ⟮a⟯ →ₐ[ℚ] L).toRingHom
  have hg : algebraMap ℚ⟮a⟯ K (IntermediateField.AdjoinSimple.gen ℚ a) = a :=
    IntermediateField.AdjoinSimple.algebraMap_gen ℚ a
  have hgen : IsPrimitiveRoot (IntermediateField.AdjoinSimple.gen ℚ a) m := by
    refine IsPrimitiveRoot.of_map_of_injective (f := algebraMap ℚ⟮a⟯ K) ?_ (algebraMap ℚ⟮a⟯ K).injective
    rw [hg]
    exact ha
  have hφ : IsPrimitiveRoot (φ (IntermediateField.AdjoinSimple.gen ℚ a)) m :=
    hgen.map_of_injective φ.injective
  have h := of_embedding (fun {R} _ b => serR 1 b) (fun i b => map_serR i 1 b) (K := K) _ φ
    (H _ hφ)
  rwa [hg] at h

end

end HT.R.PW

#print axioms HT.R.PW.serR_ht_descend
