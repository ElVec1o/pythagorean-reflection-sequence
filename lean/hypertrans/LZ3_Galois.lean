import HTW19
import HTLambert
import HTDAClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# LZ3: Galois conjugation for the Lambert series at roots of unity

`lambert_ht_of_sum`: if `∑_{η ∈ L of order m} lambert η` is hypertranscendental, `L` a field of characteristic `0`,
then so is `lambert a` for every primitive `m`-th root of unity `a` in any field of characteristic `0`.
No analysis is imported.
-/

namespace HT.R.LZ

open HT.W
open scoped IntermediateField

noncomputable section

variable {K : Type} [Field K] [CharZero K] {L : Type} [Field L] [CharZero L]

theorem DA_sum {ι : Type*} (s : Finset ι) (f : ι → PowerSeries L) (h : ∀ i ∈ s, HT.UN.DA (f i)) :
    HT.UN.DA (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have := HT.UN.DA.const (0 : L)
    rwa [map_zero] at this
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Two primitive `m`-th roots of unity, in two fields of characteristic `0`, are conjugate over `ℚ`. -/
theorem lambert_ht_conj {a : K} {b : L} {m : ℕ} (hm : 1 ≤ m) (ha : IsPrimitiveRoot a m)
    (hb : IsPrimitiveRoot b m) (H : HT.Hypertranscendental (HT.lambert b)) :
    HT.Hypertranscendental (HT.lambert a) := by
  have hint : IsIntegral ℚ a := (ha.isIntegral hm).tower_top
  have hmem : b ∈ (minpoly ℚ a).aroots L := by
    rw [Polynomial.mem_aroots]
    refine ⟨minpoly.ne_zero hint, ?_⟩
    rw [← Polynomial.cyclotomic_eq_minpoly_rat ha hm, Polynomial.cyclotomic_eq_minpoly_rat hb hm]
    exact minpoly.aeval ℚ b
  let φ : ℚ⟮a⟯ →ₐ[ℚ] L := (IntermediateField.algHomAdjoinIntegralEquiv ℚ hint).symm ⟨b, hmem⟩
  have hφ : (φ : ℚ⟮a⟯ →+* L) (IntermediateField.AdjoinSimple.gen ℚ a) = b :=
    IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hint ⟨b, hmem⟩
  have h := of_embedding (fun {R} _ b => HT.lambert b) (fun i b => HT.map_lambert i b) (K := K)
    (IntermediateField.AdjoinSimple.gen ℚ a) (φ : ℚ⟮a⟯ →+* L) (by rw [hφ]; exact H)
  rwa [IntermediateField.AdjoinSimple.algebraMap_gen ℚ a] at h

theorem lambert_ht_of_sum {a : K} {m : ℕ} (hm : 1 ≤ m) (ha : IsPrimitiveRoot a m)
    (H : HT.Hypertranscendental (∑ η ∈ primitiveRoots m L, HT.lambert η)) :
    HT.Hypertranscendental (HT.lambert a) := by
  by_contra hcon
  refine DA_sum (primitiveRoots m L) (fun η => HT.lambert η) (fun η hη hη' => ?_) H
  exact hcon (lambert_ht_conj hm ha ((mem_primitiveRoots hm).1 hη) hη')

end

end HT.R.LZ

#print axioms HT.R.LZ.lambert_ht_of_sum
