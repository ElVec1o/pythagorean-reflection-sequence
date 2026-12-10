/-
M3Port/PowerSeriesU.lean
========================
`U = W(x, x²)`: the word-length growth series `Σ_N #{g : wordLength g = N} x^N ∈ ℤ[[x]]`
equals M3's `W_+ + W_- + W_0 ∈ ℤ[y][[x]]` (`M3Port.m3Series`) at `y = x²`.  The word length
is linked to `lRTrue + 2 cTrue` by `metricAll` (RJMetricAll.lean).

No sorry, no native_decide, no axioms.
-/
import M3Port.PowerSeries
import RJMetricAll

namespace M3Port

open EltBridge

/-! ### `U = W(x, x²)` -/

/-- `F(x, x²)` for `F ∈ ℤ[y][[x]]`: `[x^N] = Σ_{2m ≤ N} [x^{N-2m} y^m] F`. -/
noncomputable def diagSubst (F : PowerSeries (Polynomial ℤ)) : PowerSeries ℤ :=
  PowerSeries.mk fun N => ∑ m ∈ Finset.range (N / 2 + 1), (PowerSeries.coeff (N - 2 * m) F).coeff m

/-- The number of group elements of word length `N`. -/
noncomputable def countU (N : ℕ) : ℕ :=
  Nat.card (Cls (fun g => Elt.wordLength g = N))

/-- **The growth series** `U = Σ_N #{g : wordLength g = N} x^N`. -/
noncomputable def uSeries : PowerSeries ℤ :=
  PowerSeries.mk fun N => (countU N : ℤ)

theorem sum_range_list (f : ℕ → ℤ) :
    ∀ k, ∑ m ∈ Finset.range k, f m = ((List.range k).map f).sum
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append,
      sum_range_list f k]
    simp

theorem countU_eq (N : ℕ) :
    (countU N : ℤ) = ∑ m ∈ Finset.range (N / 2 + 1), W (N - 2 * m) m := by
  have hs := fun m => M3prime_exists_correctedSpan (N - 2 * m) m
  choose gsf hlen hval hcov hpw using hs
  let L := (List.range (N / 2 + 1)).flatMap gsf
  have hcard : countU N = L.length := by
    unfold countU
    apply card_cls
    · intro g hg
      obtain ⟨m, hm, hg⟩ := List.mem_flatMap.1 hg
      obtain ⟨h1, h2⟩ := hval m g hg
      have hm' := List.mem_range.1 hm
      have := metricAll g
      have hN : 2 * m ≤ N := by omega
      omega
    · intro g hg
      have := metricAll g
      have hm : CorrectedSpan.cTrue g < N / 2 + 1 := by omega
      obtain ⟨g', hg', hs⟩ := hcov (CorrectedSpan.cTrue g) g (by omega) rfl
      exact ⟨g', List.mem_flatMap.2 ⟨_, List.mem_range.2 hm, hg'⟩, hs⟩
    · rw [List.pairwise_flatMap]
      refine ⟨fun m _ => hpw m, ?_⟩
      refine (List.nodup_range).imp ?_
      intro a b hab x hx y hy hxy
      exact hab ((hval a x hx).2.symm.trans
        ((PhiLipschitz.cTrue_congr hxy).trans (hval b y hy).2))
  rw [hcard, List.length_flatMap, sum_range_list, Nat.cast_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro m _
  exact hlen m

/-- **`U = W(x, x²)`**: the word-length growth series is M3's `W_+ + W_- + W_0` at `y = x²`. -/
theorem uSeries_eq : uSeries = diagSubst m3Series := by
  ext N
  unfold uSeries diagSubst
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, countU_eq]
  exact Finset.sum_congr rfl (fun m _ => (coeff_m3Series _ _).symm)

theorem uSeries_eq_elementSeries : uSeries = diagSubst elementSeries := by
  rw [elementSeries_eq_m3Series, uSeries_eq]

end M3Port

#print axioms M3Port.countU_eq
#print axioms M3Port.uSeries_eq
#print axioms M3Port.uSeries_eq_elementSeries
