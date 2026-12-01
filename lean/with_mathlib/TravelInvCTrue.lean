/-
  TravelInvCTrue.lean
  ===================
  `prop:travelinv` (paper2a) stated against the objects that actually grade the series
  `W(x,y)` of `thm:M3prime` / `thm:model`: the site-local closed forms
  `CorrectedSpan.lRTrue`, `CorrectedSpan.cTrue`.

  * `PureTravel g`  : the lamp support lies inside the travel interval, i.e. every edge
                      off travel carries zero deposit.
  * `noGap_of_pureTravel` : (kstar ≠ 0) no edge of the CORRECTED span `[ATrue, BTrue]` is a
                      gap edge (`GapRuns.IsGap`).
  * `cTrue_eq_zero_of_noGap` : (kstar ≠ 0) no gap edge in the corrected span ⇒ `cTrue = 0`.
                      Uses only `GapRuns.cut_adj_gap` (every cut site, marker sites
                      included, is adjacent to a gap edge) and the fact that the boundary
                      shield needs `kstar = 0`.
  * `cTrue_eq_zero_of_pureTravel` : every pure-travel element has `cTrue = 0`
                      (all signs of `kstar`, including `kstar = 0`, where pure travel forces
                      `d ≡ 0` and the boundary shield cannot fire).
  * `wordLength_eq_lRTrue_of_pureTravel` : with `metricAll`, word length = `lRTrue` on
                      pure-travel elements.

  No appeal to the relaxed-minimum reading of `lR`, to `Realisation`, or to `thm:nogap`.
  No sorry, no native_decide.
-/
import GapRuns
import RJMetricAll

namespace TravelInvCTrue

open SiteCost CorrectedSpan GapRuns

variable (g : EltBridge.Elt)

/-- Pure travel: the lamp support lies inside the travel interval `I_k`. -/
def PureTravel : Prop := ∀ j : ℤ, travel g.kstar j = 0 → g.d j = 0

/-- Under pure travel, an occupied edge is a travel edge. -/
theorem travel_ne_of_mem_occTrue (hp : PureTravel g) {j : ℤ} (hj : j ∈ occTrue g) :
    travel g.kstar j ≠ 0 := by
  rw [mem_occTrue_iff] at hj
  intro ht
  exact hj ⟨hp j ht, ht⟩

/-- **A pure-travel element has no gap edge in its corrected span** (`kstar ≠ 0`). -/
theorem noGap_of_pureTravel (hk : g.kstar ≠ 0) (hp : PureTravel g) :
    ∀ j, ATrue g ≤ j → j ≤ BTrue g → ¬ IsGap g j := by
  intro j hAj hjB hgap
  have hA : travel g.kstar (ATrue g) ≠ 0 := by
    apply travel_ne_of_mem_occTrue g hp
    rw [ATrue_eq_min g hk]; exact Finset.min'_mem _ _
  have hB : travel g.kstar (BTrue g) ≠ 0 := by
    apply travel_ne_of_mem_occTrue g hp
    rw [BTrue_eq_max g hk]; exact Finset.max'_mem _ _
  rw [isGap_iff] at hgap
  have hA' := (not_congr (travel_eq_zero_iff g.kstar (ATrue g))).1 hA
  have hB' := (not_congr (travel_eq_zero_iff g.kstar (BTrue g))).1 hB
  omega

/-- **No gap edge in the corrected span forces `cTrue = 0`** (`kstar ≠ 0`). -/
theorem cTrue_eq_zero_of_noGap (hk : g.kstar ≠ 0)
    (hng : ∀ j, ATrue g ≤ j → j ≤ BTrue g → ¬ IsGap g j) : cTrue g = 0 := by
  classical
  unfold cTrue
  rw [if_neg (fun h => hk h.1.1), add_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s hs hc
  rw [Finset.mem_Ioo] at hs
  rcases cut_adj_gap g hk s hc with h | h
  · exact hng (s - 1) (by omega) (by omega) h
  · exact hng s (by omega) (by omega) h

theorem travel_zero (j : ℤ) : travel 0 j = 0 := by
  unfold travel; split_ifs <;> omega

/-- `kstar = 0`: pure travel forces `d ≡ 0`, the corrected span is empty, and the boundary
shield cannot fire. -/
theorem cTrue_eq_zero_of_pureTravel_zero (hk : g.kstar = 0) (hp : PureTravel g) :
    cTrue g = 0 := by
  classical
  have hd : ∀ j, g.d j = 0 := fun j => hp j (by rw [hk]; exact travel_zero j)
  have hocc : occTrue g = ∅ := by
    ext j
    rw [mem_occTrue_iff]
    constructor
    · intro h; exact absurd ⟨hd j, by rw [hk]; exact travel_zero j⟩ h
    · intro h; simp at h
  have hne : ¬ (occTrue g).Nonempty := by rw [hocc]; exact Finset.not_nonempty_empty
  have hA : ATrue g = 0 := by unfold ATrue; rw [dif_neg hne]
  have hB : BTrue g = -1 := by unfold BTrue; rw [dif_neg hne]
  unfold cTrue
  rw [hA, hB, if_neg (fun h => by obtain ⟨j, -, hj⟩ := h.1.2.2.2; exact hj (hd j))]
  simp

/-- **`prop:travelinv`, combinatorial core: every pure-travel element has `cTrue = 0`.** -/
theorem cTrue_eq_zero_of_pureTravel (hp : PureTravel g) : cTrue g = 0 := by
  by_cases hk : g.kstar = 0
  · exact cTrue_eq_zero_of_pureTravel_zero g hk hp
  · exact cTrue_eq_zero_of_noGap g hk (noGap_of_pureTravel g hk hp)

/-- **On pure-travel elements the word length is the closed-form relaxed length.** -/
theorem wordLength_eq_lRTrue_of_pureTravel (hp : PureTravel g) :
    (EltBridge.Elt.wordLength g : ℤ) = (lRTrue g : ℤ) := by
  rw [metricAll g, cTrue_eq_zero_of_pureTravel g hp]
  simp

end TravelInvCTrue

#print axioms TravelInvCTrue.noGap_of_pureTravel
#print axioms TravelInvCTrue.cTrue_eq_zero_of_noGap
#print axioms TravelInvCTrue.cTrue_eq_zero_of_pureTravel
#print axioms TravelInvCTrue.wordLength_eq_lRTrue_of_pureTravel
