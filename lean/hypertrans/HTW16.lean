import HTCriterion
import HTW14

/-!
# HTW16: Theorem W in the project's own vocabulary

`HT.Hypertranscendental (HT.W.serW κ a)` for `0 < ‖a‖ < 1`, as one Lean theorem: `HT.Hypertranscendental` is the
definition of `HTCriterion.lean`, `HT.W.serW κ a = ∑_{k≥1} aᵏ qᵏ/(1-qᵏ)^(κ+1)` that of `HTW1.lean`, and the proof is
`HT.W.theoremW` (`HTW14.lean`); `HT.W.HyperT` unfolds to `HT.Hypertranscendental` by definition.

Memory: this file imports `HTCriterion` together with the analysis files behind `HTW14`; the import alone is
close to 3000 MB (see `NOTES_W2.md` for the measured value and the cap that was used).
-/

namespace HT.W

/-- **Theorem W**, project vocabulary: for `0 < ‖a‖ < 1` and every `κ` the series
`∑_{k≥1} aᵏ qᵏ/(1-qᵏ)^(κ+1)` satisfies no algebraic differential equation over `ℂ[q]`. -/
theorem serW_hypertranscendental (κ : ℕ) (a : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1) :
    HT.Hypertranscendental (serW κ a) :=
  theoremW κ a ha0 ha

end HT.W

#print axioms HT.W.serW_hypertranscendental
