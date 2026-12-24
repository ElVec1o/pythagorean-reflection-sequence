import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# ZP8d: `b(s) = 1/(√s max(1,s²))` is integrable on `(0,∞)`

`b ≤ s^{-1/2}` on `(0,1]` and `b ≤ s^{-5/2}` on `(1,∞)`.
(`bfun` is restated here; `ZP8e` checks it agrees with `ZP8c.bfun` by `rfl`.)
-/

namespace HT.R.ZP8

open Real Set MeasureTheory

noncomputable section

theorem bfun_measurable : Measurable (fun s : ℝ => 1 / (Real.sqrt s * max 1 (s ^ 2))) := by
  fun_prop

theorem bfun_le_left {s : ℝ} (hs : 0 < s) :
    1 / (Real.sqrt s * max 1 (s ^ 2)) ≤ s ^ (-(1 / 2 : ℝ)) := by
  rw [Real.rpow_neg hs.le, ← Real.sqrt_eq_rpow, one_div]
  have h1 : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  apply inv_anti₀ h1
  calc Real.sqrt s = Real.sqrt s * 1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) h1.le

theorem bfun_le_right {s : ℝ} (hs : 1 < s) :
    1 / (Real.sqrt s * max 1 (s ^ 2)) ≤ s ^ (-(5 / 2 : ℝ)) := by
  have hs0 : 0 < s := by linarith
  have h1 : 0 < Real.sqrt s := Real.sqrt_pos.2 hs0
  have he : s ^ (5 / 2 : ℝ) = Real.sqrt s * s ^ 2 := by
    rw [Real.sqrt_eq_rpow, show (5 / 2 : ℝ) = 1 / 2 + 2 by norm_num, Real.rpow_add hs0]
    norm_cast
  rw [Real.rpow_neg hs0.le, he, one_div]
  apply inv_anti₀ (by positivity)
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) h1.le

theorem bfun_integrableOn : IntegrableOn (fun s : ℝ => 1 / (Real.sqrt s * max 1 (s ^ 2))) (Ioi 0) := by
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit]
  have hnn : ∀ s : ℝ, 0 ≤ 1 / (Real.sqrt s * max 1 (s ^ 2)) := fun s => by positivity
  refine IntegrableOn.union ?_ ?_
  · have hr : IntegrableOn (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) (Ioc 0 1) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    refine hr.mono' bfun_measurable.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun s hs => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn s)]
    exact bfun_le_left hs.1
  · have hr : IntegrableOn (fun s : ℝ => s ^ (-(5 / 2 : ℝ))) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
    refine hr.mono' bfun_measurable.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall fun s hs => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn s)]
    exact bfun_le_right hs

end

end HT.R.ZP8

#print axioms HT.R.ZP8.bfun_integrableOn
