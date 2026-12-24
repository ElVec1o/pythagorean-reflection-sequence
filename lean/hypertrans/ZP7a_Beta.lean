import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.Gamma

/-! # ZP7a: the Beta integral on the half-line

`∫₀^∞ u^{a-1}/(1+u) du = Γ(a) Γ(1-a) = π / sin(π a)` for `0 < Re a < 1`.
Proof: `1/(1+u) = ∫₀^∞ e^{-(1+u)x} dx`, Fubini, then `∫₀^∞ u^{a-1} e^{-xu} du = x^{-a} Γ(a)`. -/

namespace HT.R.ZP7

open Complex Real MeasureTheory Set

noncomputable section

/-- The Fubini integrand. -/
def BF (a : ℂ) (u x : ℝ) : ℂ := (u : ℂ) ^ (a - 1) * ((Real.exp (-((1 + u) * x)) : ℝ) : ℂ)

theorem norm_BF (a : ℂ) {u : ℝ} (hu : 0 < u) (x : ℝ) :
    ‖BF a u x‖ = u ^ (a.re - 1) * Real.exp (-((1 + u) * x)) := by
  rw [BF, norm_mul, norm_cpow_eq_rpow_re_of_pos hu, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  simp

theorem exp_split (u x : ℝ) :
    Real.exp (-((1 + u) * x)) = Real.exp (-x) * Real.exp (-x * u ^ (1 : ℝ)) := by
  rw [Real.rpow_one, ← Real.exp_add]; ring_nf

theorem measurable_BF (a : ℂ) : Measurable (Function.uncurry (BF a)) := by
  unfold Function.uncurry BF
  exact ((Complex.measurable_ofReal.comp measurable_fst).pow_const (a - 1)).mul
    (Complex.measurable_ofReal.comp (by fun_prop))

/-- inner integral in `x`. -/
theorem integral_BF_x (a : ℂ) {u : ℝ} (hu : 0 < u) :
    ∫ x in Ioi (0 : ℝ), BF a u x = (u : ℂ) ^ (a - 1) / (1 + u) := by
  unfold BF
  rw [MeasureTheory.integral_const_mul, div_eq_mul_inv]
  congr 1
  have hre : (-(1 + (u : ℂ))).re < 0 := by simp; linarith
  have h := integral_exp_mul_complex_Ioi hre 0
  have h1 : (1 + (u : ℂ)) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  simp only [ofReal_zero, mul_zero, Complex.exp_zero] at h
  rw [neg_div_neg_eq, one_div] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
  push_cast; ring_nf

/-- inner integral in `u`. -/
theorem integral_BF_u {a : ℂ} (ha : 0 < a.re) {x : ℝ} (hx : 0 < x) :
    ∫ u in Ioi (0 : ℝ), BF a u x = ((Real.exp (-x) : ℝ) : ℂ) * ((1 / x : ℂ) ^ a * Gamma a) := by
  rw [← integral_cpow_mul_exp_neg_mul_Ioi ha hx, ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
  unfold BF
  rw [exp_split, Real.rpow_one]
  push_cast; ring_nf

theorem integral_norm_BF_u {a : ℂ} (ha : 0 < a.re) {x : ℝ} (hx : 0 < x) :
    ∫ u in Ioi (0 : ℝ), ‖BF a u x‖ =
      Real.Gamma a.re * (Real.exp (-x) * x ^ ((1 - a.re) - 1)) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := a.re - 1) (b := x)
    one_pos (by linarith) hx
  have e : ∫ u in Ioi (0 : ℝ), ‖BF a u x‖ =
      Real.exp (-x) * ∫ u in Ioi (0 : ℝ), u ^ (a.re - 1) * Real.exp (-x * u ^ (1 : ℝ)) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
    rw [norm_BF a hu, exp_split]; ring
  rw [e, h]
  simp only [sub_add_cancel, div_one, mul_one]
  rw [show (1 - a.re) - 1 = -a.re by ring]
  ring

theorem integrable_BF {a : ℂ} (h0 : 0 < a.re) (h1 : a.re < 1) :
    Integrable (Function.uncurry (BF a))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  rw [integrable_prod_iff' (measurable_BF a).aestronglyMeasurable]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hb : IntegrableOn (fun u : ℝ => Real.exp (-x) *
        (u ^ (a.re - 1) * Real.exp (-x * u ^ (1 : ℝ)))) (Ioi 0) :=
      (integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith) le_rfl hx).const_mul _
    refine hb.mono' ?_ ?_
    · exact ((measurable_BF a).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      simp only [Function.uncurry]
      rw [norm_BF a hu, exp_split]; apply le_of_eq; ring
  · have hg := (Real.GammaIntegral_convergent (s := 1 - a.re) (by linarith)).const_mul
      (Real.Gamma a.re)
    refine hg.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp only [Function.uncurry]
    rw [integral_norm_BF_u h0 hx]

/-- **Beta integral on the half-line.** -/
theorem integral_cpow_div_one_add {a : ℂ} (h0 : 0 < a.re) (h1 : a.re < 1) :
    ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (a - 1) / (1 + u) = Gamma a * Gamma (1 - a) := by
  have e1 : ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (a - 1) / (1 + u) =
      ∫ u in Ioi (0 : ℝ), ∫ x in Ioi (0 : ℝ), BF a u x :=
    setIntegral_congr_fun measurableSet_Ioi (fun u hu => (integral_BF_x a hu).symm)
  rw [e1, integral_integral_swap (integrable_BF h0 h1)]
  have e2 : ∫ x in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ), BF a u x =
      ∫ x in Ioi (0 : ℝ), Gamma a * (↑(Real.exp (-x)) * (x : ℂ) ^ ((1 - a) - 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    rw [integral_BF_u h0 hx]
    have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hx)
    rw [one_div, inv_cpow _ _ (by rw [arg_ofReal_of_nonneg (le_of_lt hx)]; exact pi_pos.ne),
      ← cpow_neg, show (1 - a) - 1 = -a by ring]
    ring
  rw [e2, MeasureTheory.integral_const_mul, Gamma_eq_integral (s := 1 - a) (by simp; linarith)]
  rfl

theorem integral_cpow_div_one_add_eq_pi {a : ℂ} (h0 : 0 < a.re) (h1 : a.re < 1) :
    ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (a - 1) / (1 + u) = π / Complex.sin (π * a) := by
  rw [integral_cpow_div_one_add h0 h1, Complex.Gamma_mul_Gamma_one_sub]

end

end HT.R.ZP7

#print axioms HT.R.ZP7.integral_cpow_div_one_add_eq_pi
