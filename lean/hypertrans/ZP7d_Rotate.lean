import ZP7c_KHol
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.PathConnected

/-!
# ZP7d: the scaled kernel (ray rotation)

For `0 < Re w < 2` and `z` in the slit plane,
`∫₀^∞ s^{1-w}/(1+z s²) ds = z^{w/2-1} · π/(2 sin(π w/2))` (principal branch).
For `z > 0` this is the substitution `s = t/√z` in ZP7b; it extends to the slit plane by the
identity theorem, using holomorphy in `z` (ZP7c).  This is the rotation `u = s/√z` of the plan:
with ZP4 it turns `Γ(w)(2πn)^{-w} z^{w/2-1}` into `e^{-2πn s/√z} s/(1+zs²)`.
-/

namespace HT.R.ZP7

open Complex Real Filter Topology Set Metric MeasureTheory

noncomputable section

/-- The right-hand side. -/
def Kclosed (w z : ℂ) : ℂ := z ^ (w / 2 - 1) * (π / (2 * Complex.sin (π * w / 2)))

theorem ofReal_cpow_of_log {c r : ℝ} (hc : 0 < c) (hr : 0 < r) (h : Real.log c = -(Real.log r / 2))
    (z : ℂ) : (c : ℂ) ^ z = (r : ℂ) ^ (-(z / 2)) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hc.ne'),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hr.ne'), ← ofReal_log hc.le, h, ← ofReal_log hr.le]
  push_cast; ring_nf

theorem Kfun_ofReal {w : ℂ} (h0 : 0 < w.re) (h2 : w.re < 2) {r : ℝ} (hr : 0 < r) :
    Kfun w r = Kclosed w r := by
  set c : ℝ := (Real.sqrt r)⁻¹ with hcdef
  have hsq : 0 < Real.sqrt r := Real.sqrt_pos.2 hr
  have hc : 0 < c := inv_pos.2 hsq
  have hrc : r * c ^ 2 = 1 := by
    rw [hcdef, inv_pow, Real.sq_sqrt hr.le, mul_inv_cancel₀ hr.ne']
  have hlog : Real.log c = -(Real.log r / 2) := by
    rw [hcdef, Real.log_inv, Real.log_sqrt hr.le]
  have hsub := integral_comp_mul_left_Ioi (Kint w (r : ℂ)) 0 hc
  rw [mul_zero] at hsub
  have hK : Kfun w r = (c : ℂ) * ∫ t in Ioi (0 : ℝ), Kint w (r : ℂ) (c * t) := by
    rw [hsub, Kfun, real_smul, ← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ hc.ne', ofReal_one,
      one_mul]
  have hin : ∫ t in Ioi (0 : ℝ), Kint w (r : ℂ) (c * t) =
      (c : ℂ) ^ (1 - w) * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (1 - w) / (1 + (t : ℂ) ^ 2) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht : (0 : ℝ) < t := ht
    rw [Kint, ofReal_mul, mul_cpow_ofReal_nonneg hc.le ht.le]
    have e : (1 + (r : ℂ) * ((c : ℂ) * (t : ℂ)) ^ 2) = 1 + (t : ℂ) ^ 2 := by
      have : (r : ℂ) * (c : ℂ) ^ 2 = 1 := by exact_mod_cast hrc
      linear_combination (t : ℂ) ^ 2 * this
    rw [e]; ring
  rw [hK, hin, integral_cpow_div_one_add_sq h0 h2, ← mul_assoc]
  have hc0 : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  rw [show (c : ℂ) * (c : ℂ) ^ (1 - w) = (c : ℂ) ^ (1 + (1 - w)) by
    rw [cpow_add _ _ hc0, cpow_one], ofReal_cpow_of_log hc hr hlog, Kclosed]
  congr 2; ring

theorem Kclosed_differentiableOn (w : ℂ) : DifferentiableOn ℂ (Kclosed w) slitPlane := by
  intro z hz
  exact ((DifferentiableAt.cpow_const (f := fun z : ℂ => z) differentiableAt_id hz).mul_const
    _).differentiableWithinAt

/-- **ZP7 ray rotation / scaled kernel.** -/
theorem Kfun_eq {w : ℂ} (h0 : 0 < w.re) (h2 : w.re < 2) {z : ℂ} (hz : z ∈ slitPlane) :
    ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (1 - w) / (1 + z * (s : ℂ) ^ 2) =
      z ^ (w / 2 - 1) * (π / (2 * Complex.sin (π * w / 2))) := by
  have hf := (Kfun_differentiableOn h0 h2).analyticOnNhd Complex.isOpen_slitPlane
  have hg := (Kclosed_differentiableOn w).analyticOnNhd Complex.isOpen_slitPlane
  have hU : IsPreconnected slitPlane :=
    ((starConvex_ofReal_slitPlane (x := 1) one_pos).isPathConnected (by simp)).isConnected.isPreconnected
  have h1 : ((1 : ℝ) : ℂ) ∈ slitPlane := by simp
  set u : ℕ → ℂ := fun n => ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)
  have hu : Tendsto u atTop (𝓝[≠] ((1 : ℝ) : ℂ)) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨?_, Filter.Eventually.of_forall fun n => ?_⟩
    · have : Tendsto (fun n : ℕ => 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.const_add _
      rw [add_zero] at this
      exact (Complex.continuous_ofReal.tendsto 1).comp this
    · simp only [u, mem_compl_iff, mem_singleton_iff, ofReal_inj]
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  have hfreq : ∃ᶠ v in 𝓝[≠] ((1 : ℝ) : ℂ), Kfun w v = Kclosed w v := by
    refine hu.frequently (Filter.Eventually.frequently (Filter.Eventually.of_forall fun n => ?_))
    exact Kfun_ofReal h0 h2 (by positivity)
  exact hf.eqOn_of_preconnected_of_frequently_eq hg hU h1 hfreq hz

end

end HT.R.ZP7

#print axioms HT.R.ZP7.Kfun_eq
