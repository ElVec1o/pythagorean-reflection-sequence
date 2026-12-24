import ZP6b_GDecay
import ZP4d_MB
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Convex

/-!
# ZP6c: MB1 for complex arguments (line `Re w = 3/2`)

For `Re U > 0`: `G(U) = (1/2π) ∫ Γ(w) (2π)^{-w} ζ(w)² U^{-w} dt`, `w = 3/2 + it`.
The right side is holomorphic on `Re U > 0`: on a small ball around `U₀` the integrand is bounded by
`B (1+|t|) e^{-η|t|}` with `η = (π/2 - |arg U₀|)/2` (ZP6b decay of `Γ`, `‖U^{-w}‖ = ‖U‖^{-3/2} e^{t arg U}`);
differentiation under the integral with the Cauchy estimate as in ZP7c.  It agrees with `G` on `(0, ∞)`
(ZP4d), so the identity theorem gives `Gfun_eq_MB_cx`.
-/

namespace HT.R.ZP6

open Complex Real Filter Topology Set Metric MeasureTheory HT.R.ZP4 LSeries

noncomputable section

def wl (t : ℝ) : ℂ := ((3/2 : ℝ) : ℂ) + t * I

/-- The complex MB integrand. -/
def hU (U : ℂ) (t : ℝ) : ℂ := MBint (wl t) * U ^ (-wl t)

def JU (U : ℂ) : ℂ := (1 / (2 * π)) * ∫ t : ℝ, hU U t

def KM : ℝ := (2 * π) ^ (-(3/2 : ℝ)) * ∑' n, ‖term dseq (3/2 : ℝ) n‖

theorem KM_nonneg : 0 ≤ KM := by unfold KM; positivity

theorem wl_re (t : ℝ) : (wl t).re = 3/2 := by simp [wl]
theorem wl_im (t : ℝ) : (wl t).im = t := by simp [wl]

theorem continuous_wl : Continuous wl := by unfold wl; fun_prop

theorem continuous_MBint_wl : Continuous fun t => MBint (wl t) := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  exact (MBint_differentiableAt (by rw [wl_re]; norm_num)).continuousAt.comp continuous_wl.continuousAt

theorem continuous_hU {U : ℂ} (hU0 : U ≠ 0) : Continuous (hU U) :=
  continuous_MBint_wl.mul (continuous_wl.neg.const_cpow (Or.inl hU0))

theorem norm_hU_le {v : ℂ} (hv : v ≠ 0) (t : ℝ) :
    ‖hU v t‖ ≤ KM * (3 * (1 + |t|) * Real.exp (-(π / 2) * |t|)) *
      (‖v‖ ^ (-(3/2 : ℝ)) * Real.exp (|arg v| * |t|)) := by
  rw [hU, norm_mul]
  have h1 : ‖MBint (wl t)‖ ≤ KM * (3 * (1 + |t|) * Real.exp (-(π / 2) * |t|)) :=
    (norm_MBint_le (c := 3/2) (by norm_num) t).trans
      (mul_le_mul_of_nonneg_left (norm_Gamma_32 t) KM_nonneg)
  have h2 : ‖v ^ (-wl t)‖ ≤ ‖v‖ ^ (-(3/2 : ℝ)) * Real.exp (|arg v| * |t|) := by
    rw [norm_cpow_of_ne_zero hv, neg_re, neg_im, wl_re, wl_im, div_eq_mul_inv, ← Real.exp_neg]
    gcongr
    rw [← abs_mul]; linarith [le_abs_self (arg v * t)]
  exact mul_le_mul h1 h2 (norm_nonneg _) (by have := KM_nonneg; positivity)

theorem measurable_hU (U : ℂ) : Measurable (hU U) := by
  unfold hU
  exact (continuous_MBint_wl.measurable).mul
    ((measurable_const.pow (continuous_wl.measurable.neg)))

/-- Local domination on a ball. -/
theorem local_bound {U₀ : ℂ} (hU₀ : 0 < U₀.re) : ∃ ε > 0, ∃ η > 0, ∃ B : ℝ, ∀ v ∈ ball U₀ ε,
    0 < v.re ∧ ∀ t : ℝ, ‖hU v t‖ ≤ B * ((1 + |t|) * Real.exp (-η * |t|)) := by
  have hslit : U₀ ∈ slitPlane := Or.inl hU₀
  have hU0 : U₀ ≠ 0 := slitPlane_ne_zero hslit
  have harg : |arg U₀| < π / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hU₀)
  set η := (π / 2 - |arg U₀|) / 2
  have hη : 0 < η := by simp only [η]; linarith
  have e1 : ∀ᶠ v in 𝓝 U₀, 0 < v.re := (Complex.continuous_re.continuousAt).eventually (lt_mem_nhds hU₀)
  have e2 : ∀ᶠ v in 𝓝 U₀, ‖U₀‖ / 2 < ‖v‖ :=
    continuous_norm.continuousAt.eventually (lt_mem_nhds (by have := norm_pos_iff.2 hU0; linarith))
  have e3 : ∀ᶠ v in 𝓝 U₀, |arg v| < |arg U₀| + η :=
    ((continuousAt_arg hslit).abs).eventually (gt_mem_nhds (by linarith))
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 (e1.and (e2.and e3))
  refine ⟨ε, hε, η, hη, KM * 3 * (‖U₀‖ / 2) ^ (-(3/2 : ℝ)), fun v hv => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hb (mem_ball.1 hv)
  refine ⟨h1, fun t => ?_⟩
  have hv0 : v ≠ 0 := fun h => by rw [h] at h1; simp at h1
  have hn : ‖v‖ ^ (-(3/2 : ℝ)) ≤ (‖U₀‖ / 2) ^ (-(3/2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by have := norm_pos_iff.2 hU0; positivity) h2.le (by norm_num)
  have he : Real.exp (-(π / 2) * |t|) * Real.exp (|arg v| * |t|) ≤ Real.exp (-η * |t|) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.2
    have : |arg v| ≤ π / 2 - η := by simp only [η] at h3 ⊢; linarith
    nlinarith [abs_nonneg t]
  refine (norm_hU_le hv0 t).trans ?_
  have hK := KM_nonneg
  calc KM * (3 * (1 + |t|) * Real.exp (-(π / 2) * |t|)) * (‖v‖ ^ (-(3/2 : ℝ)) * Real.exp (|arg v| * |t|))
      = KM * 3 * ‖v‖ ^ (-(3/2 : ℝ)) * (1 + |t|) *
          (Real.exp (-(π / 2) * |t|) * Real.exp (|arg v| * |t|)) := by ring
    _ ≤ KM * 3 * (‖U₀‖ / 2) ^ (-(3/2 : ℝ)) * (1 + |t|) * Real.exp (-η * |t|) := by gcongr
    _ = _ := by ring

theorem hU_differentiableAt {v : ℂ} (hv : 0 < v.re) (t : ℝ) : DifferentiableAt ℂ (fun v => hU v t) v :=
  (differentiableAt_const _).mul ((differentiableAt_id).cpow_const (Or.inl hv))

theorem JU_differentiableAt {U₀ : ℂ} (hU₀ : 0 < U₀.re) : DifferentiableAt ℂ JU U₀ := by
  obtain ⟨ε, hε, η, hη, B, hb⟩ := local_bound hU₀
  set bd : ℝ → ℝ := fun t => B * ((1 + |t|) * Real.exp (-η * |t|))
  have hbd_int : Integrable bd := (integrable_decay hη).const_mul B
  set F' : ℂ → ℝ → ℂ := fun x t => deriv (fun v => hU v t) x
  have hR : 0 < ε / 4 := by positivity
  have hcl : ∀ x ∈ ball U₀ (ε / 2), closedBall x (ε / 4) ⊆ ball U₀ ε := by
    intro x hx v hv
    rw [mem_ball] at hx ⊢; rw [mem_closedBall] at hv
    calc dist v U₀ ≤ dist v x + dist x U₀ := dist_triangle _ _ _
      _ < ε := by linarith
  have hdiff : ∀ t : ℝ, ∀ x ∈ ball U₀ (ε / 2), HasDerivAt (fun v => hU v t) (F' x t) x := fun t x hx =>
    (hU_differentiableAt (hb x (hcl x hx (mem_closedBall_self hR.le))).1 t).hasDerivAt
  have hbd : ∀ t : ℝ, ∀ x ∈ ball U₀ (ε / 2), ‖F' x t‖ ≤ bd t / (ε / 4) := by
    intro t x hx
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR
    · apply DifferentiableOn.diffContOnCl
      rw [closure_ball x hR.ne']
      intro v hv
      exact (hU_differentiableAt (hb v (hcl x hx hv)).1 t).differentiableWithinAt
    · intro v hv
      exact (hb v (hcl x hx (sphere_subset_closedBall hv))).2 t
  set h : ℕ → ℂ := fun n => (((ε / 4) * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ)
  have hh0 : ∀ n, h n ≠ 0 := fun n => by
    simp only [h, ne_eq, Complex.ofReal_eq_zero]; positivity
  have hhlim : Tendsto h atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨?_, Filter.Eventually.of_forall fun n => hh0 n⟩
    have : Tendsto (fun n : ℕ => (ε / 4) * (1 / ((n : ℝ) + 1))) atTop (𝓝 ((ε / 4) * 0)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _
    rw [mul_zero] at this
    have := (Complex.continuous_ofReal.tendsto 0).comp this
    rw [Complex.ofReal_zero] at this
    exact this
  have hF'meas : AEStronglyMeasurable (F' U₀) volume := by
    apply aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n t => (h n)⁻¹ • (hU (U₀ + h n) t - hU U₀ t))
    · intro n
      exact (((measurable_hU _).sub (measurable_hU _)).const_smul (h n)⁻¹).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun t => ?_
      have hd := hdiff t U₀ (mem_ball_self (by positivity))
      exact (hasDerivAt_iff_tendsto_slope_zero.1 hd).comp hhlim
  have hint0 : Integrable (hU U₀) :=
    hbd_int.mono' (measurable_hU U₀).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => (hb U₀ (mem_ball_self hε)).2 t)
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F := hU) (x₀ := U₀)
    (bound := fun t => bd t / (ε / 4)) (F' := F')
    (ball_mem_nhds U₀ (by positivity : 0 < ε / 2))
    (Filter.Eventually.of_forall fun v => (measurable_hU v).aestronglyMeasurable)
    hint0 hF'meas
    (Filter.Eventually.of_forall fun t => hbd t)
    (hbd_int.div_const _)
    (Filter.Eventually.of_forall fun t => hdiff t)
  exact (hmain.2.differentiableAt).const_mul _

theorem JU_ofReal {x : ℝ} (hx : 0 < x) : HT.R.ZP8.Gfun x = JU x := by
  rw [Gfun_eq_MB (c := 3/2) (by norm_num) hx, JU]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  have := MBline_eq (c := 3/2) hx t
  simp only [MBline] at this
  beta_reduce
  rw [this, hU, wl]
  ring

/-- **Complex MB1** on the line `3/2`. -/
theorem Gfun_eq_MB_cx {U : ℂ} (hU0 : 0 < U.re) :
    HT.R.ZP8.Gfun U = (1 / (2 * π)) * ∫ t : ℝ, MBint (wl t) * U ^ (-wl t) := by
  set D : Set ℂ := {z | 0 < z.re}
  have hDo : IsOpen D := isOpen_lt continuous_const Complex.continuous_re
  have hf := (HT.R.ZP8.Gfun_differentiableOn).analyticOnNhd hDo
  have hg : AnalyticOnNhd ℂ JU D :=
    (show DifferentiableOn ℂ JU D from fun z hz => (JU_differentiableAt hz).differentiableWithinAt).analyticOnNhd hDo
  have hpc : IsPreconnected D := (convex_halfSpace_re_gt 0).isPreconnected
  have h1 : ((1 : ℝ) : ℂ) ∈ D := by simp [D]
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
  have hfreq : ∃ᶠ v in 𝓝[≠] ((1 : ℝ) : ℂ), HT.R.ZP8.Gfun v = JU v := by
    refine hu.frequently (Filter.Eventually.frequently (Filter.Eventually.of_forall fun n => ?_))
    exact JU_ofReal (by positivity)
  exact hf.eqOn_of_preconnected_of_frequently_eq hg hpc h1 hfreq hU0

end

end HT.R.ZP6

#print axioms HT.R.ZP6.Gfun_eq_MB_cx
