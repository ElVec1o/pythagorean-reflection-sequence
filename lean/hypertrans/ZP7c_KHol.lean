import ZP7b_Kernel
import ZP8b
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Liouville

/-!
# ZP7c: `K(w,z) = ∫₀^∞ s^{1-w}/(1+z s²) ds` is holomorphic in `z` on the slit plane

For fixed `0 < Re w < 2`.  Domination: `‖1 + z s²‖ ≥ κ(z)² min(1,‖z‖) (1+s²)/2` (from ZP8b), and
`s^{1-Re w}/(1+s²)` is integrable because its integral (ZP7b) is non-zero.  Differentiation under the
integral sign with the Cauchy estimate, as in ZP8e.
-/

namespace HT.R.ZP7

open Complex Real Filter Topology Set Metric MeasureTheory HT.R.ZP8

noncomputable section

/-- The scaled kernel integrand. -/
def Kint (w z : ℂ) (s : ℝ) : ℂ := (s : ℂ) ^ (1 - w) / (1 + z * (s : ℂ) ^ 2)

/-- The scaled kernel. -/
def Kfun (w z : ℂ) : ℂ := ∫ s in Ioi (0 : ℝ), Kint w z s

def kap (z : ℂ) : ℝ := (z ^ (1 / 2 : ℂ)).re / ‖z ^ (1 / 2 : ℂ)‖

def AK (z : ℂ) : ℝ := 2 / (kap z ^ 2 * min 1 ‖z‖)

def bK (σ : ℝ) (s : ℝ) : ℝ := s ^ (1 - σ) / (1 + s ^ 2)

theorem kap_pos {z : ℂ} (hz : z ∈ slitPlane) : 0 < kap z := by
  have hv := sqrt_re_pos hz
  exact div_pos hv (lt_of_lt_of_le hv (Complex.re_le_norm _))

theorem min_pos' {z : ℂ} (hz : z ∈ slitPlane) : 0 < min 1 ‖z‖ :=
  lt_min one_pos (norm_pos_iff.2 (slitPlane_ne_zero hz))

theorem lower_bd {z : ℂ} (hz : z ∈ slitPlane) (s : ℝ) :
    kap z ^ 2 * min 1 ‖z‖ * (1 + s ^ 2) ≤ 2 * ‖1 + z * (s : ℂ) ^ 2‖ := by
  have h1 : kap z ^ 2 ≤ ‖1 + z * (s : ℂ) ^ 2‖ := one_add_ge1 hz s
  have h2 : kap z ^ 2 * (‖z‖ * s ^ 2) ≤ ‖1 + z * (s : ℂ) ^ 2‖ := one_add_ge2 hz s
  have hk : 0 ≤ kap z ^ 2 := sq_nonneg _
  have hm1 : min 1 ‖z‖ ≤ 1 := min_le_left _ _
  have hm2 : min 1 ‖z‖ ≤ ‖z‖ := min_le_right _ _
  have hs : 0 ≤ s ^ 2 := sq_nonneg _
  have a1 : kap z ^ 2 * min 1 ‖z‖ ≤ kap z ^ 2 := mul_le_of_le_one_right hk hm1
  have a2 : kap z ^ 2 * min 1 ‖z‖ * s ^ 2 ≤ kap z ^ 2 * (‖z‖ * s ^ 2) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm2 hs) hk
  nlinarith

theorem one_add_ne_zero' {z : ℂ} (hz : z ∈ slitPlane) (s : ℝ) : 1 + z * (s : ℂ) ^ 2 ≠ 0 := by
  intro h
  have := lower_bd hz s
  rw [h, norm_zero, mul_zero] at this
  have : 0 < kap z ^ 2 * min 1 ‖z‖ * (1 + s ^ 2) := by
    have := kap_pos hz; have := min_pos' hz; positivity
  linarith

theorem norm_Kint_le (w : ℂ) {z : ℂ} (hz : z ∈ slitPlane) {s : ℝ} (hs : 0 < s) :
    ‖Kint w z s‖ ≤ AK z * bK w.re s := by
  have hk := kap_pos hz
  have hm := min_pos' hz
  have hlb := lower_bd hz s
  have hN : 0 < ‖1 + z * (s : ℂ) ^ 2‖ := norm_pos_iff.2 (one_add_ne_zero' hz s)
  rw [Kint, norm_div, norm_cpow_eq_rpow_re_of_pos hs, AK, bK]
  simp only [sub_re, one_re]
  have hp : 0 < s ^ (1 - w.re) := Real.rpow_pos_of_pos hs _
  rw [div_mul_div_comm, mul_comm 2 _]
  rw [div_le_div_iff₀ hN (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hlb hp.le]

theorem measurable_Kint (w z : ℂ) : Measurable (Kint w z) := by
  unfold Kint
  exact (Complex.measurable_ofReal.pow_const (1 - w)).div
    (measurable_const.add (measurable_const.mul (Complex.measurable_ofReal.pow_const 2)))

theorem bK_integrable {σ : ℝ} (h0 : 0 < σ) (h2 : σ < 2) : IntegrableOn (bK σ) (Ioi 0) := by
  have hv := integral_cpow_div_one_add_sq (w := (σ : ℂ)) (by simpa using h0) (by simpa using h2)
  have hne : (π : ℂ) / (2 * Complex.sin (π * σ / 2)) ≠ 0 := by
    have hs : 0 < Real.sin (π * σ / 2) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by nlinarith [Real.pi_pos])
    have : Complex.sin (π * σ / 2) = (Real.sin (π * σ / 2) : ℂ) := by push_cast; ring_nf
    rw [this]
    exact div_ne_zero (ofReal_ne_zero.mpr pi_ne_zero)
      (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr hs.ne'))
  rw [← hv] at hne
  have hI : IntegrableOn (fun s : ℝ => ‖(s : ℂ) ^ (1 - (σ : ℂ)) / (1 + (s : ℂ) ^ 2)‖) (Ioi 0) :=
    (Integrable.of_integral_ne_zero hne).norm
  refine IntegrableOn.congr_fun hI (fun s hs => ?_) measurableSet_Ioi
  have hs : (0 : ℝ) < s := hs
  have e : (1 + (s : ℂ) ^ 2) = ((1 + s ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [e, norm_div, norm_cpow_eq_rpow_re_of_pos hs, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), bK]
  simp

theorem AK_continuousAt {z : ℂ} (hz : z ∈ slitPlane) : ContinuousAt AK z := by
  have hv : ContinuousAt (fun w : ℂ => w ^ (1 / 2 : ℂ)) z := continuousAt_cpow_const hz
  have hre : ContinuousAt (fun w : ℂ => (w ^ (1 / 2 : ℂ)).re) z :=
    Complex.continuous_re.continuousAt.comp hv
  have hno : ContinuousAt (fun w : ℂ => ‖w ^ (1 / 2 : ℂ)‖) z :=
    continuous_norm.continuousAt.comp hv
  have hn0 : ‖z ^ (1 / 2 : ℂ)‖ ≠ 0 := by
    have := sqrt_re_pos hz
    exact (lt_of_lt_of_le this (Complex.re_le_norm _)).ne'
  have hk : ContinuousAt kap z := hre.div hno hn0
  have hm : ContinuousAt (fun w : ℂ => min 1 ‖w‖) z :=
    continuousAt_const.min continuous_norm.continuousAt
  have hpos : 0 < kap z ^ 2 * min 1 ‖z‖ := by
    have := kap_pos hz; have := min_pos' hz; positivity
  exact continuousAt_const.div ((hk.pow 2).mul hm) hpos.ne'

theorem Kint_differentiableAt (w : ℂ) {z : ℂ} (hz : z ∈ slitPlane) (s : ℝ) :
    DifferentiableAt ℂ (fun z => Kint w z s) z :=
  (differentiableAt_const _).div (by fun_prop) (one_add_ne_zero' hz s)

theorem Kint_integrable {w : ℂ} (h0 : 0 < w.re) (h2 : w.re < 2) {z : ℂ} (hz : z ∈ slitPlane) :
    Integrable (Kint w z) (volume.restrict (Ioi 0)) := by
  refine ((bK_integrable h0 h2).const_mul (AK z)).mono' (measurable_Kint w z).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  exact Filter.Eventually.of_forall fun s hs => norm_Kint_le w hz hs

theorem Kfun_differentiableAt {w : ℂ} (h0 : 0 < w.re) (h2 : w.re < 2) {z : ℂ}
    (hz : z ∈ slitPlane) : DifferentiableAt ℂ (Kfun w) z := by
  obtain ⟨ε0, hε0, hb0⟩ := Metric.isOpen_iff.1 Complex.isOpen_slitPlane z hz
  have hA : ∀ᶠ v in 𝓝 z, AK v < AK z + 1 :=
    (AK_continuousAt hz).eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨ε1, hε1, hb1⟩ := Metric.eventually_nhds_iff.1 hA
  set ε := min ε0 ε1
  have hε : 0 < ε := lt_min hε0 hε1
  set B := AK z + 1
  have hball : ∀ v ∈ ball z ε, v ∈ slitPlane ∧ AK v ≤ B := fun v hv =>
    ⟨hb0 (ball_subset_ball (min_le_left _ _) hv),
      (hb1 (lt_of_lt_of_le (mem_ball.1 hv) (min_le_right _ _))).le⟩
  set μ := volume.restrict (Ioi (0 : ℝ))
  set F' : ℂ → ℝ → ℂ := fun x t => deriv (fun v => Kint w v t) x
  have hR : 0 < ε / 4 := by positivity
  have hcl : ∀ x ∈ ball z (ε / 2), closedBall x (ε / 4) ⊆ ball z ε := by
    intro x hx v hv
    rw [mem_ball] at hx ⊢; rw [mem_closedBall] at hv
    calc dist v z ≤ dist v x + dist x z := dist_triangle _ _ _
      _ < ε := by linarith
  have hdiff : ∀ t : ℝ, 0 < t → ∀ x ∈ ball z (ε / 2),
      HasDerivAt (fun v => Kint w v t) (F' x t) x := fun t _ x hx =>
    (Kint_differentiableAt w (hball x (hcl x hx (mem_closedBall_self hR.le))).1 t).hasDerivAt
  have hbd : ∀ t : ℝ, 0 < t → ∀ x ∈ ball z (ε / 2), ‖F' x t‖ ≤ B * bK w.re t / (ε / 4) := by
    intro t ht x hx
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR
    · apply DifferentiableOn.diffContOnCl
      rw [closure_ball x hR.ne']
      intro v hv
      exact (Kint_differentiableAt w (hball v (hcl x hx hv)).1 t).differentiableWithinAt
    · intro v hv
      have hv' := hball v (hcl x hx (sphere_subset_closedBall hv))
      have hb0 : 0 ≤ bK w.re t := by unfold bK; positivity
      exact le_trans (norm_Kint_le w hv'.1 ht) (mul_le_mul_of_nonneg_right hv'.2 hb0)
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
  have hF'meas : AEStronglyMeasurable (F' z) μ := by
    apply aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n t => (h n)⁻¹ • (Kint w (z + h n) t - Kint w z t))
    · intro n
      exact (((measurable_Kint w _).sub (measurable_Kint w _)).const_smul (h n)⁻¹).aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine Filter.Eventually.of_forall fun t ht => ?_
      have hd := hdiff t ht z (mem_ball_self (by positivity))
      exact (hasDerivAt_iff_tendsto_slope_zero.1 hd).comp hhlim
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := Kint w) (x₀ := z)
    (bound := fun t => B * bK w.re t / (ε / 4)) (F' := F')
    (ball_mem_nhds z (by positivity : 0 < ε / 2))
    (Filter.Eventually.of_forall fun v => (measurable_Kint w v).aestronglyMeasurable)
    (Kint_integrable h0 h2 hz) hF'meas
    (by rw [ae_restrict_iff' measurableSet_Ioi]
        exact Filter.Eventually.of_forall fun t ht => hbd t ht)
    (((bK_integrable h0 h2).const_mul B).div_const _)
    (by rw [ae_restrict_iff' measurableSet_Ioi]
        exact Filter.Eventually.of_forall fun t ht => hdiff t ht)
  exact hmain.2.differentiableAt

theorem Kfun_differentiableOn {w : ℂ} (h0 : 0 < w.re) (h2 : w.re < 2) :
    DifferentiableOn ℂ (Kfun w) slitPlane :=
  fun _ hz => (Kfun_differentiableAt h0 h2 hz).differentiableWithinAt

end

end HT.R.ZP7

#print axioms HT.R.ZP7.Kfun_differentiableOn
