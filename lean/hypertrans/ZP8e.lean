import ZP8c
import ZP8d
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Liouville

/-!
# ZP8e: `I(z) = ∫₀^∞ G(s/√z) s/(1+zs²) ds` is holomorphic on the slit plane

Differentiation under the integral sign (`hasDerivAt_integral_of_dominated_loc_of_deriv_le`).  The derivative of
the integrand is bounded by the Cauchy estimate from the sup bound `‖F(w,s)‖ ≤ A(w) b(s)` on a small disc, with
`A` continuous.  Measurability of the derivative comes from difference quotients.
-/

namespace HT.R.ZP8

open Complex Real Filter Topology Set Metric MeasureTheory

noncomputable section

/-- The integral part of `N`. -/
def Ifun (z : ℂ) : ℂ := ∫ s in Ioi (0 : ℝ), Fint z s

theorem bfun_integrable : IntegrableOn bfun (Ioi 0) := bfun_integrableOn

theorem bfun_nonneg (s : ℝ) : 0 ≤ bfun s := by unfold bfun; positivity

theorem Fint_aesm {w : ℂ} (hw : w ∈ slitPlane) :
    AEStronglyMeasurable (Fint w) (volume.restrict (Ioi 0)) :=
  (Fint_continuousOn hw).aestronglyMeasurable measurableSet_Ioi

theorem Fint_ae_le {w : ℂ} (hw : w ∈ slitPlane) :
    ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), ‖Fint w s‖ ≤ Afun w * bfun s := by
  rw [ae_restrict_iff' measurableSet_Ioi]
  exact Filter.Eventually.of_forall fun s hs => norm_Fint_le hw hs

theorem Fint_integrable {w : ℂ} (hw : w ∈ slitPlane) :
    Integrable (Fint w) (volume.restrict (Ioi 0)) :=
  (bfun_integrable.const_mul (Afun w)).mono' (Fint_aesm hw) (Fint_ae_le hw)

theorem Ifun_differentiableAt {z : ℂ} (hz : z ∈ slitPlane) : DifferentiableAt ℂ Ifun z := by
  obtain ⟨ε0, hε0, hb0⟩ := Metric.isOpen_iff.1 Complex.isOpen_slitPlane z hz
  have hA : ∀ᶠ w in 𝓝 z, Afun w < Afun z + 1 :=
    (Afun_continuousAt hz).eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨ε1, hε1, hb1⟩ := Metric.eventually_nhds_iff.1 hA
  set ε := min ε0 ε1
  have hε : 0 < ε := lt_min hε0 hε1
  set B := Afun z + 1
  have hball : ∀ w ∈ ball z ε, w ∈ slitPlane ∧ Afun w ≤ B := fun w hw =>
    ⟨hb0 (ball_subset_ball (min_le_left _ _) hw),
      (hb1 (lt_of_lt_of_le (mem_ball.1 hw) (min_le_right _ _))).le⟩
  set μ := volume.restrict (Ioi (0 : ℝ))
  set F' : ℂ → ℝ → ℂ := fun x t => deriv (fun w => Fint w t) x
  have hR : 0 < ε / 4 := by positivity
  -- closed discs of radius ε/4 around points of ball z (ε/2) stay in ball z ε
  have hcl : ∀ x ∈ ball z (ε / 2), closedBall x (ε / 4) ⊆ ball z ε := by
    intro x hx w hw
    rw [mem_ball] at hx ⊢; rw [mem_closedBall] at hw
    calc dist w z ≤ dist w x + dist x z := dist_triangle _ _ _
      _ < ε := by linarith
  have hdiff : ∀ t : ℝ, 0 < t → ∀ x ∈ ball z (ε / 2),
      HasDerivAt (fun w => Fint w t) (F' x t) x := fun t ht x hx =>
    (Fint_differentiableAt (hball x (hcl x hx (mem_closedBall_self hR.le))).1 ht).hasDerivAt
  have hbd : ∀ t : ℝ, 0 < t → ∀ x ∈ ball z (ε / 2), ‖F' x t‖ ≤ B * bfun t / (ε / 4) := by
    intro t ht x hx
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR
    · apply DifferentiableOn.diffContOnCl
      rw [closure_ball x hR.ne']
      intro w hw
      exact (Fint_differentiableAt (hball w (hcl x hx hw)).1 ht).differentiableWithinAt
    · intro w hw
      have hw' := hball w (hcl x hx (sphere_subset_closedBall hw))
      exact le_trans (norm_Fint_le hw'.1 ht) (mul_le_mul_of_nonneg_right hw'.2 (bfun_nonneg t))
  -- measurability of the derivative, by difference quotients
  set h : ℕ → ℂ := fun n => (((ε / 4) * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ)
  have hh0 : ∀ n, h n ≠ 0 := fun n => by
    simp only [h, ne_eq, Complex.ofReal_eq_zero]; positivity
  have hhmem : ∀ n, z + h n ∈ slitPlane := by
    intro n
    refine (hball _ ?_).1
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    nlinarith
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
      (f := fun n t => (h n)⁻¹ • (Fint (z + h n) t - Fint z t))
    · intro n
      exact ((Fint_aesm (hhmem n)).sub (Fint_aesm hz)).const_smul (h n)⁻¹
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine Filter.Eventually.of_forall fun t ht => ?_
      have hd := hdiff t ht z (mem_ball_self (by positivity))
      exact (hasDerivAt_iff_tendsto_slope_zero.1 hd).comp hhlim
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := Fint) (x₀ := z)
    (bound := fun t => B * bfun t / (ε / 4)) (F' := F')
    (ball_mem_nhds z (by positivity : 0 < ε / 2))
    (Filter.eventually_of_mem (Complex.isOpen_slitPlane.mem_nhds hz) fun w hw => Fint_aesm hw)
    (Fint_integrable hz) hF'meas
    (by rw [ae_restrict_iff' measurableSet_Ioi]
        exact Filter.Eventually.of_forall fun t ht => hbd t ht)
    ((bfun_integrable.const_mul B).div_const _)
    (by rw [ae_restrict_iff' measurableSet_Ioi]
        exact Filter.Eventually.of_forall fun t ht => hdiff t ht)
  exact hmain.2.differentiableAt

theorem Ifun_differentiableOn : DifferentiableOn ℂ Ifun slitPlane :=
  fun _ hz => (Ifun_differentiableAt hz).differentiableWithinAt

/-- Sup bound for `I` on the sector `Re w ≥ -‖w‖/2`, `0 < ‖w‖ ≤ 2`. -/
theorem norm_Ifun_sector_le {w : ℂ} (hw0 : w ≠ 0) (hs : -‖w‖ / 2 ≤ w.re) (h2 : ‖w‖ ≤ 2) :
    ‖Ifun w‖ ≤ 24 * (∫ s in Ioi (0 : ℝ), bfun s) / ‖w‖ := by
  have hw := sector_mem hw0 hs
  have hJ : 0 ≤ ∫ s in Ioi (0 : ℝ), bfun s := setIntegral_nonneg measurableSet_Ioi fun s _ => bfun_nonneg s
  calc ‖Ifun w‖ ≤ ∫ s in Ioi (0 : ℝ), Afun w * bfun s :=
        norm_integral_le_of_norm_le (bfun_integrable.const_mul _) (Fint_ae_le hw)
    _ = Afun w * ∫ s in Ioi (0 : ℝ), bfun s := integral_const_mul _ _
    _ ≤ 24 / ‖w‖ * ∫ s in Ioi (0 : ℝ), bfun s := mul_le_mul_of_nonneg_right (Afun_sector_le hw0 hs h2) hJ
    _ = _ := by ring

end

end HT.R.ZP8

#print axioms HT.R.ZP8.Ifun_differentiableOn
#print axioms HT.R.ZP8.norm_Ifun_sector_le
