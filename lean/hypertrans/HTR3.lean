import HTW3
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage

/-!
# HTR3: a uniqueness lemma at a cusp of a disc

`cusp_jensen`: let `D` be the open disc of radius `ρ` centred at `r + ρ` (`r` real), so that `r` is a boundary point
of `D`.  If `B` is holomorphic on `D` and `‖B τ‖ ≤ C ‖(τ-r)⁻¹‖^K exp(-β |Im (τ-r)⁻¹|)` on `D` with `β > 0`, then
`B = 0` on `D`.

Proof.  After the change of variable `τ = r + ρ(1+u)`, Jensen's formula (`jensen_lower`) bounds the circle means of
`log ‖B‖` from below on the circles `‖u‖ = s`, `1/2 ≤ s < 1`.  On the other hand the mean of `log ‖1+u‖` is
`≥ log s`, and the mean of `|Im (1+u)⁻¹|` is at least `(2π)⁻¹ ∫₀^π s sin θ/(1+2s cos θ+s²) dθ
= (2π)⁻¹ log((1+s)/(1-s))`, which tends to `∞` as `s → 1`.  So the means of `log ‖B‖` tend to `-∞`.
No boundary values and no Hardy spaces are used.
-/

namespace HT.R

open Complex Filter Topology Metric MeasureTheory Set Real

noncomputable section

/-- `∫₀^π s sin θ/(1+2s cos θ+s²) dθ = log(1+s) - log(1-s)` for `0 ≤ s < 1`. -/
theorem integral_sin_div {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ∫ θ in (0 : ℝ)..π, s * Real.sin θ / (1 + 2 * s * Real.cos θ + s ^ 2) =
      Real.log (1 + s) - Real.log (1 - s) := by
  have hpos : ∀ θ : ℝ, 0 < 1 + 2 * s * Real.cos θ + s ^ 2 := by
    intro θ
    have h1 := Real.neg_one_le_cos θ
    nlinarith
  have hd : ∀ θ ∈ uIcc (0 : ℝ) π, HasDerivAt (fun θ => -(1 / 2) * Real.log (1 + 2 * s * Real.cos θ + s ^ 2))
      (s * Real.sin θ / (1 + 2 * s * Real.cos θ + s ^ 2)) θ := by
    intro θ _
    have h1 : HasDerivAt (fun θ => 1 + 2 * s * Real.cos θ + s ^ 2) (2 * s * -Real.sin θ) θ := by
      have := ((Real.hasDerivAt_cos θ).const_mul (2 * s)).const_add 1
      simpa using this.add_const (s ^ 2)
    have h2 := (h1.log (hpos θ).ne').const_mul (-(1 / 2))
    convert h2 using 1
    field_simp
  have hc : Continuous fun θ : ℝ => s * Real.sin θ / (1 + 2 * s * Real.cos θ + s ^ 2) :=
    (continuous_const.mul Real.continuous_sin).div
      ((continuous_const.add (continuous_const.mul Real.continuous_cos)).add continuous_const)
      fun θ => (hpos θ).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  simp only [Real.cos_pi, Real.cos_zero]
  have e1 : 1 + 2 * s * -1 + s ^ 2 = (1 - s) ^ 2 := by ring
  have e2 : 1 + 2 * s * 1 + s ^ 2 = (1 + s) ^ 2 := by ring
  rw [e1, e2, Real.log_pow, Real.log_pow]
  push_cast
  ring

/-- On the circle `‖u‖ = s < 1`, the mean of `|Im (1+u)⁻¹|` is at least `(2π)⁻¹ (log(1+s) - log(1-s))`. -/
theorem ca_abs_im_inv_ge {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    (2 * π)⁻¹ * (Real.log (1 + s) - Real.log (1 - s)) ≤
      Real.circleAverage (fun u => |((u - (-1))⁻¹).im|) 0 s := by
  have hne : ∀ θ : ℝ, circleMap 0 s θ - (-1) ≠ 0 := by
    intro θ h
    have h1 : ‖circleMap 0 s θ‖ = 1 := by
      have : circleMap 0 s θ = -1 := by linear_combination h
      rw [this]; simp
    rw [norm_circleMap_zero, abs_of_nonneg hs0] at h1
    linarith
  have hcont : Continuous fun θ : ℝ => |((circleMap 0 s θ - (-1))⁻¹).im| :=
    (Complex.continuous_im.comp (((continuous_circleMap 0 s).sub continuous_const).inv₀ hne)).abs
  have hpt : ∀ θ ∈ Icc (0 : ℝ) π, |((circleMap 0 s θ - (-1))⁻¹).im| =
      s * Real.sin θ / (1 + 2 * s * Real.cos θ + s ^ 2) := by
    intro θ hθ
    have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
    have hre : (circleMap 0 s θ - (-1)).re = 1 + s * Real.cos θ := by
      simp [circleMap, Complex.exp_ofReal_mul_I_re]; ring
    have him : (circleMap 0 s θ - (-1)).im = s * Real.sin θ := by
      simp [circleMap, Complex.exp_ofReal_mul_I_im]
    have hns : Complex.normSq (circleMap 0 s θ - (-1)) = 1 + 2 * s * Real.cos θ + s ^ 2 := by
      rw [Complex.normSq_apply, hre, him]
      have := Real.sin_sq_add_cos_sq θ
      nlinarith
    have hpos : 0 < 1 + 2 * s * Real.cos θ + s ^ 2 := by
      have h1 := Real.neg_one_le_cos θ
      nlinarith
    rw [Complex.inv_im, him, hns, neg_div, abs_neg, abs_of_nonneg (by positivity)]
  rw [Real.circleAverage_def, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc Real.log (1 + s) - Real.log (1 - s)
      = ∫ θ in (0 : ℝ)..π, s * Real.sin θ / (1 + 2 * s * Real.cos θ + s ^ 2) :=
        (integral_sin_div hs0 hs1).symm
    _ = ∫ θ in (0 : ℝ)..π, |((circleMap 0 s θ - (-1))⁻¹).im| := by
        refine intervalIntegral.integral_congr fun θ hθ => ?_
        rw [uIcc_of_le Real.pi_pos.le] at hθ
        exact (hpt θ hθ).symm
    _ ≤ ∫ θ in (0 : ℝ)..2 * π, |((circleMap 0 s θ - (-1))⁻¹).im| := by
        refine intervalIntegral.integral_mono_interval le_rfl Real.pi_pos.le (by linarith [Real.pi_pos])
          (Eventually.of_forall fun θ => abs_nonneg _) (hcont.intervalIntegrable _ _)

/-- **Uniqueness at a cusp.** -/
theorem cusp_jensen {r ρ C β : ℝ} {K : ℕ} (hρ : 0 < ρ) (hβ : 0 < β) {B : ℂ → ℂ}
    (hB : DifferentiableOn ℂ B (ball ((r : ℂ) + ρ) ρ))
    (hbd : ∀ τ ∈ ball ((r : ℂ) + ρ) ρ,
      ‖B τ‖ ≤ C * ‖(τ - r)⁻¹‖ ^ K * Real.exp (-(β * |((τ - r)⁻¹).im|))) :
    ∀ τ ∈ ball ((r : ℂ) + ρ) ρ, B τ = 0 := by
  set c : ℂ := (r : ℂ) + ρ with hc
  set b : ℂ → ℂ := fun u => B (c + ρ * u) with hb
  have hmaps : ∀ u ∈ ball (0 : ℂ) 1, c + ρ * u ∈ ball c ρ := by
    intro u hu
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hρ]
    rw [mem_ball_zero_iff] at hu
    nlinarith
  have hbd' : DifferentiableOn ℂ b (ball 0 1) :=
    hB.comp ((differentiable_const c).add (differentiable_const _ |>.mul differentiable_id)).differentiableOn
      hmaps
  have han : AnalyticOnNhd ℂ b (ball 0 1) := hbd'.analyticOnNhd isOpen_ball
  intro τ1 hτ1
  by_contra hne
  set u1 : ℂ := (τ1 - c) / ρ with hu1
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  have hu1b : u1 ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hu1, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ,
      div_lt_one hρ, ← dist_eq_norm]
    exact hτ1
  have hbu1 : b u1 ≠ 0 := by
    simp only [hb, hu1]
    rwa [mul_div_cancel₀ _ hρc, add_sub_cancel]
  obtain ⟨L, hL⟩ := HT.W.jensen_lower han hu1b hbu1
  -- the comparison function on the circles
  set C' : ℝ := max C 1 with hC'
  have hC'pos : 0 < C' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set A : ℝ := Real.log C' - K * Real.log ρ with hA
  set Φ : ℂ → ℝ := fun u => A - K * Real.log ‖u - (-1)‖ - β / ρ * |((u - (-1))⁻¹).im| with hΦ
  have hupper : ∀ s : ℝ, 1 / 2 ≤ s → s < 1 →
      Real.circleAverage (fun z => Real.log ‖b z‖) 0 s ≤
        A + K * Real.log 2 - β / ρ * ((2 * π)⁻¹ * (Real.log (1 + s) - Real.log (1 - s))) := by
    intro s hs1 hs2
    have hs0 : 0 < s := by linarith
    have hsph : sphere (0 : ℂ) |s| ⊆ ball 0 1 :=
      sphere_subset_closedBall.trans (closedBall_subset_ball (by rw [abs_of_pos hs0]; exact hs2))
    have hne1 : ∀ u ∈ sphere (0 : ℂ) s, u - (-1) ≠ 0 := by
      intro u hu h
      have : u = -1 := by linear_combination h
      rw [this, mem_sphere_zero_iff_norm] at hu
      simp at hu
      linarith
    -- pointwise bound where `b ≠ 0`
    have hpt : ∀ u ∈ sphere (0 : ℂ) s, b u ≠ 0 → Real.log ‖b u‖ ≤ Φ u := by
      intro u hu hbu
      have hu' : u ∈ ball (0 : ℂ) 1 := hsph (by rwa [abs_of_pos hs0])
      have hτ := hmaps u hu'
      have e1 : c + ρ * u - r = ρ * (u - (-1)) := by rw [hc]; ring
      have h1 := hbd _ hτ
      rw [e1] at h1
      have hn1 := hne1 u hu
      have e2 : ‖((ρ : ℂ) * (u - (-1)))⁻¹‖ = ρ⁻¹ * ‖u - (-1)‖⁻¹ := by
        rw [mul_inv, norm_mul, norm_inv, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
      have e3 : (((ρ : ℂ) * (u - (-1)))⁻¹).im = ρ⁻¹ * ((u - (-1))⁻¹).im := by
        rw [mul_inv, ← Complex.ofReal_inv, Complex.im_ofReal_mul]
      rw [e2, e3] at h1
      have hnpos : 0 < ‖u - (-1)‖ := norm_pos_iff.2 hn1
      have hbpos : 0 < ‖b u‖ := norm_pos_iff.2 hbu
      have h2 : ‖b u‖ ≤ C' * (ρ⁻¹ * ‖u - (-1)‖⁻¹) ^ K *
          Real.exp (-(β * |ρ⁻¹ * ((u - (-1))⁻¹).im|)) := by
        refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (by positivity)) (Real.exp_pos _).le)
      have h3 := Real.log_le_log hbpos h2
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul hC'pos.ne' (by positivity),
        Real.log_exp, Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_inv,
        Real.log_inv, abs_mul, abs_of_pos (inv_pos.2 hρ)] at h3
      simp only [hΦ, hA]
      have : β * (ρ⁻¹ * |((u - (-1))⁻¹).im|) = β / ρ * |((u - (-1))⁻¹).im| := by ring
      rw [this] at h3
      linarith
    -- integrability
    have hc1 : ContinuousOn (fun u : ℂ => Real.log ‖u - (-1)‖) (sphere (0 : ℂ) s) :=
      ((continuous_id.sub continuous_const).norm.continuousOn).log fun u hu =>
          norm_ne_zero_iff.2 (hne1 u hu)
    have hc2 : ContinuousOn (fun u : ℂ => |((u - (-1))⁻¹).im|) (sphere (0 : ℂ) s) :=
      (Complex.continuous_im.comp_continuousOn
          ((continuous_id.sub continuous_const).continuousOn.inv₀ hne1)).abs
    have hcontΦ : ContinuousOn Φ (sphere (0 : ℂ) s) :=
      (continuousOn_const.sub (continuousOn_const.mul hc1)).sub (continuousOn_const.mul hc2)
    have hΦi : CircleIntegrable Φ 0 s := hcontΦ.circleIntegrable hs0.le
    set f₂ : ℂ → ℝ := fun u => if b u = 0 then Φ u else Real.log ‖b u‖ with hf₂
    have hcod : (fun z => Real.log ‖b z‖) =ᶠ[codiscreteWithin (sphere (0 : ℂ) |s|)] f₂ := by
      have h1 := han.preimage_zero_mem_codiscreteWithin hbu1 hu1b
        ⟨⟨0, by simp⟩, (convex_ball 0 1).isPreconnected⟩
      filter_upwards [codiscreteWithin_mono hsph h1] with z hz
      have : b z ≠ 0 := by simpa using hz
      simp [hf₂, this]
    have hint1 : CircleIntegrable (fun z => Real.log ‖b z‖) 0 s :=
      (han.mono hsph).meromorphicOn.circleIntegrable_log_norm
    have hint2 : CircleIntegrable f₂ 0 s := hint1.congr_codiscreteWithin hcod
    rw [Real.circleAverage_congr_codiscreteWithin hcod hs0.ne']
    have hle : Real.circleAverage f₂ 0 s ≤ Real.circleAverage Φ 0 s :=
      Real.circleAverage_mono hint2 hΦi fun u hu => by
        by_cases h : b u = 0
        · simp [hf₂, h]
        · simp only [hf₂, h, if_false]
          exact hpt u (by rwa [abs_of_pos hs0] at hu) h
    refine hle.trans ?_
    -- the mean of the comparison function
    have i1 : CircleIntegrable (fun u : ℂ => A - K * Real.log ‖u - (-1)‖) 0 s :=
      (continuousOn_const.sub (continuousOn_const.mul hc1)).circleIntegrable hs0.le
    have i2 : CircleIntegrable (fun u : ℂ => β / ρ * |((u - (-1))⁻¹).im|) 0 s :=
      (continuousOn_const.mul hc2).circleIntegrable hs0.le
    have i3 : CircleIntegrable (fun u : ℂ => (K : ℝ) * Real.log ‖u - (-1)‖) 0 s :=
      (continuousOn_const.mul hc1).circleIntegrable hs0.le
    have hmean : Real.circleAverage Φ 0 s = A - K * Real.circleAverage (fun u => Real.log ‖u - (-1)‖) 0 s -
        β / ρ * Real.circleAverage (fun u => |((u - (-1))⁻¹).im|) 0 s := by
      simp only [hΦ]
      rw [Real.circleAverage_fun_sub i1 i2, Real.circleAverage_fun_sub (circleIntegrable_const A 0 s) i3,
        Real.circleAverage_const]
      have e1 := Real.circleAverage_fun_smul (c := (0 : ℂ)) (R := s) (a := (K : ℝ))
        (f := fun u => Real.log ‖u - (-1)‖)
      have e2 := Real.circleAverage_fun_smul (c := (0 : ℂ)) (R := s) (a := β / ρ)
        (f := fun u => |((u - (-1))⁻¹).im|)
      simp only [smul_eq_mul] at e1 e2
      rw [e1, e2]
    have hlog : Real.log s ≤ Real.circleAverage (fun u => Real.log ‖u - (-1)‖) 0 s := by
      rw [circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hs0.ne']
      linarith [Real.posLog_nonneg (x := s⁻¹ * ‖(0 : ℂ) - -1‖)]
    have hlog2 : -Real.log 2 ≤ Real.log s := by
      rw [← Real.log_inv]
      exact Real.log_le_log (by norm_num) (by linarith)
    have him := ca_abs_im_inv_ge hs0.le hs2
    have hβρ : 0 ≤ β / ρ := (div_pos hβ hρ).le
    have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    rw [hmean]
    nlinarith [mul_le_mul_of_nonneg_left him hβρ, mul_le_mul_of_nonneg_left (hlog2.trans hlog) hK]
  -- choose `s` close to `1`
  set X : ℝ := (2 * π) * ρ / β * (A + K * Real.log 2 + L) with hX
  set δ : ℝ := Real.exp (-(|X| + 1)) with hδ
  have hδ0 : 0 < δ := Real.exp_pos _
  have hδ1 : δ ≤ 1 / 2 := by
    have : δ ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith [abs_nonneg X])
    have h2 : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
      linarith
    linarith
  set s : ℝ := 1 - δ with hs
  have hs1 : 1 / 2 ≤ s := by linarith
  have hs2 : s < 1 := by linarith
  have h1 := hL s hs1 hs2
  have h2 := hupper s hs1 hs2
  have hlogδ : Real.log (1 - s) = -(|X| + 1) := by rw [hs, sub_sub_cancel, hδ, Real.log_exp]
  have hlog1s : 0 ≤ Real.log (1 + s) := Real.log_nonneg (by linarith)
  rw [hlogδ] at h2
  have hpi : 0 < 2 * π := by positivity
  have hkey : β / ρ * ((2 * π)⁻¹ * (Real.log (1 + s) - -(|X| + 1))) ≥
      β / ρ * ((2 * π)⁻¹ * (|X| + 1)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      (div_pos hβ hρ).le
  have hX' : β / ρ * ((2 * π)⁻¹ * X) = A + K * Real.log 2 + L := by
    rw [hX]
    field_simp
  have hXa : X ≤ |X| := le_abs_self X
  have : β / ρ * ((2 * π)⁻¹ * (|X| + 1)) > β / ρ * ((2 * π)⁻¹ * X) := by
    apply mul_lt_mul_of_pos_left _ (div_pos hβ hρ)
    apply mul_lt_mul_of_pos_left (by linarith) (by positivity)
  linarith

end

end HT.R

#print axioms HT.R.cusp_jensen
