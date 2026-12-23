import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# HTW3: a Hardy-class uniqueness lemma (hand write-up 7.B, steps (2)-(5))

`hardy_uniqueness`: if `h` is holomorphic in the open unit disc, the circle means of `‖h‖^p` are bounded for some
`p > 0` (radii in `[1/2, 1)`), and `h` has radial limit `0` at almost every angle, then `h = 0` in the disc.
Proof: Jensen's formula (lower bound for the mean of `log ‖h‖`), dominated convergence, `log x ≤ x/c + log c - 1`.
No Hardy-space theory, no Fatou theorem.
-/

namespace HT.W

open Complex Metric Filter Topology MeasureTheory MeromorphicOn

/-- Jensen: the circle means of `log ‖h‖` are bounded below on radii in `[1/2, 1)`. -/
theorem jensen_lower {h : ℂ → ℂ} (hh : AnalyticOnNhd ℂ h (ball 0 1)) {z0 : ℂ}
    (hz0 : z0 ∈ ball (0 : ℂ) 1) (hne : h z0 ≠ 0) :
    ∃ B : ℝ, ∀ r : ℝ, 1 / 2 ≤ r → r < 1 → -B ≤ Real.circleAverage (fun z => Real.log ‖h z‖) 0 r := by
  have han0 : AnalyticAt ℂ h 0 := hh 0 (by simp)
  have h0 : meromorphicOrderAt h 0 ≠ ⊤ := by
    intro htop
    rw [meromorphicOrderAt_eq_top_iff] at htop
    rcases han0.eventually_eq_zero_or_eventually_ne_zero with h1 | h1
    · exact hne (hh.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball 0 1).isPreconnected
        (by simp) h1 hz0)
    · obtain ⟨z, hz1, hz2⟩ := (htop.and h1).exists
      exact hz2 hz1
  have hν : 0 ≤ (meromorphicOrderAt h 0).untop₀ := by
    have := han0.meromorphicOrderAt_nonneg
    exact WithTop.untop₀_nonneg.2 this
  refine ⟨-(((meromorphicOrderAt h 0).untop₀ : ℝ) * Real.log (1 / 2) +
    Real.log ‖meromorphicTrailingCoeffAt h 0‖), fun r hr1 hr2 => ?_⟩
  have hr0 : 0 < r := by linarith
  have hsub : closedBall (0 : ℂ) |r| ⊆ ball 0 1 :=
    closedBall_subset_ball (by rw [abs_of_pos hr0]; exact hr2)
  have han : AnalyticOnNhd ℂ h (closedBall 0 |r|) := hh.mono hsub
  rw [han.meromorphicOn.circleAverage_log_norm hr0.ne']
  have h1 : 0 ≤ ∑ᶠ u, (divisor h (closedBall 0 |r|) u : ℝ) * Real.log (r * ‖0 - u‖⁻¹) := by
    refine finsum_nonneg fun u => ?_
    by_cases hu : u ∈ closedBall (0 : ℂ) |r|
    · have hd : (0 : ℤ) ≤ divisor h (closedBall 0 |r|) u := han.divisor_nonneg u
      refine mul_nonneg (by exact_mod_cast hd) ?_
      by_cases hu0 : u = 0
      · simp [hu0]
      · apply Real.log_nonneg
        have hur : ‖u‖ ≤ r := by simpa [abs_of_pos hr0] using hu
        rw [zero_sub, norm_neg, ← div_eq_mul_inv, le_div_iff₀ (norm_pos_iff.2 hu0)]
        linarith
    · simp [hu]
  have h2 : (divisor h (closedBall 0 |r|) 0 : ℤ) = (meromorphicOrderAt h 0).untop₀ :=
    divisor_apply han.meromorphicOn (by simp)
  have h3 : ((meromorphicOrderAt h 0).untop₀ : ℝ) * Real.log (1 / 2) ≤
      ((meromorphicOrderAt h 0).untop₀ : ℝ) * Real.log r :=
    mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hr1) (by exact_mod_cast hν)
  rw [h2]
  linarith

/-- From `log x ≤ x/c + log c - 1`: the mean of `log ‖h‖` is controlled by the mean of `‖h‖^p`. -/
theorem ca_log_le {h : ℂ → ℂ} (hh : AnalyticOnNhd ℂ h (ball 0 1)) {z0 : ℂ}
    (hz0 : z0 ∈ ball (0 : ℂ) 1) (hne : h z0 ≠ 0) {p c r : ℝ} (hp : 0 < p) (hc : 0 < c)
    (hr0 : 0 < r) (hr1 : r < 1) :
    Real.circleAverage (fun z => Real.log ‖h z‖) 0 r ≤
      p⁻¹ * (Real.circleAverage (fun z => ‖h z‖ ^ p) 0 r / c + Real.log c - 1) := by
  have hsub : sphere (0 : ℂ) |r| ⊆ ball 0 1 :=
    sphere_subset_closedBall.trans (closedBall_subset_ball (by rw [abs_of_pos hr0]; exact hr1))
  set g : ℂ → ℝ := fun z => p⁻¹ / c * ‖h z‖ ^ p + p⁻¹ * (Real.log c - 1) with hg
  set f₂ : ℂ → ℝ := fun z => if h z = 0 then g z else Real.log ‖h z‖ with hf₂
  have hcont : Continuous fun θ : ℝ => ‖h (circleMap 0 r θ)‖ ^ p := by
    refine Continuous.rpow_const ?_ (fun _ => Or.inr hp.le)
    refine (hh.continuousOn.comp_continuous (continuous_circleMap 0 r) fun θ => hsub ?_).norm
    simp
  have hcod : (fun z => Real.log ‖h z‖) =ᶠ[codiscreteWithin (sphere (0 : ℂ) |r|)] f₂ := by
    have h1 := hh.preimage_zero_mem_codiscreteWithin hne hz0
      ⟨⟨0, by simp⟩, (convex_ball 0 1).isPreconnected⟩
    filter_upwards [codiscreteWithin_mono hsub h1] with z hz
    have : h z ≠ 0 := by simpa using hz
    simp [hf₂, this]
  have hint1 : CircleIntegrable (fun z => Real.log ‖h z‖) 0 r :=
    (hh.mono hsub).meromorphicOn.circleIntegrable_log_norm
  have hint2 : CircleIntegrable f₂ 0 r := hint1.congr_codiscreteWithin hcod
  have hgc : Continuous fun θ : ℝ => g (circleMap 0 r θ) :=
    (continuous_const.mul hcont).add continuous_const
  have hint3 : CircleIntegrable g 0 r := hgc.intervalIntegrable _ _
  rw [Real.circleAverage_congr_codiscreteWithin hcod hr0.ne']
  have hle : Real.circleAverage f₂ 0 r ≤ Real.circleAverage g 0 r := by
    refine Real.circleAverage_mono hint2 hint3 fun z _ => ?_
    by_cases hz : h z = 0
    · simp [hf₂, hz]
    · have hpos : 0 < ‖h z‖ ^ p := Real.rpow_pos_of_pos (norm_pos_iff.2 hz) p
      have h1 := Real.log_le_sub_one_of_pos (div_pos hpos hc)
      rw [Real.log_div hpos.ne' hc.ne', Real.log_rpow (norm_pos_iff.2 hz)] at h1
      have h2 : Real.log ‖h z‖ = p⁻¹ * (p * Real.log ‖h z‖) := by field_simp
      simp only [hf₂, hz, if_false, hg]
      have e : p⁻¹ / c * ‖h z‖ ^ p + p⁻¹ * (Real.log c - 1) =
          p⁻¹ * (‖h z‖ ^ p / c + Real.log c - 1) := by ring
      rw [h2, e]
      exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hp.le)
  refine hle.trans (le_of_eq ?_)
  simp only [Real.circleAverage_def, hg, smul_eq_mul]
  have e1 : IntervalIntegrable (fun θ : ℝ => p⁻¹ / c * ‖h (circleMap 0 r θ)‖ ^ p) volume 0
      (2 * Real.pi) := (continuous_const.mul hcont).intervalIntegrable _ _
  have e2 : IntervalIntegrable (fun _ : ℝ => p⁻¹ * (Real.log c - 1)) volume 0 (2 * Real.pi) :=
    continuous_const.intervalIntegrable _ _
  rw [intervalIntegral.integral_add e1 e2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const]
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  simp only [smul_eq_mul, sub_zero]
  field_simp
  ring

/-- The means of `‖h‖^p` tend to `0` along radii `→ 1` when those of `‖h‖^(2p)` are bounded and the radial
limits vanish almost everywhere. -/
theorem ca_tendsto_zero {h : ℂ → ℂ} (hc : ContinuousOn h (ball 0 1)) {p M : ℝ} (hp : 0 < p)
    (hM : ∀ r : ℝ, 1 / 2 ≤ r → r < 1 → Real.circleAverage (fun z => ‖h z‖ ^ (2 * p)) 0 r ≤ M)
    (hlim : ∀ᵐ θ : ℝ, Tendsto (fun r : ℝ => h (circleMap 0 r θ)) (𝓝[<] 1) (𝓝 0))
    (rs : ℕ → ℝ) (hrs1 : ∀ i, 1 / 2 ≤ rs i ∧ rs i < 1) (hrs : Tendsto rs atTop (𝓝 1)) :
    Tendsto (fun i => Real.circleAverage (fun z => ‖h z‖ ^ p) 0 (rs i)) atTop (𝓝 0) := by
  have hcont : ∀ (i : ℕ) (s : ℝ), 0 ≤ s → Continuous fun θ : ℝ => ‖h (circleMap 0 (rs i) θ)‖ ^ s := by
    intro i s hs
    refine Continuous.rpow_const ?_ (fun _ => Or.inr hs)
    refine (hc.comp_continuous (continuous_circleMap 0 (rs i)) fun θ => ?_).norm
    have h1 := (hrs1 i).1
    have h2 := (hrs1 i).2
    simp only [mem_ball, dist_zero_right, circleMap_zero, norm_mul, Complex.norm_real,
      Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs]
    rw [abs_of_pos (by linarith)]
    exact h2
  have hnn : ∀ i, 0 ≤ Real.circleAverage (fun z => ‖h z‖ ^ p) 0 (rs i) := fun i =>
    Real.circleAverage_nonneg_of_nonneg (fun z _ => Real.rpow_nonneg (norm_nonneg _) _)
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun i => lt_of_lt_of_le ha (hnn i),
    fun a ha => ?_⟩
  set M' := max M 0 with hM'
  set l : ℝ := 2 * (M' + 1) / a with hl
  have hl0 : 0 < l := by have : 0 ≤ M' := le_max_right _ _; positivity
  -- dominated convergence for the truncated functions
  have hdct : Tendsto (fun i => ∫ θ in (0 : ℝ)..2 * Real.pi, min (‖h (circleMap 0 (rs i) θ)‖ ^ p) l)
      atTop (𝓝 (∫ _ in (0 : ℝ)..2 * Real.pi, (0 : ℝ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
      (fun _ => l) ?_ ?_ (continuous_const.intervalIntegrable _ _) ?_
    · exact Eventually.of_forall fun i =>
        ((hcont i p hp.le).min continuous_const).aestronglyMeasurable
    · refine Eventually.of_forall fun i => Eventually.of_forall fun θ _ => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (Real.rpow_nonneg (norm_nonneg _) _) hl0.le)]
      exact min_le_right _ _
    · filter_upwards [hlim] with θ hθ _
      have h1 : Tendsto rs atTop (𝓝[<] 1) :=
        tendsto_nhdsWithin_iff.2 ⟨hrs, Eventually.of_forall fun i => (hrs1 i).2⟩
      have h2 : Tendsto (fun i => ‖h (circleMap 0 (rs i) θ)‖) atTop (𝓝 0) := by
        simpa using (hθ.comp h1).norm
      have h3 : Tendsto (fun i => ‖h (circleMap 0 (rs i) θ)‖ ^ p) atTop (𝓝 0) := by
        have := h2.rpow_const (p := p) (Or.inr hp.le)
        rwa [Real.zero_rpow hp.ne'] at this
      have h4 := h3.min (tendsto_const_nhds (x := l))
      rwa [min_eq_left hl0.le] at h4
  rw [intervalIntegral.integral_zero] at hdct
  have hev : ∀ᶠ i in atTop, ∫ θ in (0 : ℝ)..2 * Real.pi, min (‖h (circleMap 0 (rs i) θ)‖ ^ p) l <
      a / 2 * (2 * Real.pi) := (tendsto_order.1 hdct).2 _ (by positivity)
  filter_upwards [hev] with i hi
  have hsq : ∀ θ : ℝ, ‖h (circleMap 0 (rs i) θ)‖ ^ (2 * p) = (‖h (circleMap 0 (rs i) θ)‖ ^ p) ^ 2 := by
    intro θ
    rw [mul_comm, Real.rpow_mul (norm_nonneg _), Real.rpow_two]
  have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖h (circleMap 0 (rs i) θ)‖ ^ p ≤
      min (‖h (circleMap 0 (rs i) θ)‖ ^ p) l + l⁻¹ * ‖h (circleMap 0 (rs i) θ)‖ ^ (2 * p) := by
    intro θ _
    rw [hsq]
    set x := ‖h (circleMap 0 (rs i) θ)‖ ^ p
    have hx : 0 ≤ x := Real.rpow_nonneg (norm_nonneg _) _
    rcases le_total x l with hxl | hxl
    · rw [min_eq_left hxl]
      have : 0 ≤ l⁻¹ * x ^ 2 := by positivity
      linarith
    · rw [min_eq_right hxl]
      have h1 : x ≤ l⁻¹ * x ^ 2 := by
        rw [inv_mul_eq_div, le_div_iff₀ hl0]
        nlinarith
      linarith
  have i1 : IntervalIntegrable (fun θ : ℝ => min (‖h (circleMap 0 (rs i) θ)‖ ^ p) l) volume 0
      (2 * Real.pi) := ((hcont i p hp.le).min continuous_const).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun θ : ℝ => l⁻¹ * ‖h (circleMap 0 (rs i) θ)‖ ^ (2 * p)) volume 0
      (2 * Real.pi) := (continuous_const.mul (hcont i (2 * p) (by positivity))).intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on hpi.le
    ((hcont i p hp.le).intervalIntegrable _ _) (i1.add i2) hpt
  rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul] at hmono
  have hMi := hM (rs i) (hrs1 i).1 (hrs1 i).2
  simp only [Real.circleAverage_def, smul_eq_mul] at hMi ⊢
  have hM2 : ∫ θ in (0 : ℝ)..2 * Real.pi, ‖h (circleMap 0 (rs i) θ)‖ ^ (2 * p) ≤ M' * (2 * Real.pi) := by
    rw [inv_mul_le_iff₀ hpi] at hMi
    have : M ≤ M' := le_max_left _ _
    nlinarith
  have hM3 : l⁻¹ * (M' * (2 * Real.pi)) < a / 2 * (2 * Real.pi) := by
    have h0 : 0 ≤ M' := le_max_right _ _
    have : l⁻¹ * M' < a / 2 := by
      rw [hl, inv_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    nlinarith
  rw [inv_mul_lt_iff₀ hpi]
  have := mul_le_mul_of_nonneg_left hM2 (inv_nonneg.2 hl0.le)
  nlinarith

/-- **Hardy-class uniqueness.** `h` holomorphic in the unit disc, bounded circle means of `‖h‖^p` on radii in
`[1/2, 1)`, radial limit `0` at almost every angle: then `h = 0` in the disc. -/
theorem hardy_uniqueness {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {p M : ℝ} (hp : 0 < p)
    (hM : ∀ r : ℝ, 1 / 2 ≤ r → r < 1 → Real.circleAverage (fun z => ‖h z‖ ^ p) 0 r ≤ M)
    (hlim : ∀ᵐ θ : ℝ, Tendsto (fun r : ℝ => h (circleMap 0 r θ)) (𝓝[<] 1) (𝓝 0)) :
    ∀ z ∈ ball (0 : ℂ) 1, h z = 0 := by
  have han : AnalyticOnNhd ℂ h (ball 0 1) := hh.analyticOnNhd isOpen_ball
  intro z0 hz0
  by_contra hne
  obtain ⟨B, hB⟩ := jensen_lower han hz0 hne
  set rs : ℕ → ℝ := fun i => 1 - 1 / ((i : ℝ) + 1) / 2 with hrs
  have hrs1 : ∀ i, 1 / 2 ≤ rs i ∧ rs i < 1 := by
    intro i
    have h1 : (0 : ℝ) < 1 / ((i : ℝ) + 1) := by positivity
    have h2 : 1 / ((i : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith
    constructor <;> simp only [hrs] <;> linarith
  have hrs2 : Tendsto rs atTop (𝓝 1) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2
    have h2 := this.const_sub 1
    simp only [zero_div, sub_zero] at h2
    exact h2
  have hM' : ∀ r : ℝ, 1 / 2 ≤ r → r < 1 →
      Real.circleAverage (fun z => ‖h z‖ ^ (2 * (p / 2))) 0 r ≤ M := by
    intro r h1 h2
    have : 2 * (p / 2) = p := by ring
    rw [this]
    exact hM r h1 h2
  have hA := ca_tendsto_zero hh.continuousOn (half_pos hp) hM' hlim rs hrs1 hrs2
  set c : ℝ := Real.exp (-(|B| + 1) * (p / 2)) with hc
  have hc0 : 0 < c := Real.exp_pos _
  obtain ⟨i, hi⟩ := ((tendsto_order.1 hA).2 c hc0).exists
  have h1 := ca_log_le han hz0 hne (half_pos hp) hc0 (by linarith [(hrs1 i).1]) (hrs1 i).2
  have h2 := hB (rs i) (hrs1 i).1 (hrs1 i).2
  have h3 : Real.circleAverage (fun z => ‖h z‖ ^ (p / 2)) 0 (rs i) / c ≤ 1 := by
    rw [div_le_one hc0]
    exact hi.le
  have h4 : (p / 2)⁻¹ * Real.log c = -(|B| + 1) := by
    rw [hc, Real.log_exp]
    field_simp
  have h5 : (p / 2)⁻¹ * (Real.circleAverage (fun z => ‖h z‖ ^ (p / 2)) 0 (rs i) / c + Real.log c - 1) ≤
      (p / 2)⁻¹ * Real.log c :=
    mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 (half_pos hp).le)
  have := le_abs_self B
  have := neg_abs_le B
  linarith

end HT.W

#print axioms HT.W.hardy_uniqueness
