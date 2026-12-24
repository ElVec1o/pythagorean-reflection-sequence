import HTR8
import ZP8f

/-!
# ZP9: from the imaginary axis to the upper half-plane

The period relation `g(τ) = Nexp τ + τ⁻¹ g(-1/τ)` (`g = ev (eT ·) divSeries`) on any open segment
`{y I : a < y < b}`, `0 < a < b`, of the positive imaginary axis extends to the whole upper half-plane by the
identity theorem: both sides are holomorphic on the connected open set `{0 < im}`.

* `HT.R.ZP9.period_of_interval`: the extension (hypothesis on an interval only).
* `HT.R.ZP9.divisorPeriod_of_interval`, `HT.R.ZP9.divisorPeriod_of_imag`: packaging with `N_holo_bounds`.
* `HT.R.ZP9.divisorSum_ht_of_imag`: `HyperT divSeries` from the imaginary-axis relation.
-/

namespace HT.R.ZP9

open Complex Filter Topology Set Metric HT.W HT.R HT.R.ZP8

noncomputable section

/-- The upper half-plane as a set. -/
def UH : Set ℂ := {τ | 0 < τ.im}

theorem isOpen_UH : IsOpen UH := isOpen_lt continuous_const Complex.continuous_im

theorem inv_mem_UH {τ : ℂ} (h : τ ∈ UH) : -1 / τ ∈ UH := by
  have h0 : τ ≠ 0 := fun e => by simp [UH, e] at h
  show 0 < (-1 / τ).im
  rw [neg_div, Complex.neg_im, Complex.div_im]
  simp only [Complex.one_re, Complex.one_im, zero_mul, one_mul, zero_div, zero_sub, neg_neg]
  exact div_pos h (Complex.normSq_pos.2 h0)

theorem UH_sub_slit : UH ⊆ slitPlane := fun _ h =>
  Complex.mem_slitPlane_iff.2 (Or.inr (ne_of_gt h))

theorem g_diff : DifferentiableOn ℂ (fun τ => ev (eT τ) divSeries) UH := by
  intro τ hτ
  have hb : eT τ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (norm_eT_lt_one hτ)
  have hH : DifferentiableAt ℂ Hdiv (eT τ) :=
    (Hdiv_analytic (eT τ) hb).differentiableAt
  exact (hH.comp τ (differentiable_eT τ)).differentiableWithinAt

theorem rhs_diff :
    DifferentiableOn ℂ (fun τ => Nexp τ + τ⁻¹ * ev (eT (-1 / τ)) divSeries) UH := by
  intro τ hτ
  have h0 : τ ≠ 0 := fun e => by simp [UH, e] at hτ
  have hN : DifferentiableAt ℂ Nexp τ :=
    Nexp_differentiableOn.differentiableAt (isOpen_slitPlane.mem_nhds (UH_sub_slit hτ))
  have hm : DifferentiableAt ℂ (fun τ : ℂ => -1 / τ) τ :=
    (differentiableAt_const _).div differentiableAt_id h0
  have hg : DifferentiableAt ℂ (fun τ => ev (eT τ) divSeries) (-1 / τ) :=
    g_diff.differentiableAt (isOpen_UH.mem_nhds (inv_mem_UH hτ))
  exact (hN.add ((differentiableAt_inv h0).mul (hg.comp τ hm))).differentiableWithinAt

/-- **Identity-theorem step.** The relation on an open segment of the imaginary axis gives it on all of `H`. -/
theorem period_of_interval {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (h : ∀ y : ℝ, a < y → y < b →
      ev (eT ((y : ℂ) * I)) divSeries = Nexp ((y : ℂ) * I) +
        ((y : ℂ) * I)⁻¹ * ev (eT (-1 / ((y : ℂ) * I))) divSeries) :
    ∀ τ : ℂ, 0 < τ.im → ev (eT τ) divSeries = Nexp τ + τ⁻¹ * ev (eT (-1 / τ)) divSeries := by
  set c : ℝ := (a + b) / 2
  have hc : c ∈ Ioo a b := ⟨by simp only [c]; linarith, by simp only [c]; linarith⟩
  have hcpos : 0 < c := ha.trans hc.1
  have hpre : IsPreconnected UH := (convex_halfSpace_im_gt 0).isPreconnected
  have h0 : (c : ℂ) * I ∈ UH := by simp [UH, hcpos]
  have hfa := g_diff.analyticOnNhd isOpen_UH
  have hga := rhs_diff.analyticOnNhd isOpen_UH
  let f : ℝ → ℂ := fun t => ((c + t : ℝ) : ℂ) * I
  have hf : Tendsto f (𝓝[≠] 0) (𝓝[≠] ((c : ℂ) * I)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous f := by fun_prop
      have := hcont.tendsto 0
      simp only [f, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      intro e
      simp only [f, mem_singleton_iff] at e
      have := congrArg Complex.im e
      simp at this
      exact ht this
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), c + t ∈ Ioo a b := by
    apply eventually_nhdsWithin_of_eventually_nhds
    have hcont : Continuous fun t : ℝ => c + t := by fun_prop
    have := hcont.tendsto 0
    simp only [add_zero] at this
    exact this (Ioo_mem_nhds hc.1 hc.2)
  have hfreq : ∃ᶠ z in 𝓝[≠] ((c : ℂ) * I),
      ev (eT z) divSeries = Nexp z + z⁻¹ * ev (eT (-1 / z)) divSeries :=
    hf.frequently (hev.mono fun t ht => h (c + t) ht.1 ht.2).frequently
  intro τ hτ
  exact hfa.eqOn_of_preconnected_of_frequently_eq hga hpre h0 hfreq hτ

theorem divisorPeriod_of_interval {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (h : ∀ y : ℝ, a < y → y < b →
      ev (eT ((y : ℂ) * I)) divSeries = Nexp ((y : ℂ) * I) +
        ((y : ℂ) * I)⁻¹ * ev (eT (-1 / ((y : ℂ) * I))) divSeries) : DivisorPeriod :=
  ⟨Nexp, N_holo_bounds.1, N_holo_bounds.2, period_of_interval ha hab h⟩

theorem divisorPeriod_of_imag
    (h : ∀ y : ℝ, 0 < y →
      ev (eT ((y : ℂ) * I)) divSeries = Nexp ((y : ℂ) * I) +
        ((y : ℂ) * I)⁻¹ * ev (eT (-1 / ((y : ℂ) * I))) divSeries) : DivisorPeriod :=
  divisorPeriod_of_interval one_pos one_lt_two fun y hy _ => h y (one_pos.trans hy)

theorem divisorSum_ht_of_interval {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (h : ∀ y : ℝ, a < y → y < b →
      ev (eT ((y : ℂ) * I)) divSeries = Nexp ((y : ℂ) * I) +
        ((y : ℂ) * I)⁻¹ * ev (eT (-1 / ((y : ℂ) * I))) divSeries) : HyperT divSeries :=
  divisorSum_ht_of_period (divisorPeriod_of_interval ha hab h)

theorem divisorSum_ht_of_imag
    (h : ∀ y : ℝ, 0 < y →
      ev (eT ((y : ℂ) * I)) divSeries = Nexp ((y : ℂ) * I) +
        ((y : ℂ) * I)⁻¹ * ev (eT (-1 / ((y : ℂ) * I))) divSeries) : HyperT divSeries :=
  divisorSum_ht_of_period (divisorPeriod_of_imag h)

end

end HT.R.ZP9

#print axioms HT.R.ZP9.divisorPeriod_of_imag
#print axioms HT.R.ZP9.divisorSum_ht_of_imag
#print axioms HT.R.ZP9.divisorSum_ht_of_interval
