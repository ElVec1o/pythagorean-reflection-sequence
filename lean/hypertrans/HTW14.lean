import HTW2
import HTW3
import HTW12
import HTW13

/-!
# HTW14: Theorem W

For `0 < ‖a‖ < 1` and every `D = κ + 1 ≥ 1` the power series `∑_{k≥1} aᵏ qᵏ/(1-qᵏ)^D` satisfies no algebraic
differential equation over `ℂ[q]` (`theoremW`).  `theoremW_D1`, `theoremW_D2` spell out the cases `D = 1, 2` of the
hand write-up with explicit coefficients.

Proof: by `ht_of_sep` it is enough that `P(f) = 0` (variables `≤ n`) implies `(∂P/∂Yₙ)(f) = 0`.  The function
`h = (∂P/∂Yₙ)(f)` is analytic in the disc, has bounded Hardy means (`hardy_bound`), and tends to `0` along almost
every radius (`sep_boundary`, `radial_tendsto`, `ae_good`); so `h = 0` (`hardy_uniqueness`).
-/

namespace HT.W

open PowerSeries Filter Topology Metric MeasureTheory

theorem theoremW (κ : ℕ) : StatementW κ := by
  intro a ha0 ha
  refine ht_of_sep _ fun n P hvars hP0 => ?_
  have hPB := PB_serW κ ha.le
  have hPq : ∀ q : ℂ, ‖q‖ < 1 → MvPolynomial.eval₂ (Polynomial.evalRingHom q)
      (fun j => ev q ((PowerSeries.derivative ℂ)^[j] (serW κ a))) P = 0 := by
    intro q hq
    rw [← ev_evalD hPB hq, hP0]
    simp [ev]
  obtain ⟨S, hS⟩ : ∃ S, S = MvPolynomial.pderiv n P := ⟨_, rfl⟩
  rw [← hS]
  have hh : DifferentiableOn ℂ (fun z => ev z (evalD (serW κ a) S)) (ball 0 1) :=
    differentiableOn_ev (hPB.evalD S)
  obtain ⟨p, M, hp, hM⟩ := hardy_bound κ ha S
  have hlim : ∀ᵐ θ : ℝ, Tendsto (fun r : ℝ => ev (circleMap 0 r θ) (evalD (serW κ a) S))
      (𝓝[<] 1) (𝓝 0) := by
    filter_upwards [ae_good] with θ hθ
    obtain ⟨w, hw⟩ : ∃ w : ℂ, w = Complex.exp (θ * Complex.I) := ⟨_, rfl⟩
    rw [← hw] at hθ
    have hw1 : ‖w‖ = 1 := hθ.1
    have hq : Tendsto (fun x : ℝ => (x : ℂ) * w) (𝓝[<] 1) (𝓝 w) := by
      have h1 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[<] 1) (𝓝 ((1 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
      simpa using h1.mul_const w
    have ht := tendsto_eval₂ S hq
      (y := fun x j => ev ((x : ℂ) * w) ((PowerSeries.derivative ℂ)^[j] (serW κ a)))
      (y0 := fun j => phi κ a j w) (fun j => radial_tendsto κ j ha hθ)
    have hsb := sep_boundary κ n ha0 ha hθ P hvars hPq
    rw [← hS] at hsb
    rw [hsb] at ht
    refine ht.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
    have hxn : ‖(x : ℂ) * w‖ < 1 := by
      rw [norm_mul, hw1, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx.1]
      exact hx.2
    rw [circleMap_zero, ← hw, ev_evalD hPB hxn]
  have h0 := hardy_uniqueness hh hp (fun r hr hr1 => hM r (by linarith) hr1) hlim
  exact eq_zero_of_ev (hPB.evalD S) fun q hq => h0 q (mem_ball_zero_iff.2 hq)

/-- **Theorem W, `D = 1`.**  `∑_{n≥1} (∑_{d ∣ n} a^d) qⁿ = ∑_{k≥1} aᵏ qᵏ/(1-qᵏ)` is differentially
transcendental over `ℂ[q]` for `0 < ‖a‖ < 1`. -/
theorem theoremW_D1 (a : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1) :
    HyperT (PowerSeries.mk fun n : ℕ => ∑ d ∈ n.divisors, a ^ d) := by
  have h := theoremW 0 a ha0 ha
  have e : serW 0 a = PowerSeries.mk fun n : ℕ => ∑ d ∈ n.divisors, a ^ d := by
    unfold serW
    congr 1
    funext n
    exact coefW_zero a n
  rwa [e] at h

/-- **Theorem W, `D = 2`.**  `∑_{n≥1} (∑_{d ∣ n} (n/d) a^d) qⁿ = ∑_{k≥1} aᵏ qᵏ/(1-qᵏ)²` is differentially
transcendental over `ℂ[q]` for `0 < ‖a‖ < 1`. -/
theorem theoremW_D2 (a : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1) :
    HyperT (PowerSeries.mk fun n : ℕ => ∑ d ∈ n.divisors, ((n / d : ℕ) : ℂ) * a ^ d) := by
  have h := theoremW 1 a ha0 ha
  have e : serW 1 a = PowerSeries.mk fun n : ℕ => ∑ d ∈ n.divisors, ((n / d : ℕ) : ℂ) * a ^ d := by
    unfold serW
    congr 1
    funext n
    exact coefW_one a n
  rwa [e] at h

end HT.W

#print axioms HT.W.theoremW
#print axioms HT.W.theoremW_D1
#print axioms HT.W.theoremW_D2
