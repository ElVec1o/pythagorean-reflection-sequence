import HTR7b
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# HTR8: milestone M2 reduced to the period relation of `∑ d(n) qⁿ`

`divSeries = ∑_{n ≥ 1} d(n) qⁿ` (`d(0) = 0` since `Nat.divisors 0 = ∅`).

Everything of Theorem A except hypothesis (H1) is discharged here for `κ = m = 1`, `H = h = g`:
`PB`, the analyticity and non-vanishing of `H`, and (H2), which follows from (H1) by reflection
(`Np τ = conj (N (-conj τ))`, real coefficients, PROOF_DRAFT §5 Step 6 with `c = 1`, `p = +1`).

The one remaining input is `DivisorPeriod`: a function `N`, holomorphic on `ℂ ∖ (-∞, 0]`, with polynomial bounds
on all derivatives near `0` in the closed right half-plane, such that `g(τ) = N(τ) + τ⁻¹ g(-1/τ)` on the
upper half-plane (Proposition 6 (5.1)-(5.2) at `m = 1`, `c = 1`, `a = b = 0`).

Main result: `divisorSum_ht_of_period : DivisorPeriod → HyperT divSeries`.
-/

namespace HT.R

open Complex Filter Topology Metric HT.W Set Real ComplexConjugate

noncomputable section

/-- `∑ d(n) qⁿ`. -/
def divSeries : PowerSeries ℂ := PowerSeries.mk fun n => ((n.divisors.card : ℕ) : ℂ)

theorem coeff_divSeries (n : ℕ) : PowerSeries.coeff n divSeries = ((n.divisors.card : ℕ) : ℂ) := by
  simp [divSeries]

theorem pb_divSeries : PB divSeries := ⟨1, 1, fun n => by
  rw [coeff_divSeries, Complex.norm_natCast, one_mul, pow_one]
  have : (n.divisors.card : ℝ) ≤ n := by exact_mod_cast Nat.card_divisors_le_self n
  linarith⟩

theorem ev_conj_divSeries (q : ℂ) : ev (conj q) divSeries = conj (ev q divSeries) := by
  simp only [ev, Complex.conj_tsum, map_mul, map_pow, coeff_divSeries, Complex.conj_natCast]

theorem conj_eT (τ : ℂ) : conj (eT τ) = eT (-conj τ) := by
  simp only [eT, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  congr 1
  ring

/-- `H(Y) = ∑ d(n) Yⁿ`. -/
def Hdiv : ℂ → ℂ := fun Y => ev Y divSeries

theorem Hdiv_analytic : AnalyticOnNhd ℂ Hdiv (ball 0 1) :=
  (differentiableOn_ev pb_divSeries).analyticOnNhd isOpen_ball

theorem Hdiv_zero : Hdiv 0 = 0 := by
  simp [Hdiv, ev_zero_arg, coeff_divSeries]

theorem Hdiv_ne : ∃ Y ∈ ball (0 : ℂ) 1, Hdiv Y ≠ 0 := by
  by_contra h
  push Not at h
  have h0 := eq_zero_of_ev pb_divSeries fun q hq => h q (mem_ball_zero_iff.2 hq)
  have h1 := coeff_divSeries 1
  rw [h0] at h1
  simp at h1

theorem slash_div (τ : ℂ) : slash 1 1 Hdiv τ = τ⁻¹ * ev (eT (-1 / τ)) divSeries := by
  simp [slash, Hdiv]

/-- The remaining analytic input of M2: the period relation of `∑ d(n) qⁿ` with the bounds of (H1). -/
def DivisorPeriod : Prop :=
  ∃ N : ℂ → ℂ, DifferentiableOn ℂ N Complex.slitPlane ∧
    (∀ i, ∃ C K : ℝ, ∀ τ, τ ≠ 0 → ‖τ‖ ≤ 1 → 0 ≤ τ.re → ‖iteratedDeriv i N τ‖ ≤ C * ‖τ‖ ^ (-K)) ∧
    ∀ τ, 0 < τ.im → ev (eT τ) divSeries = N τ + τ⁻¹ * ev (eT (-1 / τ)) divSeries

theorem neg_conj_mem_slit {τ : ℂ} (h : -τ ∈ Complex.slitPlane) : -conj τ ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff] at h ⊢
  simp only [Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im] at h ⊢
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (by simpa using h)

/-- (H2) from (H1) by reflection. -/
theorem refl_diff {N : ℂ → ℂ} (hN : DifferentiableOn ℂ N Complex.slitPlane) :
    DifferentiableOn ℂ (fun τ => conj (N (-conj τ))) {τ | -τ ∈ Complex.slitPlane} := by
  intro τ hτ
  have hs := neg_conj_mem_slit hτ
  have hNa : DifferentiableAt ℂ N (-conj τ) :=
    hN.differentiableAt (Complex.isOpen_slitPlane.mem_nhds hs)
  have hM : DifferentiableAt ℂ (fun z => N (-z)) (conj τ) := hNa.comp _ differentiable_neg.differentiableAt
  have := differentiableAt_conj_conj_iff.2 hM
  exact this.differentiableWithinAt

theorem refl_eq {N : ℂ → ℂ}
    (hgN : ∀ τ, 0 < τ.im → ev (eT τ) divSeries = N τ + τ⁻¹ * ev (eT (-1 / τ)) divSeries)
    {τ : ℂ} (hτ : 0 < τ.im) :
    conj (N (-conj τ)) = ev (eT τ) divSeries + τ⁻¹ * ev (eT (-1 / τ)) divSeries := by
  set σ := -conj τ with hσ
  have hσi : 0 < σ.im := by simp [hσ, hτ]
  have hcs : conj σ = -τ := by simp [hσ]
  have e := hgN σ hσi
  have hN : N σ = ev (eT σ) divSeries - σ⁻¹ * ev (eT (-1 / σ)) divSeries := by rw [e]; ring
  have e1 : conj (ev (eT σ) divSeries) = ev (eT τ) divSeries := by
    rw [← ev_conj_divSeries, conj_eT, hcs, neg_neg]
  have e2 : conj (ev (eT (-1 / σ)) divSeries) = ev (eT (-1 / τ)) divSeries := by
    rw [← ev_conj_divSeries, conj_eT]
    congr 2
    rw [map_div₀, map_neg, map_one, hcs]
    ring
  rw [hN, map_sub, map_mul, map_inv₀, e1, e2, hcs, inv_neg]
  ring

/-- **M2 modulo the period relation**: if `DivisorPeriod` holds, `∑ d(n) qⁿ` is differentially transcendental. -/
theorem divisorSum_ht_of_period (h : DivisorPeriod) : HyperT divSeries := by
  obtain ⟨N, hN, hNb, hgN⟩ := h
  refine theoremA pb_divSeries le_rfl le_rfl Hdiv_analytic Hdiv_zero Hdiv_ne hN hNb (refl_diff hN)
    (fun τ hτ => by rw [slash_div]; exact hgN τ hτ) (fun τ hτ => ?_)
  rw [slash_div]
  exact refl_eq hgN hτ

end

end HT.R

#print axioms HT.R.divisorSum_ht_of_period
