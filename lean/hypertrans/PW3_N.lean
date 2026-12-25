import PW2_Cone
import Mathlib.Analysis.Complex.Liouville

/-!
# PW3: the explicit `N` of the product case

`Nlat c τ = -(1/(4π²)) (D/τ² + 2 S(τ))`, `D = ∑ c(k)/k²`.
* `Nlat_diff`: holomorphic on the slit plane;
* `Nlat_sector`: `‖N w‖ ≤ C₀/‖w‖²` on the sector;
* `Nlat_bounds`: polynomial bounds for all derivatives near `0` in `Re τ ≥ 0` (Cauchy estimate, as in ZP8f).
-/

namespace HT.R.PW

open Complex Filter Topology Metric HT.R.ZP8
open scoped Real

noncomputable section

variable {m : ℕ} [NeZero m] (c : ZMod m → ℂ)

/-- `D = ∑_{k≥1} c(k)/k²`. -/
def Dc : ℂ := ∑' k : ℕ, c ((k + 1 : ℕ) : ZMod m) / ((k + 1 : ℕ) : ℂ) ^ 2

/-- The explicit `N`. -/
def Nlat (τ : ℂ) : ℂ := -(1 / (4 * (π : ℂ) ^ 2)) * (Dc c / τ ^ 2 + 2 * Sfun c τ)

theorem Nlat_diff (hc : Function.Odd c) : DifferentiableOn ℂ (Nlat c) slitPlane := by
  intro τ hτ
  have h0 : τ ≠ 0 := slitPlane_ne_zero hτ
  have hS : DifferentiableAt ℂ (Sfun c) τ :=
    (Sfun_diff c hc).differentiableAt (isOpen_slitPlane.mem_nhds hτ)
  have h1 : DifferentiableAt ℂ (fun z : ℂ => Dc c / z ^ 2) τ :=
    (differentiableAt_const _).div (by fun_prop) (pow_ne_zero 2 h0)
  have h2 : DifferentiableAt ℂ (Nlat c) τ :=
    (h1.add (hS.const_mul 2)).const_mul (-(1 / (4 * (π : ℂ) ^ 2)))
  exact h2.differentiableWithinAt

theorem norm_A_le : ‖-(1 / (4 * (π : ℂ) ^ 2))‖ ≤ 1 := by
  have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
  have h : ‖4 * (π : ℂ) ^ 2‖ = 4 * π ^ 2 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, h4]
  rw [norm_neg, norm_div, norm_one, h, div_le_one (by positivity)]
  nlinarith [Real.two_le_pi]

theorem Nlat_sector (hc : Function.Odd c) : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ w : ℂ, w ≠ 0 → -‖w‖ / 2 ≤ w.re →
    ‖w‖ ≤ 2 → ‖Nlat c w‖ ≤ C₀ / ‖w‖ ^ 2 := by
  obtain ⟨C, hC, h⟩ := Sfun_sector c hc
  refine ⟨‖Dc c‖ + 2 * C, by positivity, fun w hw0 hs h2 => ?_⟩
  have h1 := h w hw0 hs h2
  have e2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  have hin : ‖Dc c / w ^ 2 + 2 * Sfun c w‖ ≤ (‖Dc c‖ + 2 * C) / ‖w‖ ^ 2 := by
    calc ‖Dc c / w ^ 2 + 2 * Sfun c w‖ ≤ ‖Dc c / w ^ 2‖ + ‖2 * Sfun c w‖ := norm_add_le _ _
      _ = ‖Dc c‖ / ‖w‖ ^ 2 + 2 * ‖Sfun c w‖ := by rw [norm_div, norm_pow, norm_mul, e2]
      _ ≤ ‖Dc c‖ / ‖w‖ ^ 2 + 2 * (C / ‖w‖ ^ 2) := by linarith
      _ = (‖Dc c‖ + 2 * C) / ‖w‖ ^ 2 := by ring
  unfold Nlat
  rw [norm_mul]
  calc _ ≤ 1 * ‖Dc c / w ^ 2 + 2 * Sfun c w‖ :=
        mul_le_mul_of_nonneg_right norm_A_le (norm_nonneg _)
    _ = ‖Dc c / w ^ 2 + 2 * Sfun c w‖ := one_mul _
    _ ≤ _ := hin

/-- The derivative bounds of (H1). -/
theorem Nlat_bounds (hc : Function.Odd c) : ∀ i : ℕ, ∃ C K : ℝ, ∀ τ : ℂ, τ ≠ 0 → ‖τ‖ ≤ 1 → 0 ≤ τ.re →
    ‖iteratedDeriv i (Nlat c) τ‖ ≤ C * ‖τ‖ ^ (-K) := by
  intro i
  obtain ⟨C₀, hC₀, hN⟩ := Nlat_sector c hc
  refine ⟨(i.factorial : ℝ) * (16 * C₀ / 9) * 4 ^ i, ((i + 2 : ℕ) : ℝ), fun τ hτ0 hτ1 hre => ?_⟩
  have ht : 0 < ‖τ‖ := norm_pos_iff.2 hτ0
  set R := ‖τ‖ / 4
  have hR : 0 < R := by positivity
  have hRdef : R = ‖τ‖ / 4 := rfl
  have hcl : ∀ w ∈ closedBall τ R, w ≠ 0 ∧ -‖w‖ / 2 ≤ w.re ∧ ‖w‖ ≤ 2 ∧ 3 * ‖τ‖ / 4 ≤ ‖w‖ := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm, hRdef] at hw
    have h1 : ‖τ‖ - ‖w - τ‖ ≤ ‖w‖ := by
      have := norm_sub_norm_le τ (τ - w); rw [sub_sub_cancel] at this
      rw [← norm_neg (w - τ), neg_sub]; linarith
    have h2 : ‖w‖ ≤ ‖τ‖ + ‖w - τ‖ := by
      have := norm_add_le τ (w - τ); rwa [add_sub_cancel] at this
    have h3 : |(w - τ).re| ≤ ‖w - τ‖ := Complex.abs_re_le_norm _
    rw [Complex.sub_re] at h3
    have h4 := (abs_le.1 h3).1
    have hw' : 3 * ‖τ‖ / 4 ≤ ‖w‖ := by linarith
    refine ⟨fun h => by rw [h, norm_zero] at hw'; linarith, by linarith, by linarith, hw'⟩
  have hdc : DiffContOnCl ℂ (Nlat c) (ball τ R) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball τ hR.ne']
    exact (Nlat_diff c hc).mono fun x hx => by
      obtain ⟨a, b, -, -⟩ := hcl x hx; exact sector_mem a b
  have hsph : ∀ w ∈ sphere τ R, ‖Nlat c w‖ ≤ C₀ / (3 * ‖τ‖ / 4) ^ 2 := by
    intro w hw
    obtain ⟨a, b, c', d⟩ := hcl w (sphere_subset_closedBall hw)
    refine le_trans (hN w a b c') ?_
    apply div_le_div_of_nonneg_left hC₀ (by positivity)
    exact pow_le_pow_left₀ (by positivity) d 2
  have hcau := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le i hR hdc hsph
  refine le_trans hcau (le_of_eq ?_)
  rw [Real.rpow_neg ht.le, Real.rpow_natCast]
  simp only [R, div_pow]
  field_simp
  ring

end

end HT.R.PW

#print axioms HT.R.PW.Nlat_diff
#print axioms HT.R.PW.Nlat_bounds
