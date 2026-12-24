import ZP8e
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# ZP8f: the explicit `N` is holomorphic on the slit plane with polynomial derivative bounds

`Nexp z = 1/4 + (log 2π + Log z − iπ/2 − γ)/(2πi z) + (2i/π) ∫₀^∞ G(s/√z) s/(1+z s²) ds`.

* `Nexp_differentiableOn`: holomorphic on `slitPlane`.
* `norm_Nexp_sector_le`: `‖N w‖ ≤ C₀/‖w‖²` on the sector `Re w ≥ -‖w‖/2`, `0 < ‖w‖ ≤ 2`.
* `HT.R.ZP8.N_holo_bounds`: the first two conjuncts of `DivisorPeriod` (HTR8) for `Nexp`, via the Cauchy estimate
  on the disc of radius `‖τ‖/4` around `τ` (which lies in the sector).
-/

namespace HT.R.ZP8

open Complex Real Filter Topology Set Metric MeasureTheory

noncomputable section

/-- The explicit `N`. -/
def Nexp (z : ℂ) : ℂ :=
  1 / 4 + ((Real.log (2 * π) : ℂ) + Complex.log z - I * π / 2 - (Real.eulerMascheroniConstant : ℂ))
      / (2 * π * I * z)
    + (2 * I / π) * ∫ s in Ioi (0 : ℝ), Gfun ((s : ℂ) / z ^ (1 / 2 : ℂ)) * ((s : ℂ) / (1 + z * (s : ℂ) ^ 2))

/-- The logarithmic numerator. -/
def Lnum (z : ℂ) : ℂ :=
  (Real.log (2 * π) : ℂ) + Complex.log z - I * π / 2 - (Real.eulerMascheroniConstant : ℂ)

theorem Nexp_eq : Nexp = fun z => 1 / 4 + Lnum z / (2 * π * I * z) + (2 * I / π) * Ifun z := by
  funext z; rfl

theorem Nexp_differentiableOn : DifferentiableOn ℂ Nexp slitPlane := by
  rw [Nexp_eq]
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have hL : DifferentiableAt ℂ Lnum z := by
    unfold Lnum
    exact (((differentiableAt_const _).add (Complex.differentiableAt_log hz)).sub
      (differentiableAt_const _)).sub (differentiableAt_const _)
  have hD : DifferentiableAt ℂ (fun z : ℂ => 2 * π * I * z) z := by fun_prop
  have hD0 : (2 * π * I * z : ℂ) ≠ 0 := by
    have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    simp [this, hz0, Complex.I_ne_zero]
  exact ((differentiableAt_const _).add (hL.div hD hD0)).add
    ((differentiableAt_const _).mul (Ifun_differentiableAt hz))

theorem abs_log_le {r : ℝ} (hr : 0 < r) (h2 : r ≤ 2) : |Real.log r| ≤ 2 / r := by
  rw [abs_le]
  have h1 := Real.log_le_sub_one_of_pos hr
  have h3 := Real.log_le_sub_one_of_pos (inv_pos.2 hr)
  rw [Real.log_inv] at h3
  have h4 : 1 ≤ 2 / r := by rw [le_div_iff₀ hr]; linarith
  have h5 : r⁻¹ ≤ 2 / r := by rw [div_eq_mul_inv]; nlinarith [inv_pos.2 hr]
  constructor <;> linarith

theorem norm_log_le' {w : ℂ} : ‖Complex.log w‖ ≤ |Real.log ‖w‖| + π := by
  have := Complex.norm_le_abs_re_add_abs_im (Complex.log w)
  rw [Complex.log_re, Complex.log_im] at this
  linarith [Complex.abs_arg_le_pi w]

theorem norm_Nexp_sector_le : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ w : ℂ, w ≠ 0 → -‖w‖ / 2 ≤ w.re → ‖w‖ ≤ 2 →
    ‖Nexp w‖ ≤ C₀ / ‖w‖ ^ 2 := by
  set J := ∫ s in Ioi (0 : ℝ), bfun s
  have hJ : 0 ≤ J := setIntegral_nonneg measurableSet_Ioi fun s _ => bfun_nonneg s
  set K1 := |Real.log (2 * π)| + π + π / 2 + |Real.eulerMascheroniConstant|
  have hK1 : 0 ≤ K1 := by positivity
  have hK1def : K1 = |Real.log (2 * π)| + π + π / 2 + |Real.eulerMascheroniConstant| := rfl
  refine ⟨1 + (2 * K1 + 2) + 48 * J, by positivity, fun w hw0 hs h2 => ?_⟩
  set r := ‖w‖
  have hr : 0 < r := norm_pos_iff.2 hw0
  have hpi := Real.two_le_pi
  -- the log term
  have hLn : ‖Lnum w‖ ≤ K1 + 2 / r := by
    unfold Lnum
    have e1 : ‖((Real.log (2 * π) : ℝ) : ℂ)‖ = |Real.log (2 * π)| := Complex.norm_real _
    have e2 : ‖I * (π : ℂ) / 2‖ = π / 2 := by
      rw [norm_div, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, one_mul]; norm_num
    have e3 : ‖((Real.eulerMascheroniConstant : ℝ) : ℂ)‖ = |Real.eulerMascheroniConstant| :=
      Complex.norm_real _
    have hlog : ‖Complex.log w‖ ≤ 2 / r + π := by
      have := norm_log_le' (w := w); have := abs_log_le hr h2; linarith
    calc _ ≤ ‖(Real.log (2 * π) : ℂ) + Complex.log w - I * π / 2‖ + ‖((Real.eulerMascheroniConstant : ℝ) : ℂ)‖ :=
          norm_sub_le _ _
      _ ≤ ‖(Real.log (2 * π) : ℂ) + Complex.log w‖ + ‖I * (π : ℂ) / 2‖ + ‖((Real.eulerMascheroniConstant : ℝ) : ℂ)‖ := by
          gcongr; exact norm_sub_le _ _
      _ ≤ ‖((Real.log (2 * π) : ℝ) : ℂ)‖ + ‖Complex.log w‖ + ‖I * (π : ℂ) / 2‖ + ‖((Real.eulerMascheroniConstant : ℝ) : ℂ)‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ K1 + 2 / r := by rw [e1, e2, e3, hK1def]; linarith
  have hden : ‖(2 * π * I * w : ℂ)‖ = 2 * π * r := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]; norm_num; rfl
  have t1 : ‖(1 / 4 : ℂ)‖ ≤ 1 / r ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; norm_num; nlinarith
  have t2 : ‖Lnum w / (2 * π * I * w)‖ ≤ (2 * K1 + 2) / r ^ 2 := by
    rw [norm_div, hden]
    calc ‖Lnum w‖ / (2 * π * r) ≤ (K1 + 2 / r) / (2 * π * r) := by gcongr
      _ = (K1 * r + 2) / (2 * π * r ^ 2) := by field_simp
      _ ≤ (2 * K1 + 2) / r ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : K1 * r ≤ 2 * K1 := by nlinarith
          have h : K1 * r + 2 ≤ (2 * K1 + 2) * (2 * π) := by nlinarith [mul_le_mul_of_nonneg_left hpi hK1]
          have := mul_le_mul_of_nonneg_right h (sq_nonneg r)
          nlinarith
  have t3 : ‖(2 * I / π) * Ifun w‖ ≤ 48 * J / r ^ 2 := by
    rw [norm_mul]
    have hc : ‖(2 * I / (π : ℂ))‖ = 2 / π := by
      rw [norm_div, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]; norm_num
    rw [hc]
    have hI := norm_Ifun_sector_le hw0 hs h2
    calc 2 / π * ‖Ifun w‖ ≤ 1 * (24 * J / r) := by
          apply mul_le_mul _ hI (norm_nonneg _) zero_le_one
          rw [div_le_one Real.pi_pos]; linarith
      _ ≤ 48 * J / r ^ 2 := by
          rw [one_mul, div_le_div_iff₀ hr (by positivity)]
          nlinarith [mul_nonneg hJ hr.le]
  rw [Nexp_eq]
  calc ‖1 / 4 + Lnum w / (2 * π * I * w) + 2 * I / π * Ifun w‖
      ≤ ‖(1 / 4 : ℂ)‖ + ‖Lnum w / (2 * π * I * w)‖ + ‖2 * I / π * Ifun w‖ := norm_add₃_le
    _ ≤ 1 / r ^ 2 + (2 * K1 + 2) / r ^ 2 + 48 * J / r ^ 2 := by linarith
    _ = _ := by ring

end

end HT.R.ZP8

open Complex Metric in
/-- **ZP8.** The explicit `N` satisfies the first two conjuncts of `DivisorPeriod` (HTR8). -/
theorem HT.R.ZP8.N_holo_bounds :
    DifferentiableOn ℂ HT.R.ZP8.Nexp Complex.slitPlane ∧
      ∀ i : ℕ, ∃ C K : ℝ, ∀ τ : ℂ, τ ≠ 0 → ‖τ‖ ≤ 1 → 0 ≤ τ.re →
        ‖iteratedDeriv i HT.R.ZP8.Nexp τ‖ ≤ C * ‖τ‖ ^ (-K) := by
  refine ⟨HT.R.ZP8.Nexp_differentiableOn, fun i => ?_⟩
  obtain ⟨C₀, hC₀, hN⟩ := HT.R.ZP8.norm_Nexp_sector_le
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
  have hdc : DiffContOnCl ℂ HT.R.ZP8.Nexp (ball τ R) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball τ hR.ne']
    exact HT.R.ZP8.Nexp_differentiableOn.mono fun x hx => by
      obtain ⟨a, b, -, -⟩ := hcl x hx; exact HT.R.ZP8.sector_mem a b
  have hsph : ∀ w ∈ sphere τ R, ‖HT.R.ZP8.Nexp w‖ ≤ C₀ / (3 * ‖τ‖ / 4) ^ 2 := by
    intro w hw
    obtain ⟨a, b, c, d⟩ := hcl w (sphere_subset_closedBall hw)
    refine le_trans (hN w a b c) ?_
    apply div_le_div_of_nonneg_left hC₀ (by positivity)
    exact pow_le_pow_left₀ (by positivity) d 2
  have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le i hR hdc hsph
  refine le_trans hc (le_of_eq ?_)
  rw [Real.rpow_neg ht.le, Real.rpow_natCast]
  simp only [R, div_pow]
  field_simp
  ring

#print axioms HT.R.ZP8.N_holo_bounds
