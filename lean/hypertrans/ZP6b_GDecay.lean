import ZP1_Gvert
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# ZP6b: exponential decay of `Γ` on `Re w = 3/2`

* `norm_Gamma_32`: `‖Γ(3/2 + it)‖ ≤ 3 (1+|t|) e^{-π|t|/2}` (from ZP1 `Gamma_half_normSq` and `Γ(s+1) = sΓ(s)`).
* `decay_le`: `(1+|t|) e^{-δ|t|} ≤ K_δ/(1+t²)`, hence `integrable_decay`.
-/

namespace HT.R.ZP6

open Complex Real Set MeasureTheory

noncomputable section

theorem cosh_ge (u : ℝ) : Real.exp |u| / 2 ≤ Real.cosh u := by
  rw [← Real.cosh_abs, Real.cosh_eq]
  have := Real.exp_pos (-|u|)
  linarith

theorem norm_Gamma_half_le (t : ℝ) :
    ‖Complex.Gamma (1/2 + t * I)‖ ≤ 3 * Real.exp (-(π / 2) * |t|) := by
  have h := HT.R.ZP.Gamma_half_normSq t
  have hc := cosh_ge (π * t)
  have hpi := Real.pi_pos
  have habs : |π * t| = π * |t| := by rw [abs_mul, abs_of_pos hpi]
  rw [habs] at hc
  have he : Real.exp (-(π / 2) * |t|) ^ 2 * Real.exp (π * |t|) = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hep := Real.exp_pos (π * |t|)
  have hcpos : 0 < Real.cosh (π * t) := Real.cosh_pos _
  have hsq : ‖Complex.Gamma (1/2 + t * I)‖ ^ 2 ≤ (3 * Real.exp (-(π / 2) * |t|)) ^ 2 := by
    rw [h, div_le_iff₀ hcpos]
    have : π ≤ 9 * Real.exp (-(π / 2) * |t|) ^ 2 * (Real.exp (π * |t|) / 2) := by
      have : 9 * Real.exp (-(π / 2) * |t|) ^ 2 * (Real.exp (π * |t|) / 2) = 9 / 2 := by
        rw [show 9 * Real.exp (-(π / 2) * |t|) ^ 2 * (Real.exp (π * |t|) / 2) =
          9 / 2 * (Real.exp (-(π / 2) * |t|) ^ 2 * Real.exp (π * |t|)) by ring, he]; ring
      rw [this]; linarith [Real.pi_le_four]
    calc π ≤ 9 * Real.exp (-(π / 2) * |t|) ^ 2 * (Real.exp (π * |t|) / 2) := this
      _ ≤ 9 * Real.exp (-(π / 2) * |t|) ^ 2 * Real.cosh (π * t) := by gcongr
      _ = (3 * Real.exp (-(π / 2) * |t|)) ^ 2 * Real.cosh (π * t) := by ring
  have h3 : 0 ≤ 3 * Real.exp (-(π / 2) * |t|) := by positivity
  nlinarith [norm_nonneg (Complex.Gamma (1/2 + t * I))]

theorem norm_Gamma_32 (t : ℝ) :
    ‖Complex.Gamma (((3/2 : ℝ) : ℂ) + t * I)‖ ≤ 3 * (1 + |t|) * Real.exp (-(π / 2) * |t|) := by
  have hne : (1/2 + t * I : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have e : ((3/2 : ℝ) : ℂ) + t * I = (1/2 + t * I) + 1 := by push_cast; ring
  rw [e, Complex.Gamma_add_one _ hne, norm_mul]
  have h1 : ‖(1/2 + t * I : ℂ)‖ ≤ 1 + |t| := by
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have h2 := norm_Gamma_half_le t
  calc ‖(1/2 + t * I : ℂ)‖ * ‖Complex.Gamma (1/2 + t * I)‖
      ≤ (1 + |t|) * (3 * Real.exp (-(π / 2) * |t|)) := by gcongr
    _ = _ := by ring

theorem decay_le {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    (1 + |t|) * Real.exp (-δ * |t|) ≤ 3 * (1 + 6 / δ ^ 3) * (1 + t ^ 2)⁻¹ := by
  set a := |t|
  have ha : 0 ≤ a := abs_nonneg t
  have hsq : t ^ 2 = a ^ 2 := (sq_abs t).symm
  have hE := Real.pow_div_factorial_le_exp (δ * a) (mul_nonneg hδ.le ha) 3
  norm_num [Nat.factorial] at hE
  have hE1 : 1 ≤ Real.exp (δ * a) := Real.one_le_exp (by positivity)
  have hpoly : (1 + a) * (1 + a ^ 2) ≤ 3 * (1 + a ^ 3) := by
    nlinarith [sq_nonneg (a - 1), mul_nonneg ha (sq_nonneg (a - 1))]
  have ha3 : a ^ 3 ≤ 6 / δ ^ 3 * Real.exp (δ * a) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have : (δ * a) ^ 3 = δ ^ 3 * a ^ 3 := by ring
    nlinarith
  have hK : (1 + a) * (1 + a ^ 2) ≤ 3 * (1 + 6 / δ ^ 3) * Real.exp (δ * a) := by
    have : 0 ≤ 6 / δ ^ 3 := by positivity
    nlinarith
  rw [hsq, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have hex : Real.exp (-δ * a) * Real.exp (δ * a) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hpos := Real.exp_pos (-δ * a)
  calc (1 + a) * Real.exp (-δ * a) * (1 + a ^ 2) = Real.exp (-δ * a) * ((1 + a) * (1 + a ^ 2)) := by ring
    _ ≤ Real.exp (-δ * a) * (3 * (1 + 6 / δ ^ 3) * Real.exp (δ * a)) := by gcongr
    _ = 3 * (1 + 6 / δ ^ 3) * (Real.exp (-δ * a) * Real.exp (δ * a)) := by ring
    _ = _ := by rw [hex, mul_one]

theorem integrable_decay {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun t : ℝ => (1 + |t|) * Real.exp (-δ * |t|)) := by
  refine (integrable_inv_one_add_sq.const_mul (3 * (1 + 6 / δ ^ 3))).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact decay_le hδ t

end

end HT.R.ZP6

#print axioms HT.R.ZP6.norm_Gamma_32
#print axioms HT.R.ZP6.integrable_decay
