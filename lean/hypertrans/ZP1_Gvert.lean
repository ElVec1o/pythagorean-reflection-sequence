import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# ZP1: the Gamma function on vertical lines

* `norm_Gamma_le_Gamma_re`: `‖Γ s‖ ≤ Γ(Re s)` for `Re s > 0`.
* `norm_sin_le_exp`: `‖sin z‖ ≤ exp |Im z|`.
* `Gamma_half_normSq`: `Γ(1/2+iu) Γ(1/2-iu) = π / cosh(πu)`, i.e. `|Γ(1/2+iu)|² = π/cosh(πu)`.
* `norm_Gamma_mul_cos`: on `Re w = 3/2`, `‖Γ(w) cos(πw/2)‖ = √(π/2) ‖w - 1‖` (exact).
* `norm_inv_Gamma_le`: `‖1/Γ(w)‖ ≤ K exp(π |Im w|)` for `-1/4 ≤ Re w ≤ 3/4`.
-/

namespace HT.R.ZP

open Complex Set

local notation "π" => Real.pi

noncomputable section

theorem norm_Gamma_le_Gamma_re {s : ℂ} (hs : 0 < s.re) : ‖Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Gamma_eq_integral hs, GammaIntegral, Real.Gamma_eq_integral hs]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [norm_cpow_eq_rpow_re_of_pos hx]
  simp

theorem norm_sin_le_exp (z : ℂ) : ‖sin z‖ ≤ Real.exp |z.im| := by
  have h2 : (2 : ℂ) * sin z = (exp (-z * I) - exp (z * I)) * I := two_sin z
  have h : sin z = (exp (-z * I) - exp (z * I)) * I / 2 := by
    rw [← h2]; ring
  rw [h, norm_div, norm_mul, norm_I, mul_one, Complex.norm_ofNat]
  have e1 : ‖exp (-z * I)‖ = Real.exp z.im := by rw [norm_exp]; simp
  have e2 : ‖exp (z * I)‖ = Real.exp (-z.im) := by rw [norm_exp]; simp
  have hle : ‖exp (-z * I) - exp (z * I)‖ ≤ Real.exp z.im + Real.exp (-z.im) :=
    (norm_sub_le _ _).trans (by rw [e1, e2])
  have a1 : Real.exp z.im ≤ Real.exp |z.im| := Real.exp_le_exp.2 (le_abs_self _)
  have a2 : Real.exp (-z.im) ≤ Real.exp |z.im| := Real.exp_le_exp.2 (neg_le_abs _)
  linarith

theorem cos_mul_I_ne_zero (x : ℝ) : cos ((x : ℂ) * I) ≠ 0 := by
  rw [cos_mul_I, ← ofReal_cosh]
  exact_mod_cast (Real.cosh_pos x).ne'

/-- `Γ(1/2+iu) Γ(1/2-iu) = π / cos(iπu) = π / cosh(πu)`. -/
theorem Gamma_half_mul (u : ℝ) :
    Gamma (1/2 + u * I) * Gamma (1/2 - u * I) = π / cos ((π * u : ℝ) * I) := by
  have h := Gamma_mul_Gamma_one_sub (1/2 + u * I)
  have e1 : (1 : ℂ) - (1/2 + u * I) = 1/2 - u * I := by ring
  have e2 : (π : ℂ) * (1/2 + u * I) = (π * u : ℝ) * I + π / 2 := by push_cast; ring
  rw [e1, e2, sin_add_pi_div_two] at h
  exact h

theorem Gamma_half_normSq (u : ℝ) :
    ‖Gamma (1/2 + u * I)‖ ^ 2 = π / Real.cosh (π * u) := by
  have hc : (starRingEnd ℂ) (Gamma (1/2 + u * I)) = Gamma (1/2 - u * I) := by
    rw [← Gamma_conj]; congr 1; simp [map_add, conj_ofReal, map_ofNat]; ring
  have h := Gamma_half_mul u
  rw [← hc, mul_conj, cos_mul_I, ← ofReal_cosh, ← ofReal_div] at h
  rw [← normSq_eq_norm_sq]; exact_mod_cast h

/-- Exact modulus of `Γ(w) cos(πw/2)` on the line `Re w = 3/2`. -/
theorem norm_Gamma_mul_cos (u : ℝ) :
    ‖Gamma (3/2 + u * I) * cos (π * (3/2 + u * I) / 2)‖ =
      Real.sqrt (π / 2) * ‖(1/2 : ℂ) + u * I‖ := by
  set w : ℂ := 3/2 + u * I
  set z : ℂ := Gamma w * cos (π * w / 2)
  have hw1 : w = (1/2 + u * I) + 1 := by simp only [w]; ring
  have hw2 : (starRingEnd ℂ) w = (1/2 - u * I) + 1 := by simp only [w]; simp [conj_ofReal, map_ofNat]; ring
  have ha : (1/2 + u * I : ℂ) ≠ 0 := by
    intro h; have := congrArg re h; simp at this
  have hb : (1/2 - u * I : ℂ) ≠ 0 := by
    intro h; have := congrArg re h; simp at this
  have hconj : (starRingEnd ℂ) z = Gamma ((1/2 - u * I) + 1) * cos (π * ((1/2 - u * I) + 1) / 2) := by
    simp only [z, map_mul, ← Gamma_conj, ← cos_conj, map_div₀, conj_ofReal, hw2]
    simp [map_ofNat]
  have hcos : cos (π * w / 2) * cos (π * ((1/2 - u * I) + 1) / 2) = cos ((π * u : ℝ) * I) / 2 := by
    have eA : π * w / 2 = (3 * π / 4 : ℂ) + (π * u / 2 : ℝ) * I := by simp only [w]; push_cast; ring
    have eB : π * ((1/2 - u * I) + 1) / 2 = (3 * π / 4 : ℂ) - (π * u / 2 : ℝ) * I := by
      push_cast; ring
    rw [eA, eB, cos_add, cos_sub]
    have e3 : ((π * u : ℝ) : ℂ) * I = 2 * (((π * u / 2 : ℝ) : ℂ) * I) := by push_cast; ring
    rw [e3, cos_two_mul]
    have c34 : cos (3 * π / 4 : ℂ) ^ 2 = 1/2 := by
      have : (3 * π / 4 : ℂ) = ((3 * π / 4 : ℝ) : ℂ) := by push_cast; ring
      rw [this, ← ofReal_cos]
      have hr : Real.cos (3 * π / 4) = -(Real.sqrt 2 / 2) := by
        have : 3 * π / 4 = π - π / 4 := by ring
        rw [this, Real.cos_pi_sub, Real.cos_pi_div_four]
      rw [hr]; push_cast; rw [neg_sq, div_pow, ← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have s34 : sin (3 * π / 4 : ℂ) ^ 2 = 1/2 := by
      have := sin_sq_add_cos_sq (3 * π / 4 : ℂ); rw [c34] at this; linear_combination this
    have hs := sin_sq_add_cos_sq (((π * u / 2 : ℝ) : ℂ) * I)
    linear_combination cos (((π * u / 2 : ℝ) : ℂ) * I) ^ 2 * c34
      - sin (((π * u / 2 : ℝ) : ℂ) * I) ^ 2 * s34 - (1/2 : ℂ) * hs
  have key : z * (starRingEnd ℂ) z = (π / 2 : ℂ) * ((1/2 + u * I) * (1/2 - u * I)) := by
    rw [hconj]
    have g1 : Gamma w = (1/2 + u * I) * Gamma (1/2 + u * I) := by rw [hw1, Gamma_add_one _ ha]
    have g2 : Gamma ((1/2 - u * I) + 1) = (1/2 - u * I) * Gamma (1/2 - u * I) := Gamma_add_one _ hb
    have hG := Gamma_half_mul u
    have hc0 := cos_mul_I_ne_zero (π * u)
    simp only [z]; rw [g1, g2]
    calc (1/2 + u * I) * Gamma (1/2 + u * I) * cos (π * w / 2) *
          ((1/2 - u * I) * Gamma (1/2 - u * I) * cos (π * ((1/2 - u * I) + 1) / 2))
        = (1/2 + u * I) * (1/2 - u * I) * (Gamma (1/2 + u * I) * Gamma (1/2 - u * I)) *
            (cos (π * w / 2) * cos (π * ((1/2 - u * I) + 1) / 2)) := by ring
      _ = _ := by
        have hh : (π : ℂ) / cos (((π * u : ℝ) : ℂ) * I) * (cos (((π * u : ℝ) : ℂ) * I) / 2) = π / 2 := by
          field_simp
        rw [hG, hcos, mul_assoc _ (_ / _), hh]; ring
  have hn : (1/2 + u * I : ℂ) * (1/2 - u * I) = ((‖(1/2 : ℂ) + u * I‖ ^ 2 : ℝ) : ℂ) := by
    have : (1/2 - u * I : ℂ) = (starRingEnd ℂ) (1/2 + u * I) := by simp [conj_ofReal, map_ofNat]; ring
    rw [this, mul_conj, normSq_eq_norm_sq]
  rw [mul_conj, normSq_eq_norm_sq, hn] at key
  have key' : ‖z‖ ^ 2 = π / 2 * ‖(1/2 : ℂ) + u * I‖ ^ 2 := by exact_mod_cast key
  have hp : 0 ≤ π / 2 := by positivity
  rw [← Real.sqrt_sq (norm_nonneg z), key', Real.sqrt_mul hp, Real.sqrt_sq (norm_nonneg _)]

/-- `1/Γ` grows at most like `exp(π |Im w|)` on the strip `-1/4 ≤ Re w ≤ 3/4`. -/
theorem norm_inv_Gamma_le : ∃ K : ℝ, ∀ w : ℂ, -1/4 ≤ w.re → w.re ≤ 3/4 → w.im ≠ 0 →
    ‖(Gamma w)⁻¹‖ ≤ K * Real.exp (Real.pi * |w.im|) := by
  obtain ⟨K0, hK0⟩ := (isCompact_Icc (a := (1/4 : ℝ)) (b := 5/4)).exists_bound_of_continuousOn
    (Real.differentiableOn_Gamma_Ioi.continuousOn.mono (fun x hx => by
      simp only [mem_Ioi]; exact lt_of_lt_of_le (by norm_num) hx.1))
  refine ⟨K0 / Real.pi, fun w h1 h2 him => ?_⟩
  have hnm : ∀ m : ℕ, w ≠ -m := fun m h => him (by simpa using congrArg im h)
  have hΓ : Gamma w ≠ 0 := Gamma_ne_zero hnm
  have hsin : sin (π * w) ≠ 0 := by
    rw [Ne, sin_eq_zero_iff]; rintro ⟨k, hk⟩
    have := congrArg im hk; simp at this
    exact him this
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h := Gamma_mul_Gamma_one_sub w
  have hinv : (Gamma w)⁻¹ = Gamma (1 - w) * sin (π * w) / π := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← mul_div_assoc, ← mul_assoc, h, div_mul_cancel₀ _ hsin, div_self hpi]
  have hre : 0 < (1 - w).re := by simp; linarith
  have hG : ‖Gamma (1 - w)‖ ≤ K0 := by
    refine (norm_Gamma_le_Gamma_re hre).trans ((le_abs_self _).trans ?_)
    have := hK0 (1 - w).re ⟨by simp; linarith, by simp; linarith⟩
    simpa using this
  have hs : ‖sin (π * w)‖ ≤ Real.exp (Real.pi * |w.im|) := by
    refine (norm_sin_le_exp _).trans (le_of_eq ?_)
    congr 1; simp [abs_mul, abs_of_pos Real.pi_pos]
  rw [hinv, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hK0n : 0 ≤ K0 := (norm_nonneg _).trans hG
  rw [div_le_iff₀ Real.pi_pos]
  calc ‖Gamma (1 - w)‖ * ‖sin (π * w)‖ ≤ K0 * Real.exp (Real.pi * |w.im|) :=
        mul_le_mul hG hs (norm_nonneg _) hK0n
    _ = K0 / Real.pi * Real.exp (Real.pi * |w.im|) * Real.pi := by field_simp

end

end HT.R.ZP

#print axioms HT.R.ZP.norm_Gamma_le_Gamma_re
#print axioms HT.R.ZP.Gamma_half_normSq
#print axioms HT.R.ZP.norm_Gamma_mul_cos
#print axioms HT.R.ZP.norm_inv_Gamma_le
