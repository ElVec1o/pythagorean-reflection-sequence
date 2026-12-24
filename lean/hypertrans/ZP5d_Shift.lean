import ZP5c_ResVal
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# ZP5d: the contour shift `Re s = 2 → Re s = -1/2`

* `Gamma_strip`: `‖Γ(s)‖ L⁶ ≤ M` on `-1/2 ≤ Re s ≤ 2` whenever `L ≤ ‖s + j‖` for `j < 6`
  (from `Γ(s+6) = s(s+1)⋯(s+5)Γ(s)` and `‖Γ(s+6)‖ ≤ Γ(Re s + 6)`).
* horizontal edges: `‖Γ ζ² X^{-s}‖ ≤ K/|Im s|²` (ZP3 `zeta_bound_horizontal`), so they tend to `0`;
* vertical lines `Re s = 2` and `Re s = -1/2`: `‖Γ ζ² X^{-s}‖ ≤ K/(1+y²)`, integrable;
* `mb_shift`: `∫ Fx X (2+iy) dy = 2π (1/4 + (γ - log X)/X) + ∫ Fx X (-1/2+iy) dy` for `X > 0`.
-/

namespace HT.R.ZP5

open Complex Real Set Filter Topology MeasureTheory intervalIntegral HT.R.ZP
open scoped Interval

noncomputable section

theorem Gamma_add_six {s : ℂ} (h : ∀ j : ℕ, s + j ≠ 0) :
    Complex.Gamma (s + 6) = s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5) * Complex.Gamma s := by
  have h0 : s ≠ 0 := by simpa using h 0
  have h1 : s + 1 ≠ 0 := by exact_mod_cast h 1
  have h2 : s + 2 ≠ 0 := by exact_mod_cast h 2
  have h3 : s + 3 ≠ 0 := by exact_mod_cast h 3
  have h4 : s + 4 ≠ 0 := by exact_mod_cast h 4
  have h5 : s + 5 ≠ 0 := by exact_mod_cast h 5
  rw [show s + 6 = (s + 5) + 1 by ring, Complex.Gamma_add_one _ h5,
    show s + 5 = (s + 4) + 1 by ring, Complex.Gamma_add_one _ h4,
    show s + 4 = (s + 3) + 1 by ring, Complex.Gamma_add_one _ h3,
    show s + 3 = (s + 2) + 1 by ring, Complex.Gamma_add_one _ h2,
    show s + 2 = (s + 1) + 1 by ring, Complex.Gamma_add_one _ h1, Complex.Gamma_add_one _ h0]
  ring

theorem Gamma_strip : ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℂ, -1/2 ≤ s.re → s.re ≤ 2 → (∀ j : ℕ, s + j ≠ 0) →
    ∀ L : ℝ, 0 ≤ L → (∀ j : ℕ, j < 6 → L ≤ ‖s + j‖) → ‖Complex.Gamma s‖ * L ^ 6 ≤ M := by
  have hcont : ContinuousOn Real.Gamma (Icc (11/2 : ℝ) 8) := fun r hr =>
    (Real.differentiableAt_Gamma (fun m h => by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have := hr.1; linarith)).continuousAt.continuousWithinAt
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max M0 0, le_max_right _ _, fun s hs1 hs2 hj L hL hLj => ?_⟩
  have e := Gamma_add_six hj
  have hre : 0 < (s + 6).re := by simp; linarith
  have hb : ‖Complex.Gamma (s + 6)‖ ≤ max M0 0 := by
    refine (norm_Gamma_le_Gamma_re hre).trans ?_
    have := hM0 (s + 6).re ⟨by simp; linarith, by simp; linarith⟩
    exact (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ this).trans (le_max_left _ _))
  rw [e] at hb
  simp only [norm_mul] at hb
  have l0 : L ≤ ‖s‖ := by simpa using hLj 0 (by norm_num)
  have l1 : L ≤ ‖s + 1‖ := by exact_mod_cast hLj 1 (by norm_num)
  have l2 : L ≤ ‖s + 2‖ := by exact_mod_cast hLj 2 (by norm_num)
  have l3 : L ≤ ‖s + 3‖ := by exact_mod_cast hLj 3 (by norm_num)
  have l4 : L ≤ ‖s + 4‖ := by exact_mod_cast hLj 4 (by norm_num)
  have l5 : L ≤ ‖s + 5‖ := by exact_mod_cast hLj 5 (by norm_num)
  calc ‖Complex.Gamma s‖ * L ^ 6 = L * L * L * L * L * L * ‖Complex.Gamma s‖ := by ring
    _ ≤ ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * ‖s + 4‖ * ‖s + 5‖ * ‖Complex.Gamma s‖ := by gcongr
    _ ≤ max M0 0 := hb

theorem Fx_diffAt {X : ℝ} (hX : 0 < X) {s : ℂ} (h1 : s ≠ 1) (h2 : ∀ m : ℕ, s ≠ -m) :
    DifferentiableAt ℂ (Fx X) s :=
  ((differentiableAt_Gamma s h2).mul ((differentiableAt_riemannZeta h1).pow 2)).mul
    (DifferentiableAt.const_cpow differentiableAt_id.neg (Or.inl (ofReal_ne_zero.mpr hX.ne')))

/-- `X^{-σ} ≤ X^{1/2} + X^{-2}` on `-1/2 ≤ σ ≤ 2`. -/
theorem norm_cpow_le {X : ℝ} (hX : 0 < X) {s : ℂ} (h1 : -1/2 ≤ s.re) (h2 : s.re ≤ 2) :
    ‖(X : ℂ) ^ (-s)‖ ≤ X ^ (1/2 : ℝ) + X ^ (-2 : ℝ) := by
  rw [norm_cpow_eq_rpow_re_of_pos hX]
  simp only [neg_re]
  have a := Real.rpow_nonneg hX.le (1/2 : ℝ)
  have b := Real.rpow_nonneg hX.le (-2 : ℝ)
  rcases le_total 1 X with hX1 | hX1
  · have := Real.rpow_le_rpow_of_exponent_le hX1 (show -s.re ≤ 1/2 by linarith); linarith
  · have := Real.rpow_le_rpow_of_exponent_ge hX hX1 (show -2 ≤ -s.re by linarith); linarith

theorem norm_Fx_horiz {X : ℝ} (hX : 0 < X) : ∃ K : ℝ, ∀ s : ℂ, -1/2 ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
    ‖Fx X s‖ * |s.im| ^ 2 ≤ K := by
  obtain ⟨M, hM, hG⟩ := Gamma_strip
  obtain ⟨C, hC, hZ⟩ := zeta_bound_horizontal
  set B := X ^ (1/2 : ℝ) + X ^ (-2 : ℝ)
  refine ⟨16 * C ^ 2 * B * M, fun s h1 h2 ht => ?_⟩
  set t := |s.im|
  have hj : ∀ j : ℕ, s + j ≠ 0 := fun j h => by
    have h0 := congrArg Complex.im h; simp at h0
    have : t = 0 := by simp [t, h0]
    linarith
  have hGs := hG s h1 h2 hj t (abs_nonneg _) (fun j _ => by
    simpa using abs_im_le_norm (s + j))
  have hz := hZ s h1 h2 ht
  have hz' : ‖riemannZeta s‖ ≤ C * (4 * t ^ 2) := by
    refine hz.trans (mul_le_mul_of_nonneg_left ?_ hC); nlinarith
  have hc := norm_cpow_le hX h1 h2
  have hB : 0 ≤ B := by positivity
  rw [Fx, norm_mul, norm_mul, norm_pow]
  calc ‖Complex.Gamma s‖ * ‖riemannZeta s‖ ^ 2 * ‖(X : ℂ) ^ (-s)‖ * t ^ 2
      ≤ ‖Complex.Gamma s‖ * (C * (4 * t ^ 2)) ^ 2 * B * t ^ 2 := by gcongr
    _ = 16 * C ^ 2 * B * (‖Complex.Gamma s‖ * t ^ 6) := by ring
    _ ≤ 16 * C ^ 2 * B * M := by gcongr

theorem horiz_tendsto {X : ℝ} (hX : 0 < X) (yT : ℝ → ℝ) (hy : ∀ T, |yT T| = |T|) :
    Tendsto (fun T : ℝ => ∫ x : ℝ in (-1/2 : ℝ)..2, Fx X (x + (yT T : ℂ) * I)) atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := norm_Fx_horiz hX
  have hlim : Tendsto (fun T : ℝ => K / T ^ 2 * |(2 : ℝ) - (-1/2)|) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := K)).div_atTop (tendsto_pow_atTop (two_ne_zero (α := ℕ)))
    simpa using this.mul_const |(2 : ℝ) - (-1/2)|
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with T hT
  refine norm_integral_le_of_norm_le_const (fun x hx => ?_)
  rw [uIoc_of_le (by norm_num)] at hx
  have hT0 : 0 < T := by linarith
  have him : |((x : ℂ) + (yT T : ℂ) * I).im| = T := by simp [hy, abs_of_pos hT0]
  have := hK ((x : ℂ) + (yT T : ℂ) * I) (by simp; linarith [hx.1]) (by simp; linarith [hx.2])
    (by rw [him]; exact hT)
  rw [him] at this
  rw [le_div_iff₀ (by positivity)]
  exact this

theorem norm_zeta_vert {c y : ℝ} (hc : c = -1/2 ∨ c = 2) :
    ‖riemannZeta ((c : ℂ) + y * I)‖ ≤ (Z32 + Lc) * (1 + |y|) := by
  have hZ := Z32_nonneg; have hL := Lc_nonneg
  rcases hc with rfl | rfl
  · have := norm_zeta_left (s := (((-1/2 : ℝ)) : ℂ) + y * I) (by simp)
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
      zero_add] at this
    nlinarith [abs_nonneg y]
  · have := norm_zeta_le_Z32 (s := ((2 : ℝ) : ℂ) + y * I) (by simp; norm_num)
    nlinarith [abs_nonneg y]

theorem vert_ne {c y : ℝ} (hc : c = -1/2 ∨ c = 2) (j : ℕ) : (c : ℂ) + y * I + j ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  rcases hc with rfl | rfl
  · have h2 : ((2 * j : ℕ) : ℝ) = 1 := by push_cast; linarith
    have : 2 * j = 1 := by exact_mod_cast h2
    omega
  · have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith

theorem vert_re_ge {c y : ℝ} (hc : c = -1/2 ∨ c = 2) (j : ℕ) : 1/2 ≤ ‖(c : ℂ) + y * I + j‖ := by
  refine le_trans ?_ (abs_re_le_norm _)
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero,
    natCast_re]
  rcases hc with rfl | rfl
  · rcases Nat.eq_zero_or_pos j with h | h
    · subst h; norm_num
    · have : (1 : ℝ) ≤ j := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]; linarith
  · have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    rw [abs_of_nonneg (by linarith)]; linarith

theorem integrable_vert {X : ℝ} (hX : 0 < X) {c : ℝ} (hc : c = -1/2 ∨ c = 2) :
    Integrable (fun y : ℝ => Fx X ((c : ℂ) + y * I)) := by
  obtain ⟨M, hM, hG⟩ := Gamma_strip
  set B := X ^ (1/2 : ℝ) + X ^ (-2 : ℝ)
  set Z := Z32 + Lc
  have hB : 0 ≤ B := by positivity
  have hZ0 : 0 ≤ Z := by have := Z32_nonneg; have := Lc_nonneg; positivity
  have hc1 : -1/2 ≤ c := by rcases hc with rfl | rfl <;> norm_num
  have hc2 : c ≤ 2 := by rcases hc with rfl | rfl <;> norm_num
  have hcont : Continuous fun y : ℝ => Fx X ((c : ℂ) + y * I) := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    refine (Fx_diffAt hX (fun h => ?_) (fun m h => ?_)).continuousAt.comp (by fun_prop)
    · have := congrArg Complex.re h; simp at this; rcases hc with rfl | rfl <;> norm_num at this
    · exact vert_ne hc (y := y) m (by rw [h]; simp)
  refine ((integrable_inv_one_add_sq).const_mul (4 ^ 6 * Z ^ 2 * B * M)).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  set s : ℂ := (c : ℂ) + y * I
  set L := (1 + |y|) / 4
  have hL0 : 0 ≤ L := by positivity
  have hGs := hG s (by simp [s]; exact hc1) (by simp [s]; exact hc2) (vert_ne hc) L hL0 (fun j _ => by
    have a := vert_re_ge hc (y := y) j
    have b : |y| ≤ ‖s + j‖ := by simpa [s] using abs_im_le_norm (s + j)
    simp only [L]; linarith)
  have hz := norm_zeta_vert (y := y) hc
  have hcp := norm_cpow_le hX (s := s) (by simp [s]; exact hc1) (by simp [s]; exact hc2)
  have hpos : 0 < 1 + y ^ 2 := by positivity
  have hy4 : 1 + y ^ 2 ≤ (1 + |y|) ^ 4 := by
    have := sq_abs y; nlinarith [abs_nonneg y, sq_nonneg (|y|), pow_two_nonneg (|y| ^ 2)]
  have hmain : ‖Fx X s‖ * (1 + |y|) ^ 4 ≤ 4 ^ 6 * Z ^ 2 * B * M := by
    rw [Fx, norm_mul, norm_mul, norm_pow]
    calc ‖Complex.Gamma s‖ * ‖riemannZeta s‖ ^ 2 * ‖(X : ℂ) ^ (-s)‖ * (1 + |y|) ^ 4
        ≤ ‖Complex.Gamma s‖ * (Z * (1 + |y|)) ^ 2 * B * (1 + |y|) ^ 4 := by gcongr
      _ = 4 ^ 6 * Z ^ 2 * B * (‖Complex.Gamma s‖ * L ^ 6) := by simp only [L]; ring
      _ ≤ 4 ^ 6 * Z ^ 2 * B * M := by gcongr
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  exact (mul_le_mul_of_nonneg_left hy4 (norm_nonneg _)).trans hmain

theorem vert_tendsto {X : ℝ} (hX : 0 < X) {c : ℝ} (hc : c = -1/2 ∨ c = 2) :
    Tendsto (fun T : ℝ => ∫ y : ℝ in (-T)..T, Fx X ((c : ℂ) + y * I)) atTop
      (𝓝 (∫ y : ℝ, Fx X ((c : ℂ) + y * I))) :=
  intervalIntegral_tendsto_integral (integrable_vert hX hc) tendsto_neg_atTop_atBot tendsto_id

/-- **ZP5 (contour shift)**: for `X > 0`,
`∫ Γζ²X^{-s} on Re s = 2  =  2π (1/4 + (γ - log X)/X) + ∫ Γζ²X^{-s} on Re s = -1/2`. -/
theorem mb_shift {X : ℝ} (hX : 0 < X) :
    ∫ y : ℝ, Fx X (((2 : ℝ) : ℂ) + y * I) =
      2 * π * (1 / 4 + ((Real.eulerMascheroniConstant : ℂ) - Real.log X) / X) +
        ∫ y : ℝ, Fx X (((-1/2 : ℝ) : ℂ) + y * I) := by
  set R := ∫ y : ℝ, Fx X (((2 : ℝ) : ℂ) + y * I)
  set L := ∫ y : ℝ, Fx X (((-1/2 : ℝ) : ℂ) + y * I)
  set Res := 1 / 4 + ((Real.eulerMascheroniConstant : ℂ) - Real.log X) / X
  have hlim : Tendsto (fun T => rectInt (Fx X) (-1/2) 2 T) atTop (𝓝 (0 - 0 + I • R - I • L)) := by
    have hb := horiz_tendsto hX (fun T => -T) (fun T => abs_neg T)
    have ht := horiz_tendsto hX (fun T => T) (fun T => rfl)
    have hr := (vert_tendsto hX (c := 2) (Or.inr rfl)).const_smul I
    have hl := (vert_tendsto hX (c := -1/2) (Or.inl rfl)).const_smul I
    exact ((hb.sub ht).add hr).sub hl
  have hconst : ∀ᶠ T in atTop, rectInt (Fx X) (-1/2) 2 T = 2 * π * I * Res := by
    filter_upwards [eventually_gt_atTop 0] with T hT
    rw [rect_Fx hX hT, resid0, resid1 hX]
  have h := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hconst.mono fun T h => h.symm))
  simp only [smul_eq_mul, sub_zero, zero_add] at h
  linear_combination (-I) * h + (R - L - 2 * π * Res) * I_sq

end

end HT.R.ZP5

#print axioms HT.R.ZP5.Gamma_strip
#print axioms HT.R.ZP5.integrable_vert
#print axioms HT.R.ZP5.mb_shift
