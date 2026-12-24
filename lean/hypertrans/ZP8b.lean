import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# ZP8b: geometry of `√w` on the slit plane

For `w ∈ slitPlane` put `v = w ^ (1/2)` (principal branch) and `κ = Re v / ‖v‖`.
* `sqrt_re_pos`: `0 < Re v`;  `sqrt_sq`: `v² = w`;  `sqrt_norm_sq`: `‖v‖² = ‖w‖`.
* `one_add_ge1`, `one_add_ge2`: `‖1 + w s²‖ ≥ κ²` and `‖1 + w s²‖ ≥ κ² ‖w‖ s²` for real `s`.
* `re_div_sqrt`: `Re (s / v) = s Re v / ‖v‖²`.
* `sector_re`: if `Re w ≥ -‖w‖/2` then `‖v‖ ≤ 2 Re v`.
-/

namespace HT.R.ZP8

open Complex Real Set ComplexConjugate

noncomputable section

theorem sqrt_re_pos {w : ℂ} (hw : w ∈ slitPlane) : 0 < (w ^ (1 / 2 : ℂ)).re := by
  have hw0 : w ≠ 0 := slitPlane_ne_zero hw
  rw [cpow_def_of_ne_zero hw0, Complex.exp_re]
  apply mul_pos (Real.exp_pos _)
  have him : (Complex.log w * (1 / 2 : ℂ)).im = w.arg / 2 := by
    simp [Complex.mul_im, Complex.log_im]; ring
  rw [him]
  apply Real.cos_pos_of_mem_Ioo
  have h1 := Complex.neg_pi_lt_arg w
  have h2 := Complex.arg_le_pi w
  have h3 : w.arg ≠ π := (mem_slitPlane_iff_arg.1 hw).1
  have h4 : w.arg < π := lt_of_le_of_ne h2 h3
  constructor <;> linarith

theorem sqrt_sq (w : ℂ) : (w ^ (1 / 2 : ℂ)) ^ 2 = w := by
  have := cpow_nat_inv_pow w (n := 2) two_ne_zero
  have h : (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ := by norm_num
  rw [h]; exact this

theorem sqrt_norm_sq (w : ℂ) : ‖w ^ (1 / 2 : ℂ)‖ ^ 2 = ‖w‖ := by
  rw [← norm_pow, sqrt_sq]

theorem factor_ge1 {v : ℂ} (hv : 0 < v.re) (t : ℝ) :
    v.re / ‖v‖ ≤ ‖1 + I * ((t : ℂ) * v)‖ := by
  have hv0 : 0 < ‖v‖ := lt_of_lt_of_le hv (Complex.re_le_norm v)
  rw [div_le_iff₀ hv0]
  have hre : ((1 + I * ((t : ℂ) * v)) * conj v).re = v.re := by
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.one_re,
      Complex.one_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im]
    ring
  calc v.re = ((1 + I * ((t : ℂ) * v)) * conj v).re := hre.symm
    _ ≤ ‖(1 + I * ((t : ℂ) * v)) * conj v‖ := Complex.re_le_norm _
    _ = ‖1 + I * ((t : ℂ) * v)‖ * ‖v‖ := by rw [norm_mul, Complex.norm_conj]

theorem factor_ge2 {v : ℂ} (hv : 0 < v.re) (t : ℝ) :
    |t| * v.re ≤ ‖1 + I * ((t : ℂ) * v)‖ := by
  have him : (1 + I * ((t : ℂ) * v)).im = t * v.re := by
    simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  calc |t| * v.re = |(1 + I * ((t : ℂ) * v)).im| := by
        rw [him, abs_mul, abs_of_pos hv]
    _ ≤ _ := Complex.abs_im_le_norm _

theorem one_add_factor (v : ℂ) (s : ℝ) :
    1 + v ^ 2 * (s : ℂ) ^ 2 = (1 + I * ((s : ℂ) * v)) * (1 + I * (((-s : ℝ) : ℂ) * v)) := by
  push_cast
  linear_combination ((s : ℂ) ^ 2 * v ^ 2) * Complex.I_sq

theorem one_add_ge1 {w : ℂ} (hw : w ∈ slitPlane) (s : ℝ) :
    ((w ^ (1 / 2 : ℂ)).re / ‖w ^ (1 / 2 : ℂ)‖) ^ 2 ≤ ‖1 + w * (s : ℂ) ^ 2‖ := by
  set v := w ^ (1 / 2 : ℂ)
  have hv := sqrt_re_pos hw
  have hw' : w = v ^ 2 := (sqrt_sq w).symm
  rw [hw', one_add_factor v s, norm_mul, sq]
  have hk : 0 ≤ v.re / ‖v‖ := div_nonneg hv.le (norm_nonneg _)
  exact mul_le_mul (factor_ge1 hv s) (factor_ge1 hv (-s)) hk (norm_nonneg _)

theorem one_add_ge2 {w : ℂ} (hw : w ∈ slitPlane) (s : ℝ) :
    ((w ^ (1 / 2 : ℂ)).re / ‖w ^ (1 / 2 : ℂ)‖) ^ 2 * (‖w‖ * s ^ 2) ≤ ‖1 + w * (s : ℂ) ^ 2‖ := by
  set v := w ^ (1 / 2 : ℂ)
  have hv := sqrt_re_pos hw
  have hv0 : 0 < ‖v‖ := lt_of_lt_of_le hv (Complex.re_le_norm v)
  have hn : ‖w‖ = ‖v‖ ^ 2 := (sqrt_norm_sq w).symm
  have hw' : w = v ^ 2 := (sqrt_sq w).symm
  have e : (v.re / ‖v‖) ^ 2 * (‖w‖ * s ^ 2) = (|s| * v.re) * (|(-s)| * v.re) := by
    rw [hn, abs_neg, show (|s| * v.re) * (|s| * v.re) = s ^ 2 * v.re ^ 2 by rw [← sq_abs s]; ring]
    field_simp
  rw [e, hw', one_add_factor v s, norm_mul]
  exact mul_le_mul (factor_ge2 hv s) (factor_ge2 hv (-s)) (by positivity) (norm_nonneg _)

theorem re_div_sqrt (w : ℂ) (s : ℝ) :
    ((s : ℂ) / w ^ (1 / 2 : ℂ)).re = s * (w ^ (1 / 2 : ℂ)).re / ‖w ^ (1 / 2 : ℂ)‖ ^ 2 := by
  rw [Complex.div_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, add_zero,
    Complex.normSq_eq_norm_sq]

theorem sector_re {w : ℂ} (hw : w ∈ slitPlane) (hs : -‖w‖ / 2 ≤ w.re) :
    ‖w ^ (1 / 2 : ℂ)‖ ≤ 2 * (w ^ (1 / 2 : ℂ)).re := by
  set v := w ^ (1 / 2 : ℂ)
  have hv := sqrt_re_pos hw
  have hn : ‖w‖ = v.re ^ 2 + v.im ^ 2 := by
    rw [← sqrt_norm_sq w, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hre : w.re = v.re ^ 2 - v.im ^ 2 := by
    have hw2 : w = v ^ 2 := (sqrt_sq w).symm
    conv_lhs => rw [hw2]
    rw [sq, Complex.mul_re]; ring
  have h2 : ‖v‖ ^ 2 ≤ (2 * v.re) ^ 2 := by
    rw [sqrt_norm_sq w, hn]; nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by linarith) two_ne_zero).1 h2

theorem sector_mem {w : ℂ} (hw0 : w ≠ 0) (hs : -‖w‖ / 2 ≤ w.re) : w ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  have hn : ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
  rw [h2, abs_zero, add_zero] at hn
  have hpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
  rw [abs_of_nonpos h1] at hn
  linarith

end

end HT.R.ZP8

#print axioms HT.R.ZP8.one_add_ge2
#print axioms HT.R.ZP8.sector_re
#print axioms HT.R.ZP8.sector_mem
#print axioms HT.R.ZP8.re_div_sqrt
