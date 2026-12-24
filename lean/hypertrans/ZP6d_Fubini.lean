import ZP6a_FE
import ZP6c_MBcx
import ZP7d_Rotate
import ZP8e

/-!
# ZP6d: the remainder term is the integral term of `Nexp` (on the imaginary axis)

For `y > 0`, `z = iy`, `√z = z^{1/2}`:  with
`Φ(t,s) = (2i/π) Γ(w)(2π)^{-w}ζ(w)² (s/√z)^{-w} · s/(1+zs²)`, `w = 3/2 + it`,
* `∫_s Φ(t,s) ds = Rint y t` (kernel ZP7d `Kfun_eq` and `(s/√z)^{-w} s = (√z)^w s^{1-w}`);
* `∫_t Φ(t,s) dt = 4i Fint z s` (complex MB1, ZP6c);
* `Φ` is integrable on `ℝ × (0,∞)` (bound `C (1+|t|) e^{-π|t|/4} · bK(3/2)(s)`), so Fubini gives
`Rterm_eq : Rterm y = (2i/π) Ifun(iy)`.
-/

namespace HT.R.ZP6

open Complex Real Filter Topology Set Metric MeasureTheory HT.R.ZP4 HT.R.ZP7 HT.R.ZP8

noncomputable section

variable {y : ℝ}

theorem z_slit (hy : 0 < y) : (y : ℂ) * I ∈ slitPlane := by
  rw [mem_slitPlane_iff]; right; simp; exact hy.ne'

theorem log_z (hy : 0 < y) : Complex.log ((y : ℂ) * I) = Real.log y + (π / 2) * I := by
  apply Complex.ext
  · simp [log_re, abs_of_pos hy]
  · simp only [log_im, add_im, ofReal_im, mul_im, I_re, mul_zero, I_im, mul_one, zero_add]
    rw [arg_real_mul I hy, arg_I]
    simp

theorem log_sq (hy : 0 < y) :
    Complex.log (((y : ℂ) * I) ^ (1 / 2 : ℂ)) = (Real.log y + (π / 2) * I) / 2 := by
  have hz0 : (y : ℂ) * I ≠ 0 := slitPlane_ne_zero (z_slit hy)
  rw [cpow_def_of_ne_zero hz0, log_z hy, Complex.log_exp]
  · ring
  · simp; nlinarith [Real.pi_pos]
  · simp; nlinarith [Real.pi_pos]

theorem arg_sq (hy : 0 < y) : arg (((y : ℂ) * I) ^ (1 / 2 : ℂ)) = π / 4 := by
  rw [← log_im, log_sq hy]; simp; ring

theorem log_div_sq (hy : 0 < y) {s : ℝ} (hs : 0 < s) :
    Complex.log ((s : ℂ) / ((y : ℂ) * I) ^ (1 / 2 : ℂ)) =
      Real.log s - Complex.log (((y : ℂ) * I) ^ (1 / 2 : ℂ)) := by
  have hq : ((y : ℂ) * I) ^ (1 / 2 : ℂ) ≠ 0 := by
    have := sqrt_re_pos (z_slit hy); intro h; rw [h] at this; simp at this
  rw [div_eq_mul_inv, log_ofReal_mul hs (inv_ne_zero hq), log_inv _ (by
    rw [arg_sq hy]; nlinarith [Real.pi_pos])]
  ring

/-- `(s/√z)^{-w} s = (√z)^w s^{1-w}` for `s > 0`. -/
theorem cpow_split (hy : 0 < y) {s : ℝ} (hs : 0 < s) (w : ℂ) :
    ((s : ℂ) / ((y : ℂ) * I) ^ (1 / 2 : ℂ)) ^ (-w) * (s : ℂ) =
      (((y : ℂ) * I) ^ (1 / 2 : ℂ)) ^ w * (s : ℂ) ^ (1 - w) := by
  have hq : ((y : ℂ) * I) ^ (1 / 2 : ℂ) ≠ 0 := by
    have := sqrt_re_pos (z_slit hy); intro h; rw [h] at this; simp at this
  have hs0 : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
  have hd : (s : ℂ) / ((y : ℂ) * I) ^ (1 / 2 : ℂ) ≠ 0 := div_ne_zero hs0 hq
  have hsl : (s : ℂ) = Complex.exp (Real.log s) := by rw [← ofReal_exp, Real.exp_log hs]
  rw [cpow_def_of_ne_zero hd, cpow_def_of_ne_zero hq, cpow_def_of_ne_zero hs0, log_div_sq hy hs,
    ← ofReal_log hs.le]
  conv_lhs => rw [hsl]
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1; ring

/-- The exponent bookkeeping. -/
theorem expo (hy : 0 < y) (w : ℂ) :
    I * (2 * π : ℂ) ^ (-w) * (((y : ℂ) * I) ^ (1 / 2 : ℂ)) ^ w * ((y : ℂ) * I) ^ (w / 2 - 1) =
      (y : ℂ)⁻¹ * Complex.exp ((π * w / 2) * I) * (((2 * π * (1 / y) : ℝ) : ℂ) ^ (-w)) := by
  have hp : (0 : ℝ) < 2 * π := by positivity
  have hz0 : (y : ℂ) * I ≠ 0 := slitPlane_ne_zero (z_slit hy)
  have hq : ((y : ℂ) * I) ^ (1 / 2 : ℂ) ≠ 0 := by
    have := sqrt_re_pos (z_slit hy); intro h; rw [h] at this; simp at this
  have e0 : (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) := by push_cast; ring
  rw [e0, cpow_def_of_ne_zero (ofReal_ne_zero.mpr hp.ne'), cpow_def_of_ne_zero hq, log_sq hy,
    cpow_def_of_ne_zero hz0, cpow_def_of_ne_zero (ofReal_ne_zero.mpr (by positivity)),
    log_z hy, ← ofReal_log hp.le, ← ofReal_log (by positivity),
    Real.log_mul hp.ne' (by positivity), one_div, Real.log_inv]
  have e1 : (y : ℂ)⁻¹ = Complex.exp (-(Real.log y : ℂ)) := by
    rw [Complex.exp_neg, ← ofReal_exp, Real.exp_log hy]
  have e2 : ∀ X : ℂ, I * X = Complex.exp (π / 2 * I) * X := fun X => by rw [Complex.exp_pi_div_two_mul_I]
  rw [e2]
  rw [e1, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The joint integrand. -/
def Phi (y t s : ℝ) : ℂ :=
  (2 * I / π) * (MBint (wl t) * ((s : ℂ) / ((y : ℂ) * I) ^ (1 / 2 : ℂ)) ^ (-wl t)) *
    ((s : ℂ) / (1 + (y : ℂ) * I * (s : ℂ) ^ 2))

theorem Phi_eq (hy : 0 < y) (t : ℝ) {s : ℝ} (hs : 0 < s) :
    Phi y t s = (2 * I / π * MBint (wl t) * (((y : ℂ) * I) ^ (1 / 2 : ℂ)) ^ (wl t)) *
      Kint (wl t) ((y : ℂ) * I) s := by
  rw [Phi, Kint, mul_div_assoc', mul_div_assoc']
  congr 1
  rw [show 2 * I / π * (MBint (wl t) * ((s : ℂ) / ((y : ℂ) * I) ^ (1 / 2 : ℂ)) ^ (-wl t)) * (s : ℂ) =
      2 * I / π * MBint (wl t) * (((s : ℂ) / ((y : ℂ) * I) ^ (1 / 2 : ℂ)) ^ (-wl t) * (s : ℂ)) by ring,
    cpow_split hy hs]
  ring

/-- Inner integral over `s`. -/
theorem inner_s (hy : 0 < y) (t : ℝ) : ∫ s in Ioi (0 : ℝ), Phi y t s = Rint y t := by
  have hw0 : 0 < (wl t).re := by rw [wl_re]; norm_num
  have hw2 : (wl t).re < 2 := by rw [wl_re]; norm_num
  rw [setIntegral_congr_fun measurableSet_Ioi (fun s hs => Phi_eq hy t hs), integral_const_mul]
  have hK := Kfun_eq hw0 hw2 (z_slit hy)
  have hKi : ∫ s in Ioi (0 : ℝ), Kint (wl t) ((y : ℂ) * I) s =
      ((y : ℂ) * I) ^ (wl t / 2 - 1) * (π / (2 * Complex.sin (π * wl t / 2))) := hK
  rw [hKi]
  have hS : Complex.sin (π * wl t / 2) ≠ 0 := sin_ne
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hex := expo hy (wl t)
  have hR : Rint y t = (y : ℂ)⁻¹ * Ew (wl t) *
      (Complex.Gamma (wl t) * riemannZeta (wl t) ^ 2 * (((2 * π * (1 / y) : ℝ) : ℂ) ^ (-wl t))) := rfl
  rw [hR, Ew, MBint]
  set G := Complex.Gamma (wl t)
  set Z := riemannZeta (wl t)
  set P := (2 * π : ℂ) ^ (-wl t)
  set Q := (((y : ℂ) * I) ^ (1 / 2 : ℂ)) ^ (wl t)
  set R := ((y : ℂ) * I) ^ (wl t / 2 - 1)
  set S := Complex.sin (π * wl t / 2)
  have h1 : 2 * I / π * (G * P * Z ^ 2) * Q * (R * (π / (2 * S))) = (I * P * Q * R) * (G * Z ^ 2) / S := by
    field_simp
  rw [h1, hex]
  ring

/-- Inner integral over `t`. -/
theorem inner_t (hy : 0 < y) {s : ℝ} (hs : 0 < s) : ∫ t : ℝ, Phi y t s = 4 * I * Fint ((y : ℂ) * I) s := by
  set U : ℂ := (s : ℂ) / ((y : ℂ) * I) ^ (1 / 2 : ℂ)
  have hU : 0 < U.re := re_div_pos (z_slit hy) hs
  have hG := Gfun_eq_MB_cx hU
  set c : ℂ := (s : ℂ) / (1 + (y : ℂ) * I * (s : ℂ) ^ 2)
  have h1 : (fun t => Phi y t s) = fun t => (2 * I / π * c) * (MBint (wl t) * U ^ (-wl t)) := by
    funext t; simp only [Phi, U, c]; ring
  rw [h1, integral_const_mul]
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hint : ∫ t : ℝ, MBint (wl t) * U ^ (-wl t) = 2 * π * Gfun U := by
    rw [hG]; field_simp
  rw [hint, Fint]
  simp only [U, c]
  field_simp
  ring

theorem measurable_Phi (y : ℝ) : Measurable (Function.uncurry (Phi y)) := by
  unfold Phi Function.uncurry
  have hm : Measurable fun p : ℝ × ℝ => MBint (wl p.1) := continuous_MBint_wl.measurable.comp measurable_fst
  have hw : Measurable fun p : ℝ × ℝ => wl p.1 := continuous_wl.measurable.comp measurable_fst
  have hs : Measurable fun p : ℝ × ℝ => (p.2 : ℂ) := Complex.measurable_ofReal.comp measurable_snd
  exact (measurable_const.mul (hm.mul ((hs.div_const _).pow hw.neg))).mul
    (hs.div (measurable_const.add (measurable_const.mul (hs.pow_const 2))))

theorem norm_Phi_le (hy : 0 < y) (t : ℝ) {s : ℝ} (hs : 0 < s) :
    ‖Phi y t s‖ ≤ (2 / π * KM * 3 * ‖((y : ℂ) * I) ^ (1 / 2 : ℂ)‖ ^ (3/2 : ℝ) * AK ((y : ℂ) * I)) *
      (((1 + |t|) * Real.exp (-(π / 4) * |t|)) * bK (3/2) s) := by
  have hq : ((y : ℂ) * I) ^ (1 / 2 : ℂ) ≠ 0 := by
    have := sqrt_re_pos (z_slit hy); intro h; rw [h] at this; simp at this
  rw [Phi_eq hy t hs, norm_mul, norm_mul, norm_mul]
  have hM : ‖MBint (wl t)‖ ≤ KM * (3 * (1 + |t|) * Real.exp (-(π / 2) * |t|)) :=
    (norm_MBint_le (c := 3/2) (by norm_num) t).trans
      (mul_le_mul_of_nonneg_left (norm_Gamma_32 t) KM_nonneg)
  have hQ : ‖(((y : ℂ) * I) ^ (1 / 2 : ℂ)) ^ (wl t)‖ ≤
      ‖((y : ℂ) * I) ^ (1 / 2 : ℂ)‖ ^ (3/2 : ℝ) * Real.exp ((π / 4) * |t|) := by
    rw [norm_cpow_of_ne_zero hq, wl_re, wl_im, arg_sq hy, div_eq_mul_inv, ← Real.exp_neg]
    gcongr
    nlinarith [neg_abs_le t, Real.pi_pos]
  have hK := norm_Kint_le (wl t) (z_slit hy) hs
  rw [wl_re] at hK
  have h2 : ‖(2 * I / π : ℂ)‖ = 2 / π := by
    rw [norm_div, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    norm_num
  rw [h2]
  have hKM := KM_nonneg
  have hAK : 0 ≤ AK ((y : ℂ) * I) := by
    unfold AK; have := kap_pos (z_slit hy); have := min_pos' (z_slit hy); positivity
  have hb : 0 ≤ bK (3/2) s := by unfold bK; positivity
  have he : Real.exp (-(π / 2) * |t|) * Real.exp ((π / 4) * |t|) = Real.exp (-(π / 4) * |t|) := by
    rw [← Real.exp_add]; ring_nf
  calc 2 / π * ‖MBint (wl t)‖ * ‖(((y : ℂ) * I) ^ (1 / 2 : ℂ)) ^ (wl t)‖ * ‖Kint (wl t) ((y : ℂ) * I) s‖
      ≤ 2 / π * (KM * (3 * (1 + |t|) * Real.exp (-(π / 2) * |t|))) *
          (‖((y : ℂ) * I) ^ (1 / 2 : ℂ)‖ ^ (3/2 : ℝ) * Real.exp ((π / 4) * |t|)) *
          (AK ((y : ℂ) * I) * bK (3/2) s) := by gcongr
    _ = (2 / π * KM * 3 * ‖((y : ℂ) * I) ^ (1 / 2 : ℂ)‖ ^ (3/2 : ℝ) * AK ((y : ℂ) * I)) *
          (((1 + |t|) * (Real.exp (-(π / 2) * |t|) * Real.exp ((π / 4) * |t|))) * bK (3/2) s) := by ring
    _ = _ := by rw [he]

theorem integrable_Phi (hy : 0 < y) :
    Integrable (Function.uncurry (Phi y)) (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hf := integrable_decay (δ := π / 4) (by positivity)
  have hg : Integrable (bK (3/2)) (volume.restrict (Ioi (0 : ℝ))) := bK_integrable (by norm_num) (by norm_num)
  have hprod := (hf.mul_prod hg).const_mul
    (2 / π * KM * 3 * ‖((y : ℂ) * I) ^ (1 / 2 : ℂ)‖ ^ (3/2 : ℝ) * AK ((y : ℂ) * I))
  refine hprod.mono' (measurable_Phi y).aestronglyMeasurable ?_
  have hres : (volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Ioi (0 : ℝ))) =
      ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict (univ ×ˢ Ioi (0 : ℝ)) := by
    rw [← Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) univ (Ioi 0),
      Measure.restrict_univ]
  rw [hres, ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioi)]
  refine Eventually.of_forall fun p hp => ?_
  have hs : 0 < p.2 := hp.2
  refine (norm_Phi_le hy p.1 hs).trans (le_of_eq ?_)
  try dsimp only

/-- **ZP6d**: `Rterm y = (2i/π) Ifun(iy)` for `y > 0`. -/
theorem Rterm_eq (hy : 0 < y) : Rterm y = (2 * I / π) * Ifun ((y : ℂ) * I) := by
  have hswap := integral_integral_swap (integrable_Phi hy)
  have hA : ∫ t : ℝ, Rint y t = ∫ t : ℝ, ∫ s in Ioi (0 : ℝ), Phi y t s := by
    congr 1; funext t; rw [inner_s hy t]
  have hB : ∫ s in Ioi (0 : ℝ), ∫ t : ℝ, Phi y t s = ∫ s in Ioi (0 : ℝ), 4 * I * Fint ((y : ℂ) * I) s :=
    setIntegral_congr_fun measurableSet_Ioi (fun s hs => inner_t hy hs)
  rw [Rterm, hA, hswap, hB, integral_const_mul, Ifun]
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  field_simp
  ring

end

end HT.R.ZP6

#print axioms HT.R.ZP6.inner_s
#print axioms HT.R.ZP6.inner_t
#print axioms HT.R.ZP6.integrable_Phi
#print axioms HT.R.ZP6.Rterm_eq
