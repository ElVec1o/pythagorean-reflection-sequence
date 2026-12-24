import ZP8a
import ZP8b
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# ZP8c: the integrand `F(w,s) = G(s/√w) · s/(1 + w s²)`

* `norm_Fint_le`: `‖F(w,s)‖ ≤ A(w) b(s)` for `w ∈ slitPlane`, `s > 0`, with `b(s) = 1/(√s max(1,s²))`.
* `Afun_continuousAt`: `A` is continuous on the slit plane.
* `Afun_sector_le`: on the sector `Re w ≥ -‖w‖/2`, `0 < ‖w‖ ≤ 2`, `A(w) ≤ 24/‖w‖`.
* `Fint_differentiableAt`, `Fint_continuousOn`: regularity in `w` and in `s`.
-/

namespace HT.R.ZP8

open Complex Real Filter Topology Set

noncomputable section

/-- The integrand. -/
def Fint (w : ℂ) (s : ℝ) : ℂ :=
  Gfun ((s : ℂ) / w ^ (1 / 2 : ℂ)) * ((s : ℂ) / (1 + w * (s : ℂ) ^ 2))

/-- `2π Re(1/√w)` up to the factor `s`. -/
def cfun (w : ℂ) : ℝ := 2 * π * (w ^ (1 / 2 : ℂ)).re / ‖w ^ (1 / 2 : ℂ)‖ ^ 2

/-- `κ = Re √w / ‖√w‖`. -/
def kfun (w : ℂ) : ℝ := (w ^ (1 / 2 : ℂ)).re / ‖w ^ (1 / 2 : ℂ)‖

def Afun (w : ℂ) : ℝ := 3 / (cfun w * Real.sqrt (cfun w) * kfun w ^ 2 * min 1 ‖w‖)

def bfun (s : ℝ) : ℝ := 1 / (Real.sqrt s * max 1 (s ^ 2))

theorem sqrt_norm_pos {w : ℂ} (hw : w ∈ slitPlane) : 0 < ‖w ^ (1 / 2 : ℂ)‖ :=
  lt_of_lt_of_le (sqrt_re_pos hw) (Complex.re_le_norm _)

theorem cfun_pos {w : ℂ} (hw : w ∈ slitPlane) : 0 < cfun w := by
  have := sqrt_re_pos hw; have := sqrt_norm_pos hw
  unfold cfun; positivity

theorem kfun_pos {w : ℂ} (hw : w ∈ slitPlane) : 0 < kfun w := by
  have := sqrt_re_pos hw; have := sqrt_norm_pos hw
  unfold kfun; positivity

theorem re_div_pos {w : ℂ} (hw : w ∈ slitPlane) {s : ℝ} (hs : 0 < s) :
    0 < ((s : ℂ) / w ^ (1 / 2 : ℂ)).re := by
  have := sqrt_re_pos hw; have := sqrt_norm_pos hw
  rw [re_div_sqrt]; positivity

theorem one_add_ne_zero {w : ℂ} (hw : w ∈ slitPlane) (s : ℝ) : 1 + w * (s : ℂ) ^ 2 ≠ 0 := by
  have h := one_add_ge1 hw s
  have hk := kfun_pos hw
  unfold kfun at hk
  intro h0
  rw [h0, norm_zero] at h
  nlinarith [sq_nonneg ((w ^ (1 / 2 : ℂ)).re / ‖w ^ (1 / 2 : ℂ)‖)]

theorem norm_Fint_le {w : ℂ} (hw : w ∈ slitPlane) {s : ℝ} (hs : 0 < s) :
    ‖Fint w s‖ ≤ Afun w * bfun s := by
  have hc := cfun_pos hw
  have hk := kfun_pos hw
  have hre := re_div_pos hw hs
  have hG := norm_Gfun_le hre
  have hRe : 2 * π * ((s : ℂ) / w ^ (1 / 2 : ℂ)).re = cfun w * s := by
    rw [re_div_sqrt]; unfold cfun; ring
  rw [hRe] at hG
  set m := min 1 ‖w‖
  have hw0 : w ≠ 0 := slitPlane_ne_zero hw
  have hm : 0 < m := lt_min one_pos (norm_pos_iff.2 hw0)
  have hM : m * max 1 (s ^ 2) ≤ max 1 (‖w‖ * s ^ 2) := by
    rcases le_total 1 (s ^ 2) with h | h
    · rw [max_eq_right h]
      exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)) (le_max_right _ _)
    · rw [max_eq_left h, mul_one]; exact le_trans (min_le_left _ _) (le_max_left _ _)
  have hden : kfun w ^ 2 * (m * max 1 (s ^ 2)) ≤ ‖1 + w * (s : ℂ) ^ 2‖ := by
    have h1 := one_add_ge1 hw s
    have h2 := one_add_ge2 hw s
    have : kfun w ^ 2 * max 1 (‖w‖ * s ^ 2) ≤ ‖1 + w * (s : ℂ) ^ 2‖ := by
      rcases le_total 1 (‖w‖ * s ^ 2) with h | h
      · rw [max_eq_right h]; exact h2
      · rw [max_eq_left h, mul_one]; exact h1
    exact le_trans (mul_le_mul_of_nonneg_left hM (by positivity)) this
  have hker : ‖(s : ℂ) / (1 + w * (s : ℂ) ^ 2)‖ ≤ s / (kfun w ^ 2 * (m * max 1 (s ^ 2))) := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    exact div_le_div_of_nonneg_left hs.le (by positivity) hden
  calc ‖Fint w s‖ = ‖Gfun ((s : ℂ) / w ^ (1 / 2 : ℂ))‖ * ‖(s : ℂ) / (1 + w * (s : ℂ) ^ 2)‖ := by
        rw [Fint, norm_mul]
    _ ≤ 3 / ((cfun w * s) * Real.sqrt (cfun w * s)) * (s / (kfun w ^ 2 * (m * max 1 (s ^ 2)))) :=
        mul_le_mul hG hker (norm_nonneg _) (by positivity)
    _ = Afun w * bfun s := by
        unfold Afun bfun
        rw [Real.sqrt_mul hc.le]
        have : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
        have : 0 < Real.sqrt (cfun w) := Real.sqrt_pos.2 hc
        field_simp
        rfl

theorem Afun_continuousAt {z : ℂ} (hz : z ∈ slitPlane) : ContinuousAt Afun z := by
  have hv : ContinuousAt (fun w : ℂ => w ^ (1 / 2 : ℂ)) z := continuousAt_cpow_const hz
  have hre : ContinuousAt (fun w : ℂ => (w ^ (1 / 2 : ℂ)).re) z :=
    Complex.continuous_re.continuousAt.comp hv
  have hno : ContinuousAt (fun w : ℂ => ‖w ^ (1 / 2 : ℂ)‖) z :=
    continuous_norm.continuousAt.comp hv
  have hn0 : ‖z ^ (1 / 2 : ℂ)‖ ≠ 0 := (sqrt_norm_pos hz).ne'
  have hc : ContinuousAt cfun z :=
    (continuousAt_const.mul hre).div (hno.pow 2) (pow_ne_zero 2 hn0)
  have hk : ContinuousAt kfun z := hre.div hno hn0
  have hm : ContinuousAt (fun w : ℂ => min 1 ‖w‖) z :=
    continuousAt_const.min continuous_norm.continuousAt
  have hden : ContinuousAt (fun w => cfun w * Real.sqrt (cfun w) * kfun w ^ 2 * min 1 ‖w‖) z :=
    ((hc.mul (Real.continuous_sqrt.continuousAt.comp hc)).mul (hk.pow 2)).mul hm
  have hpos : 0 < cfun z * Real.sqrt (cfun z) * kfun z ^ 2 * min 1 ‖z‖ := by
    have := cfun_pos hz; have := kfun_pos hz
    have : 0 < min 1 ‖z‖ := lt_min one_pos (norm_pos_iff.2 (slitPlane_ne_zero hz))
    have : 0 < Real.sqrt (cfun z) := Real.sqrt_pos.2 (cfun_pos hz)
    positivity
  exact continuousAt_const.div hden hpos.ne'

theorem Afun_sector_le {w : ℂ} (hw0 : w ≠ 0) (hs : -‖w‖ / 2 ≤ w.re) (h2 : ‖w‖ ≤ 2) :
    Afun w ≤ 24 / ‖w‖ := by
  have hw := sector_mem hw0 hs
  have hsec := sector_re hw hs
  have hv := sqrt_re_pos hw
  have hρ := sqrt_norm_pos hw
  have hρ2 := sqrt_norm_sq w
  set ρ := ‖w ^ (1 / 2 : ℂ)‖
  set r := (w ^ (1 / 2 : ℂ)).re
  have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hρle : ρ ≤ 2 := by nlinarith
  have hc1 : 1 ≤ cfun w := by
    unfold cfun
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.two_le_pi]
  have hk : 1 / 2 ≤ kfun w := by
    unfold kfun; rw [le_div_iff₀ hρ]; linarith
  have hsq : 1 ≤ Real.sqrt (cfun w) := by rw [Real.one_le_sqrt]; exact hc1
  have hm : ‖w‖ / 2 ≤ min 1 ‖w‖ := le_min (by linarith) (by linarith)
  have hD : ‖w‖ / 8 ≤ cfun w * Real.sqrt (cfun w) * kfun w ^ 2 * min 1 ‖w‖ := by
    have h1 : 1 ≤ cfun w * Real.sqrt (cfun w) := by nlinarith
    have h2 : 1 / 4 ≤ kfun w ^ 2 := by nlinarith
    calc ‖w‖ / 8 = 1 * (1 / 4) * (‖w‖ / 2) := by ring
      _ ≤ _ := by
        apply mul_le_mul (mul_le_mul h1 h2 (by norm_num) (by linarith)) hm (by positivity)
        positivity
  unfold Afun
  calc 3 / (cfun w * Real.sqrt (cfun w) * kfun w ^ 2 * min 1 ‖w‖) ≤ 3 / (‖w‖ / 8) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hD
    _ = 24 / ‖w‖ := by field_simp; ring

theorem Fint_differentiableAt {w : ℂ} (hw : w ∈ slitPlane) {s : ℝ} (hs : 0 < s) :
    DifferentiableAt ℂ (fun z => Fint z s) w := by
  have hv : DifferentiableAt ℂ (fun z : ℂ => z ^ (1 / 2 : ℂ)) w :=
    DifferentiableAt.cpow_const (f := fun z : ℂ => z) (differentiableAt_id (𝕜 := ℂ) (x := w)) hw
  have hv0 : w ^ (1 / 2 : ℂ) ≠ 0 := by
    intro h; have := sqrt_re_pos hw; rw [h, Complex.zero_re] at this; exact lt_irrefl _ this
  have hG : DifferentiableAt ℂ Gfun ((s : ℂ) / w ^ (1 / 2 : ℂ)) := Gfun_differentiableAt (re_div_pos hw hs)
  have h1 : DifferentiableAt ℂ (fun z : ℂ => (s : ℂ) / z ^ (1 / 2 : ℂ)) w :=
    (differentiableAt_const _).div hv hv0
  have h2 : DifferentiableAt ℂ (fun z : ℂ => (s : ℂ) / (1 + z * (s : ℂ) ^ 2)) w :=
    (differentiableAt_const _).div (by fun_prop) (one_add_ne_zero hw s)
  exact (hG.comp w h1).mul h2

theorem Fint_continuousOn {w : ℂ} (hw : w ∈ slitPlane) : ContinuousOn (Fint w) (Ioi 0) := by
  intro s hs
  have hs' : (0 : ℝ) < s := hs
  apply ContinuousAt.continuousWithinAt
  have hv0 : w ^ (1 / 2 : ℂ) ≠ 0 := by
    intro h; have := sqrt_re_pos hw; rw [h, Complex.zero_re] at this; exact lt_irrefl _ this
  have hG : ContinuousAt Gfun ((s : ℂ) / w ^ (1 / 2 : ℂ)) :=
    (Gfun_differentiableAt (re_div_pos hw hs')).continuousAt
  have h1 : ContinuousAt (fun t : ℝ => (t : ℂ) / w ^ (1 / 2 : ℂ)) s :=
    (Complex.continuous_ofReal.continuousAt).div continuousAt_const hv0
  have h2 : ContinuousAt (fun t : ℝ => (t : ℂ) / (1 + w * (t : ℂ) ^ 2)) s :=
    Complex.continuous_ofReal.continuousAt.div (by fun_prop) (one_add_ne_zero hw s)
  exact (hG.comp (f := fun t : ℝ => (t : ℂ) / w ^ (1 / 2 : ℂ)) h1).mul h2

end

end HT.R.ZP8

#print axioms HT.R.ZP8.norm_Fint_le
#print axioms HT.R.ZP8.Afun_continuousAt
#print axioms HT.R.ZP8.Afun_sector_le
#print axioms HT.R.ZP8.Fint_differentiableAt
#print axioms HT.R.ZP8.Fint_continuousOn
