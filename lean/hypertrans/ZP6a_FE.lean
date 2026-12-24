import ZP5d_Shift
import ZP4d_MB

/-!
# ZP6a: the functional equation on `Re s = -1/2`

With `w = 3/2 + it` and `s = 1 - w`, `riemannZeta_one_sub` and `Γ(w)Γ(1-w) = π/sin πw` give
`Γ(s) ζ(s)² (2πx)^{-s} = cot(πw/2) x⁻¹ Γ(w) ζ(w)² (2π/x)^{-w}`, and
`cot(πw/2) = -i + e^{iπw/2}/sin(πw/2)`.  The `-i` part is `-i x⁻¹ · 2π G(1/x)` by MB1 on the line `3/2`.

`G_split`: for `x > 0`,
`G(x) = 1/4 + (γ - log 2πx)/(2πx) - (i/x) G(1/x) + Rterm x`, with
`Rterm x = (1/2π) ∫ x⁻¹ e^{iπw/2}/sin(πw/2) Γ(w) ζ(w)² (2π/x)^{-w} dt`.
-/

namespace HT.R.ZP6

open Complex Real Set Filter Topology MeasureTheory HT.R.ZP HT.R.ZP4 HT.R.ZP5

noncomputable section

/-- `e^{iπw/2} / sin(πw/2)`. -/
def Ew (w : ℂ) : ℂ := Complex.exp ((π * w / 2) * I) / Complex.sin (π * w / 2)

/-- The remainder integrand on `Re w = 3/2`. -/
def Rint (x t : ℝ) : ℂ := (x : ℂ)⁻¹ * Ew (((3/2 : ℝ) : ℂ) + t * I) * MBline (3/2) (1/x) t

def Rterm (x : ℝ) : ℂ := (1 / (2 * π)) * ∫ t : ℝ, Rint x t

theorem sin_ne {t : ℝ} : Complex.sin (π * (((3/2 : ℝ) : ℂ) + t * I) / 2) ≠ 0 := by
  rw [Ne, Complex.sin_eq_zero_iff]
  rintro ⟨k, hk⟩
  have := congrArg Complex.re hk
  simp at this
  have h2 : ((4 * k : ℤ) : ℝ) = 3 := by
    push_cast
    have hp := Real.pi_pos
    field_simp at this
    nlinarith
  have : 4 * k = 3 := by exact_mod_cast h2
  omega

theorem cos_ne {t : ℝ} : Complex.cos (π * (((3/2 : ℝ) : ℂ) + t * I) / 2) ≠ 0 := by
  rw [Ne, Complex.cos_eq_zero_iff]
  rintro ⟨k, hk⟩
  have := congrArg Complex.re hk
  simp at this
  have h2 : ((4 * k : ℤ) : ℝ) = 1 := by
    push_cast
    have hp := Real.pi_pos
    field_simp at this
    nlinarith
  have : 4 * k = 1 := by exact_mod_cast h2
  omega

theorem cpow_combine {x : ℝ} (hx : 0 < x) (w : ℂ) :
    ((2 * π : ℂ) ^ (-w)) ^ 2 * (((2 * π * x : ℝ) : ℂ) ^ (-(1 - w))) =
      ((2 * π : ℂ))⁻¹ * (x : ℂ)⁻¹ * (((2 * π * (1 / x) : ℝ) : ℂ) ^ (-w)) := by
  have hp : (0 : ℝ) < 2 * π := by positivity
  have e0 : (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) := by push_cast; ring
  rw [e0, cpow_def_of_ne_zero (ofReal_ne_zero.mpr hp.ne'),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr (by positivity)),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr (by positivity)),
    ← ofReal_log hp.le, ← ofReal_log (by positivity), ← ofReal_log (by positivity),
    Real.log_mul hp.ne' hx.ne', Real.log_mul hp.ne' (by positivity), one_div, Real.log_inv]
  have e1 : ((2 * π : ℝ) : ℂ)⁻¹ = Complex.exp (-(Real.log (2 * π) : ℂ)) := by
    rw [Complex.exp_neg, ← ofReal_exp, Real.exp_log hp]
  have e2 : (x : ℂ)⁻¹ = Complex.exp (-(Real.log x : ℂ)) := by
    rw [Complex.exp_neg, ← ofReal_exp, Real.exp_log hx]
  rw [e1, e2, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The pointwise functional-equation split on the left line (at height `-t`). -/
theorem left_eq {x : ℝ} (hx : 0 < x) (t : ℝ) :
    Fx (2 * π * x) (((-1/2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I) =
      -I * (x : ℂ)⁻¹ * MBline (3/2) (1/x) t + Rint x t := by
  set w : ℂ := ((3/2 : ℝ) : ℂ) + t * I with hw
  have hs : ((-1/2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I = 1 - w := by
    apply Complex.ext <;> simp [w] <;> norm_num
  have hwre : w.re = 3/2 := by simp [w]
  have hw1 : ∀ n : ℕ, w ≠ -n := fun n h => by
    have := congrArg Complex.re h; rw [hwre] at this; simp at this
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hw2 : w ≠ 1 := fun h => by have := congrArg Complex.re h; rw [hwre] at this; norm_num at this
  have hG : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by rw [hwre]; norm_num)
  have hS := sin_ne (t := t)
  have hC := cos_ne (t := t)
  rw [← hw] at hS hC
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hGG := Complex.Gamma_mul_Gamma_one_sub w
  have hsin2 : Complex.sin (π * w) = 2 * Complex.sin (π * w / 2) * Complex.cos (π * w / 2) := by
    rw [← Complex.sin_two_mul]; ring_nf
  have hexp : Complex.exp ((π * w / 2) * I) = Complex.cos (π * w / 2) + Complex.sin (π * w / 2) * I :=
    Complex.exp_mul_I _
  have hMB : MBline (3/2) (1/x) t =
      Complex.Gamma w * riemannZeta w ^ 2 * (((2 * π * (1 / x) : ℝ) : ℂ) ^ (-w)) := rfl
  have hR : Rint x t = (x : ℂ)⁻¹ * Ew w * MBline (3/2) (1/x) t := rfl
  rw [hR, hMB, Ew, hexp, Fx, hs, riemannZeta_one_sub hw1 hw2]
  have key : Complex.Gamma (1 - w) * (2 * (2 * π : ℂ) ^ (-w) * Complex.Gamma w * Complex.cos (π * w / 2) *
      riemannZeta w) ^ 2 * (((2 * π * x : ℝ) : ℂ) ^ (-(1 - w))) =
      4 * (Complex.Gamma w * Complex.Gamma (1 - w)) * Complex.Gamma w * Complex.cos (π * w / 2) ^ 2 *
        riemannZeta w ^ 2 * (((2 * π : ℂ) ^ (-w)) ^ 2 * (((2 * π * x : ℝ) : ℂ) ^ (-(1 - w)))) := by ring
  rw [key, hGG, cpow_combine hx, hsin2]
  field_simp
  ring_nf

theorem MBline_eq_Fx (c x y : ℝ) : MBline c x y = Fx (2 * π * x) ((c : ℂ) + y * I) := rfl

/-- **ZP6a**. -/
theorem G_split {x : ℝ} (hx : 0 < x) :
    HT.R.ZP8.Gfun x = 1 / 4 + ((Real.eulerMascheroniConstant : ℂ) - Real.log (2 * π * x)) / (2 * π * x)
      + (-I / x) * HT.R.ZP8.Gfun (1 / x : ℝ) + Rterm x := by
  have hX : 0 < 2 * π * x := by positivity
  have hx' : 0 < 1 / x := by positivity
  have h2 := Gfun_eq_MB (c := 2) (by norm_num) hx
  have h32 := Gfun_eq_MB (c := 3/2) (by norm_num) hx'
  have hshift := mb_shift hX
  have hL : ∫ y : ℝ, Fx (2 * π * x) (((-1/2 : ℝ) : ℂ) + y * I) =
      -I * (x : ℂ)⁻¹ * (∫ t : ℝ, MBline (3/2) (1/x) t) + ∫ t : ℝ, Rint x t := by
    rw [← integral_neg_eq_self]
    have hA : Integrable fun t => -I * (x : ℂ)⁻¹ * MBline (3/2) (1/x) t :=
      (integrable_MBline (by norm_num) hx').const_mul _
    have hF : Integrable fun t : ℝ => Fx (2 * π * x) (((-1/2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I) :=
      (integrable_vert hX (c := -1/2) (Or.inl rfl)).comp_neg
    have hB : Integrable fun t => Rint x t := by
      refine (hF.sub hA).congr (Eventually.of_forall fun t => ?_)
      simp only [Pi.sub_apply]; rw [left_eq hx t]; ring
    simp only [left_eq hx]
    rw [integral_add hA hB, integral_const_mul]
  have e2 : (∫ y : ℝ, Complex.Gamma ((2 : ℝ) + y * I) * riemannZeta ((2 : ℝ) + y * I) ^ 2 *
      ((2 * π * x : ℝ) : ℂ) ^ (-((2 : ℝ) + y * I))) = ∫ y : ℝ, Fx (2 * π * x) (((2 : ℝ) : ℂ) + y * I) := rfl
  have e32 : (∫ y : ℝ, Complex.Gamma ((3/2 : ℝ) + y * I) * riemannZeta ((3/2 : ℝ) + y * I) ^ 2 *
      ((2 * π * (1/x) : ℝ) : ℂ) ^ (-((3/2 : ℝ) + y * I))) = ∫ t : ℝ, MBline (3/2) (1/x) t := rfl
  rw [e2] at h2
  rw [e32] at h32
  rw [h2, hshift, hL, h32, Rterm]
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  push_cast
  field_simp
  ring

end

end HT.R.ZP6

#print axioms HT.R.ZP6.left_eq
#print axioms HT.R.ZP6.G_split
