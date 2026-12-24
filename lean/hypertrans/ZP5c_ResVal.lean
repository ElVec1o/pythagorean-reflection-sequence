import ZP5b_Resid
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.Harmonic.GammaDeriv

/-!
# ZP5c: the residues

`φ(0) = Γ(1) E(0)² = ζ(0)² = 1/4` and, using `Γ'(2) = 1 - γ`, `E'(1) = γ` (from
`tendsto_riemannZeta_sub_one_div`), `φ'(1) - φ(1) = (γ - log X)/X`.
-/

namespace HT.R.ZP5

open Complex Real Set Filter Topology HT.R.ZP

noncomputable section

theorem Ez_one : Ez 1 = 1 := by simp [Ez]

theorem hasDerivAt_Ez : HasDerivAt Ez (Real.eulerMascheroniConstant : ℂ) 1 := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine tendsto_riemannZeta_sub_one_div.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs1 : s ≠ 1 := hs
  have h1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  rw [slope_def_field, Ez_of_ne hs1, Ez_one]
  field_simp

theorem resid0 (X : ℝ) : phi X 0 = 1 / 4 := by
  rw [phi, Ez_of_ne (by norm_num), riemannZeta_zero]
  simp
  norm_num

theorem resid1 {X : ℝ} (hX : 0 < X) :
    deriv (phi X) 1 - phi X 1 = ((Real.eulerMascheroniConstant : ℂ) - Real.log X) / X := by
  have hXc : (X : ℂ) ≠ 0 := ofReal_ne_zero.mpr hX.ne'
  have hG0 := Complex.hasDerivAt_Gamma_nat 1
  have hh : ((harmonic 1 : ℚ) : ℂ) = 1 := by simp [harmonic]
  simp only [Nat.factorial_one, Nat.cast_one, hh, one_mul] at hG0
  have hG : HasDerivAt (fun s : ℂ => Complex.Gamma (s + 1)) (-(Real.eulerMascheroniConstant : ℂ) + 1) 1 :=
    hG0.comp_add_const 1 1
  have hp : HasDerivAt (fun s : ℂ => (X : ℂ) ^ (-s)) ((X : ℂ) ^ (-(1 : ℂ)) * Complex.log X * (-1)) 1 :=
    (hasDerivAt_id (1 : ℂ)).neg.const_cpow (Or.inl hXc)
  have hE := hasDerivAt_Ez.pow 2
  have hphi := (hG.mul hp).mul hE
  have hd := hphi.deriv
  have e : (((fun s : ℂ => Complex.Gamma (s + 1)) * fun s : ℂ => (X : ℂ) ^ (-s)) * Ez ^ 2) = phi X := rfl
  rw [e] at hd
  simp only [Pi.mul_apply, Pi.pow_apply] at hd
  have hG2 : Complex.Gamma (1 + 1) = 1 := by
    have := Complex.Gamma_nat_eq_factorial 1
    simpa using this
  rw [hd, phi, hG2, Ez_one, cpow_neg_one, ← ofReal_log hX.le]
  simp only [one_pow, Nat.cast_ofNat]
  field_simp
  ring

end

end HT.R.ZP5

#print axioms HT.R.ZP5.resid0
#print axioms HT.R.ZP5.resid1
