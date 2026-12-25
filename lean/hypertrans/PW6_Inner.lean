import PW5_Outer

/-!
# PW6: the sum over `n` outside

`inner`: for `Im τ > 0`, `τ⁻² H(e(-1/(mτ))) = -(1/(4π²)) (S(-τ) - S(τ))`.
Steps: the columns of `S` (undo Abel summation for fixed `n`: `Sfun_cols`); with `z = -1/τ`,
`-kτ + n = -τ(nz + k)` and `kτ + n = -τ(nz - k)`, so column `n` of the difference is
`τ⁻² ∑_{k∈ℤ} c(k)/(nz+k)²` (`col_diff`); then the twisted Lipschitz formula `twist`.
The left side is written out: it is `slash 2 m (Hf c) τ` of `HTR6` by definition.
-/

namespace HT.R.PW

open Complex Filter Topology HT.W HT.R
open scoped Real

noncomputable section

section Inner

variable {m : ℕ} [NeZero m] (c : ZMod m → ℂ)

/-- Column `n` of `S`, before Abel summation. -/
def colv (τ : ℂ) (n : ℕ) : ℂ :=
  ∑' k : ℕ, c ((k + 1 : ℕ) : ZMod m) * (1 / (((k + 1 : ℕ) : ℂ) * τ + ((n + 1 : ℕ) : ℂ)) ^ 2)

theorem Tk_col (hc : Function.Odd c) {τ : ℂ} (hτ0 : τ ≠ 0) (n : ℕ) :
    ∑' k : ℕ, Tk c τ (k, n) = colv c τ n := by
  have h := abel0 c hc (summA hτ0 (n + 1))
  exact h.symm

theorem Sfun_cols (hc : Function.Odd c) {τ : ℂ} (hτ : τ ∈ slitPlane) :
    (Summable fun n : ℕ => colv c τ n) ∧ Sfun c τ = ∑' n : ℕ, colv c τ n := by
  have hτ0 : τ ≠ 0 := slitPlane_ne_zero hτ
  have hs := Tk_summable c hc hτ
  have hsw : Summable fun p : ℕ × ℕ => Tk c τ p.swap := hs.prod_symm
  have h1 : Summable fun n : ℕ => ∑' k : ℕ, Tk c τ (k, n) := hsw.prod
  have h2 : ∑' p : ℕ × ℕ, Tk c τ p.swap = ∑' (n : ℕ) (k : ℕ), Tk c τ (k, n) := hsw.tsum_prod
  have h3 : ∑' p : ℕ × ℕ, Tk c τ p.swap = ∑' p : ℕ × ℕ, Tk c τ p :=
    (Equiv.prodComm ℕ ℕ).tsum_eq (fun p : ℕ × ℕ => Tk c τ p)
  refine ⟨h1.congr fun n => Tk_col c hc hτ0 n, ?_⟩
  have h4 : Sfun c τ = ∑' p : ℕ × ℕ, Tk c τ p := rfl
  rw [h4, ← h3, h2]
  exact tsum_congr fun n => Tk_col c hc hτ0 n

/-- `1/(±kτ+n)²` in terms of `z = -1/τ`. -/
theorem inv_sq_flip {τ : ℂ} (hτ0 : τ ≠ 0) (N K : ℂ) :
    1 / (K * τ + N) ^ 2 = (τ ^ 2)⁻¹ * (1 / (N * (-1 / τ) + -K) ^ 2) := by
  have hz : τ * (-1 / τ) = -1 := mul_div_cancel₀ (-1) hτ0
  have e : K * τ + N = -τ * (N * (-1 / τ) + -K) := by linear_combination N * hz
  rw [e]
  generalize N * (-1 / τ) + -K = X
  ring

theorem col_diff (hc : Function.Odd c) {τ : ℂ} (hτ0 : τ ≠ 0) (n : ℕ) :
    colv c (-τ) n - colv c τ n = (τ ^ 2)⁻¹ *
      ∑' k : ℤ, c (k : ZMod m) * (1 / (((n + 1 : ℕ) : ℂ) * (-1 / τ) + (k : ℂ)) ^ 2) := by
  set w : ℂ := ((n + 1 : ℕ) : ℂ) * (-1 / τ) with hw
  have key := int_split (twist_summ c w)
  have e1 : ∑' k : ℕ, c ((((k : ℤ) + 1 : ℤ)) : ZMod m) * (1 / (w + (((k : ℤ) + 1 : ℤ) : ℂ)) ^ 2)
      = τ ^ 2 * colv c (-τ) n := by
    unfold colv
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    have hz : (((k : ℤ) + 1 : ℤ) : ZMod m) = ((k + 1 : ℕ) : ZMod m) := by push_cast; ring
    have hf := inv_sq_flip hτ0 ((n + 1 : ℕ) : ℂ) (-((k + 1 : ℕ) : ℂ))
    rw [neg_neg, neg_mul, ← mul_neg, ← hw] at hf
    rw [hz, cast_succ, hf]
    have ht : τ ^ 2 * (τ ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hτ0)
    linear_combination (-(c ((k + 1 : ℕ) : ZMod m) * (1 / (w + ((k + 1 : ℕ) : ℂ)) ^ 2))) * ht
  have e2 : ∑' k : ℕ, c ((-((k : ℤ) + 1) : ℤ) : ZMod m) * (1 / (w + ((-((k : ℤ) + 1) : ℤ) : ℂ)) ^ 2)
      = -(τ ^ 2) * colv c τ n := by
    unfold colv
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    have hz : ((-((k : ℤ) + 1) : ℤ) : ZMod m) = -((k + 1 : ℕ) : ZMod m) := by push_cast; ring
    have hf := inv_sq_flip hτ0 ((n + 1 : ℕ) : ℂ) ((k + 1 : ℕ) : ℂ)
    rw [← hw] at hf
    rw [hz, cast_neg_succ, hc ((k + 1 : ℕ) : ZMod m), hf]
    have ht : τ ^ 2 * (τ ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hτ0)
    linear_combination (c ((k + 1 : ℕ) : ZMod m) * (1 / (w + -((k + 1 : ℕ) : ℂ)) ^ 2)) * ht
  have e0 : c ((0 : ℤ) : ZMod m) * (1 / (w + ((0 : ℤ) : ℂ)) ^ 2) = 0 := by
    rw [Int.cast_zero, odd_zero c hc, zero_mul]
  have h : ∑' k : ℤ, c (k : ZMod m) * (1 / (w + (k : ℂ)) ^ 2)
      = τ ^ 2 * colv c (-τ) n + 0 + -(τ ^ 2) * colv c τ n := by
    rw [← e1, ← e2, ← e0]
    exact key
  have ht : (τ ^ 2)⁻¹ * τ ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hτ0)
  rw [h]
  linear_combination (-(colv c (-τ) n - colv c τ n)) * ht

theorem im_neg_inv {τ : ℂ} (hτ : 0 < τ.im) : 0 < (-1 / τ).im := by
  have hτ0 : τ ≠ 0 := slitPlane_ne_zero (slit_of_im hτ)
  rw [neg_div, one_div, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_pos hτ (Complex.normSq_pos.2 hτ0)

/-- One row of `H`. -/
theorem row_H {Y : ℂ} (hY : ‖Y‖ < 1) (n : ℕ) :
    ∑' l : ℕ, dT (hF c) Y (n, l) = ∑' l : ℕ, (l : ℂ) * chat c l * (Y ^ (n + 1)) ^ l := by
  have hs : Summable fun l : ℕ => dT (hF c) Y (n, l) := (hT_summable c hY).prod_factor n
  have e : ∀ l : ℕ, dT (hF c) Y (n, l)
      = (fun l : ℕ => (l : ℂ) * chat c l * (Y ^ (n + 1)) ^ l) (l + 1) := by
    intro l
    show ((l + 1 : ℕ) : ℂ) * chat c (l + 1) * Y ^ ((n + 1) * (l + 1))
      = ((l + 1 : ℕ) : ℂ) * chat c (l + 1) * (Y ^ (n + 1)) ^ (l + 1)
    rw [pow_mul]
  have hs' : Summable fun l : ℕ => (fun l : ℕ => (l : ℂ) * chat c l * (Y ^ (n + 1)) ^ l) (l + 1) :=
    hs.congr e
  have h0 : ∑' l : ℕ, (l : ℂ) * chat c l * (Y ^ (n + 1)) ^ l
      = ((0 : ℕ) : ℂ) * chat c 0 * (Y ^ (n + 1)) ^ 0
        + ∑' l : ℕ, (fun l : ℕ => (l : ℂ) * chat c l * (Y ^ (n + 1)) ^ l) (l + 1) :=
    tsum_eq_zero_add' hs'
  rw [h0, Nat.cast_zero, zero_mul, zero_mul, zero_add]
  exact tsum_congr e

/-- **The inner identity.** -/
theorem inner (hc : Function.Odd c) {τ : ℂ} (hτ : 0 < τ.im) :
    τ ^ (-((2 : ℕ) : ℤ)) * Hf c (eT (-1 / ((m : ℂ) * τ)))
      = -(1 / (4 * (π : ℂ) ^ 2)) * (Sfun c (-τ) - Sfun c τ) := by
  have hτ0 : τ ≠ 0 := slitPlane_ne_zero (slit_of_im hτ)
  have hz := im_neg_inv hτ
  have hY1 : -1 / ((m : ℂ) * τ) = (-1 / τ) / (m : ℂ) := by rw [div_div, mul_comm]
  have hzm : 0 < ((-1 / τ) / (m : ℂ)).im := by
    rw [Complex.div_natCast_im]
    exact div_pos hz (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne m)))
  set Y : ℂ := eT ((-1 / τ) / (m : ℂ)) with hYdef
  have hY : ‖Y‖ < 1 := norm_eT_lt_one hzm
  obtain ⟨r1, r2⟩ := Sfun_cols c hc (slit_of_im hτ)
  obtain ⟨r3, r4⟩ := Sfun_cols c hc (slit_neg_of_im hτ)
  -- one column
  have hcol : ∀ n : ℕ, colv c (-τ) n - colv c τ n
      = ((τ ^ 2)⁻¹ * (-(4 * (π : ℂ) ^ 2) / (m : ℂ) ^ 2)) * ∑' l : ℕ, dT (hF c) Y (n, l) := by
    intro n
    have ep : eT (((n + 1 : ℕ) : ℂ) * (-1 / τ) / (m : ℂ)) = Y ^ (n + 1) := by
      rw [hYdef, eT_pow]
      congr 1
      ring
    rw [col_diff c hc hτ0 n, twist c (im_nat_mul_pos hz n), row_H c hY n, ep]
    ring
  have hev : ev Y (hS c) = ∑' (n : ℕ) (l : ℕ), dT (hF c) Y (n, l) :=
    (ev_hS c hY).trans (hT_summable c hY).tsum_prod
  have hdiff : Sfun c (-τ) - Sfun c τ
      = ((τ ^ 2)⁻¹ * (-(4 * (π : ℂ) ^ 2) / (m : ℂ) ^ 2)) * ev Y (hS c) := by
    rw [r2, r4, ← r3.tsum_sub r1, tsum_congr hcol, tsum_mul_left, hev]
  have hzp : τ ^ (-((2 : ℕ) : ℤ)) = (τ ^ 2)⁻¹ := by rw [zpow_neg, zpow_natCast]
  rw [hdiff, hzp, hY1, ← hYdef]
  unfold Hf
  linear_combination (-((τ ^ 2)⁻¹ * ((m : ℂ) ^ 2)⁻¹ * ev Y (hS c))) * A_mul

end Inner

end

end HT.R.PW

#print axioms HT.R.PW.inner
