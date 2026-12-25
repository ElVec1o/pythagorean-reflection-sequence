import PW3_N
import PW7_H

/-!
# PW5: the sum over `k` outside

`outer`: for `Im τ > 0`, `ev (e τ) (gS c) = -(1/(4π²)) (D/τ² + S(τ) + S(-τ))`.
Steps: `g = ∑_k c(k) Lx(kτ)`; Lipschitz (`lip_split`) for each `k`; Abel summation of
`y k = Eh((k+1)τ) + Eh(-(k+1)τ)`; the rows of the double sum `S` (`Sfun_rows`).
-/

namespace HT.R.PW

open Complex Filter Topology HT.W HT.R
open scoped Real

noncomputable section

theorem im_nat_mul_pos {τ : ℂ} (hτ : 0 < τ.im) (k : ℕ) : 0 < (((k + 1 : ℕ) : ℂ) * τ).im := by
  rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
  exact mul_pos (Nat.cast_pos.2 k.succ_pos) hτ

theorem slit_of_im {τ : ℂ} (hτ : 0 < τ.im) : τ ∈ slitPlane := mem_slitPlane_iff.2 (Or.inr hτ.ne')

theorem slit_neg_of_im {τ : ℂ} (hτ : 0 < τ.im) : -τ ∈ slitPlane := by
  refine mem_slitPlane_iff.2 (Or.inr ?_)
  rw [Complex.neg_im]
  exact neg_ne_zero.2 hτ.ne'

theorem four_pi_ne : 4 * (π : ℂ) ^ 2 ≠ 0 :=
  mul_ne_zero (by norm_num) (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))

theorem A_mul : -(1 / (4 * (π : ℂ) ^ 2)) * -(4 * (π : ℂ) ^ 2) = 1 := by
  rw [neg_mul_neg, one_div, inv_mul_cancel₀ four_pi_ne]

/-- Lipschitz, solved for the exponential side. -/
theorem Lx_lip {w : ℂ} (hw : 0 < w.im) :
    Lx w = -(1 / (4 * (π : ℂ) ^ 2)) * (1 / w ^ 2 + (Eh w + Eh (-w))) := by
  rw [← add_assoc, lip_split hw, ← mul_assoc, A_mul, one_mul]

/-- One row of a double series `∑ a(k) l q^{kl}`. -/
theorem row_Lx (a : ℕ → ℂ) {τ : ℂ} (hτ : 0 < τ.im) (k : ℕ) :
    ∑' l : ℕ, dT (fun k l => a k * (l : ℂ)) (eT τ) (k, l) = a (k + 1) * Lx (((k + 1 : ℕ) : ℂ) * τ) := by
  rw [Lx_succ (im_nat_mul_pos hτ k), ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  show a (k + 1) * ((l + 1 : ℕ) : ℂ) * eT τ ^ ((k + 1) * (l + 1))
    = a (k + 1) * (((l + 1 : ℕ) : ℂ) * eT (((k + 1 : ℕ) : ℂ) * τ) ^ (l + 1))
  rw [pow_mul, eT_pow τ (k + 1), mul_assoc]

theorem Lx_summable {τ : ℂ} (hτ : 0 < τ.im) : Summable fun k : ℕ => Lx (((k + 1 : ℕ) : ℂ) * τ) := by
  have hb : ∀ k l : ℕ, ‖(fun (_k l : ℕ) => (1 : ℂ) * (l : ℂ)) k l‖ ≤ (1 : ℝ) * (l : ℝ) := by
    intro k l
    show ‖(1 : ℂ) * (l : ℂ)‖ ≤ (1 : ℝ) * (l : ℝ)
    rw [norm_mul, norm_one, Complex.norm_natCast]
  have h := (dT_summable hb (norm_eT_lt_one hτ)).prod
  refine h.congr fun k => ?_
  refine (row_Lx (fun _ => (1 : ℂ)) hτ k).trans ?_
  exact one_mul _

section Outer

variable {m : ℕ} [NeZero m] (c : ZMod m → ℂ)

/-- The rows of `S`. -/
theorem Tk_row (τ : ℂ) (k : ℕ) : ∑' n : ℕ, Tk c τ (k, n)
    = cC c (k + 1) * (Eh (((k + 1 : ℕ) : ℂ) * τ) - Eh (((k + 2 : ℕ) : ℂ) * τ)) := by
  show ∑' n : ℕ, cC c (k + 1) * (1 / (((k + 1 : ℕ) : ℂ) * τ + ((n + 1 : ℕ) : ℂ)) ^ 2
    - 1 / (((k + 2 : ℕ) : ℂ) * τ + ((n + 1 : ℕ) : ℂ)) ^ 2) = _
  rw [tsum_mul_left, (summN (((k + 1 : ℕ) : ℂ) * τ)).tsum_sub (summN (((k + 2 : ℕ) : ℂ) * τ))]
  unfold Eh
  rfl

theorem Sfun_rows (hc : Function.Odd c) {τ : ℂ} (hτ : τ ∈ slitPlane) :
    (Summable fun k : ℕ => cC c (k + 1) * (Eh (((k + 1 : ℕ) : ℂ) * τ) - Eh (((k + 2 : ℕ) : ℂ) * τ))) ∧
      Sfun c τ
        = ∑' k : ℕ, cC c (k + 1) * (Eh (((k + 1 : ℕ) : ℂ) * τ) - Eh (((k + 2 : ℕ) : ℂ) * τ)) := by
  have hs := Tk_summable c hc hτ
  have h1 : Summable fun k : ℕ => ∑' n : ℕ, Tk c τ (k, n) := hs.prod
  have h2 : Sfun c τ = ∑' (k : ℕ) (n : ℕ), Tk c τ (k, n) := hs.tsum_prod
  exact ⟨h1.congr fun k => Tk_row c τ k, h2.trans (tsum_congr fun k => Tk_row c τ k)⟩

/-- `g` as a sum over `k`. -/
theorem ev_gS_rows {τ : ℂ} (hτ : 0 < τ.im) :
    ev (eT τ) (gS c) = ∑' k : ℕ, c ((k + 1 : ℕ) : ZMod m) * Lx (((k + 1 : ℕ) : ℂ) * τ) := by
  have hq := norm_eT_lt_one hτ
  have h2 : ∑' p : ℕ × ℕ, dT (gF c) (eT τ) p = ∑' (k : ℕ) (l : ℕ), dT (gF c) (eT τ) (k, l) :=
    (gT_summable c hq).tsum_prod
  rw [ev_gS c hq, h2]
  exact tsum_congr fun k => row_Lx (fun k : ℕ => c ((k : ℕ) : ZMod m)) hτ k

/-- **The outer identity.** -/
theorem outer (hc : Function.Odd c) {τ : ℂ} (hτ : 0 < τ.im) :
    ev (eT τ) (gS c)
      = -(1 / (4 * (π : ℂ) ^ 2)) * (Dc c / τ ^ 2 + Sfun c τ + Sfun c (-τ)) := by
  have hτ0 : τ ≠ 0 := slitPlane_ne_zero (slit_of_im hτ)
  -- the inverse squares
  have hsq : Summable fun k : ℕ => 1 / (((k + 1 : ℕ) : ℂ) * τ) ^ 2 := by
    refine (summA hτ0 0).congr fun k => ?_
    rw [Nat.cast_zero, add_zero]
  -- the Abel sequence
  let y : ℕ → ℂ := fun k => Eh (((k + 1 : ℕ) : ℂ) * τ) + Eh (-(((k + 1 : ℕ) : ℂ) * τ))
  have hy : Summable y := by
    refine (((Lx_summable hτ).mul_left (-(4 * (π : ℂ) ^ 2))).sub hsq).congr fun k => ?_
    show -(4 * (π : ℂ) ^ 2) * Lx (((k + 1 : ℕ) : ℂ) * τ) - 1 / (((k + 1 : ℕ) : ℂ) * τ) ^ 2
      = Eh (((k + 1 : ℕ) : ℂ) * τ) + Eh (-(((k + 1 : ℕ) : ℂ) * τ))
    rw [← lip_split (im_nat_mul_pos hτ k)]
    ring
  have s1 : Summable fun k : ℕ => c ((k + 1 : ℕ) : ZMod m) * (1 / (((k + 1 : ℕ) : ℂ) * τ) ^ 2) :=
    summable_bdd_mul (fun k : ℕ => norm_c_le c ((k + 1 : ℕ) : ZMod m)) hsq
  have s2 : Summable fun k : ℕ => c ((k + 1 : ℕ) : ZMod m) * y k :=
    summable_bdd_mul (fun k : ℕ => norm_c_le c ((k + 1 : ℕ) : ZMod m)) hy
  -- the first part
  have h1 : ∑' k : ℕ, c ((k + 1 : ℕ) : ZMod m) * (1 / (((k + 1 : ℕ) : ℂ) * τ) ^ 2) = Dc c / τ ^ 2 := by
    unfold Dc
    rw [← tsum_div_const]
    refine tsum_congr fun k => ?_
    generalize ((k + 1 : ℕ) : ℂ) = K
    ring
  -- the second part
  have h2 : ∑' k : ℕ, c ((k + 1 : ℕ) : ZMod m) * y k = Sfun c τ + Sfun c (-τ) := by
    obtain ⟨r1, r2⟩ := Sfun_rows c hc (slit_of_im hτ)
    obtain ⟨r3, r4⟩ := Sfun_rows c hc (slit_neg_of_im hτ)
    rw [abel0 c hc hy, r2, r4, ← r1.tsum_add r3]
    refine tsum_congr fun k => ?_
    show cC c (k + 1) * ((Eh (((k + 1 : ℕ) : ℂ) * τ) + Eh (-(((k + 1 : ℕ) : ℂ) * τ)))
        - (Eh (((k + 2 : ℕ) : ℂ) * τ) + Eh (-(((k + 2 : ℕ) : ℂ) * τ))))
      = cC c (k + 1) * (Eh (((k + 1 : ℕ) : ℂ) * τ) - Eh (((k + 2 : ℕ) : ℂ) * τ))
        + cC c (k + 1) * (Eh (((k + 1 : ℕ) : ℂ) * -τ) - Eh (((k + 2 : ℕ) : ℂ) * -τ))
    rw [mul_neg, mul_neg]
    ring
  calc ev (eT τ) (gS c)
      = ∑' k : ℕ, c ((k + 1 : ℕ) : ZMod m) * Lx (((k + 1 : ℕ) : ℂ) * τ) := ev_gS_rows c hτ
    _ = ∑' k : ℕ, -(1 / (4 * (π : ℂ) ^ 2)) *
          (c ((k + 1 : ℕ) : ZMod m) * (1 / (((k + 1 : ℕ) : ℂ) * τ) ^ 2)
            + c ((k + 1 : ℕ) : ZMod m) * y k) := by
        refine tsum_congr fun k => ?_
        show _ = -(1 / (4 * (π : ℂ) ^ 2)) *
          (c ((k + 1 : ℕ) : ZMod m) * (1 / (((k + 1 : ℕ) : ℂ) * τ) ^ 2)
            + c ((k + 1 : ℕ) : ZMod m)
              * (Eh (((k + 1 : ℕ) : ℂ) * τ) + Eh (-(((k + 1 : ℕ) : ℂ) * τ))))
        rw [Lx_lip (im_nat_mul_pos hτ k)]
        ring
    _ = -(1 / (4 * (π : ℂ) ^ 2)) *
          (∑' k : ℕ, c ((k + 1 : ℕ) : ZMod m) * (1 / (((k + 1 : ℕ) : ℂ) * τ) ^ 2)
            + ∑' k : ℕ, c ((k + 1 : ℕ) : ZMod m) * y k) := by
        rw [tsum_mul_left, s1.tsum_add s2]
    _ = -(1 / (4 * (π : ℂ) ^ 2)) * (Dc c / τ ^ 2 + Sfun c τ + Sfun c (-τ)) := by
        rw [h1, h2, add_assoc]

end Outer

end

end HT.R.PW

#print axioms HT.R.PW.outer
