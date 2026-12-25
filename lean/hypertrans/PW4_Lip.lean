import PW1_Abel
import HTR0
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-!
# PW4: Lipschitz' formula in weight 2, plain and twisted

`Lx w = ∑_l l e(w)^l`, `Eh w = ∑_{n≥1} 1/(w+n)²`.
* `lipZ`: `∑_{n∈ℤ} 1/(w+n)² = -4π² Lx w` for `Im w > 0` (from the cotangent expansion; no modular-forms import);
* `lip_split`: `1/w² + Eh w + Eh (-w) = -4π² Lx w`;
* `twist`: `∑_{k∈ℤ} c(k)/(w+k)² = -(4π²/m²) ∑_l l ĉ(l) e(w/m)^l`, `ĉ(l) = chat c l = ∑_{r<m} c(r) e(rl/m)`.
-/

namespace HT.R.PW

open Complex Filter Topology HT.R
open scoped Real

noncomputable section

/-! ### `eT` -/

theorem eT_add (a b : ℂ) : eT (a + b) = eT a * eT b := by
  unfold eT
  rw [← Complex.exp_add]
  congr 1
  ring

theorem eT_pow (w : ℂ) (l : ℕ) : eT w ^ l = eT ((l : ℂ) * w) := by
  unfold eT
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

/-- `∑_l l e(w)^l`. -/
def Lx (w : ℂ) : ℂ := ∑' l : ℕ, (l : ℂ) * eT w ^ l

theorem summ_lexp {w : ℂ} (hw : 0 < w.im) : Summable fun l : ℕ => (l : ℂ) * eT w ^ l :=
  (hasSum_coe_mul_geometric_of_norm_lt_one (norm_eT_lt_one hw)).summable

theorem Lx_eq {w : ℂ} (hw : 0 < w.im) : Lx w = eT w / (1 - eT w) ^ 2 :=
  tsum_coe_mul_geometric_of_norm_lt_one (norm_eT_lt_one hw)

theorem Lx_succ {w : ℂ} (hw : 0 < w.im) :
    Lx w = ∑' l : ℕ, ((l + 1 : ℕ) : ℂ) * eT w ^ (l + 1) := by
  have h : Lx w = ((0 : ℕ) : ℂ) * eT w ^ 0 + ∑' l : ℕ, ((l + 1 : ℕ) : ℂ) * eT w ^ (l + 1) :=
    (summ_lexp hw).tsum_eq_zero_add
  rw [h, Nat.cast_zero, zero_mul, zero_add]

/-! ### Lipschitz over `ℤ` -/

theorem lipZ {w : ℂ} (hw : 0 < w.im) :
    ∑' n : ℤ, 1 / (w + (n : ℂ)) ^ 2 = -(4 * (π : ℂ) ^ 2) * Lx w := by
  have hS : ∀ x ∈ UpperHalfPlane.upperHalfPlaneSet,
      (π : ℂ) * Complex.cot ((π : ℂ) * x) = (π : ℂ) * I - 2 * (π : ℂ) * I * (1 - eT x)⁻¹ := by
    intro x hx
    have hx' : 0 < x.im := hx
    have h := pi_mul_cot_pi_q_exp (⟨x, hx'⟩ : UpperHalfPlane)
    have hg : ∑' n : ℕ, eT x ^ n = (1 - eT x)⁻¹ := tsum_geometric_of_norm_lt_one (norm_eT_lt_one hx')
    rw [← hg]
    exact h
  have hwU : w ∈ UpperHalfPlane.upperHalfPlaneSet := hw
  have h1 := iteratedDerivWithin_cot_pi_mul_eq_mul_tsum_div_pow (k := 1) le_rfl hwU
  rw [iteratedDerivWithin_one] at h1
  have h2 : derivWithin (fun x : ℂ => (π : ℂ) * Complex.cot ((π : ℂ) * x)) UpperHalfPlane.upperHalfPlaneSet w
      = derivWithin (fun x : ℂ => (π : ℂ) * I - 2 * (π : ℂ) * I * (1 - eT x)⁻¹)
          UpperHalfPlane.upperHalfPlaneSet w := derivWithin_congr hS (hS w hwU)
  have hne : 1 - eT w ≠ 0 := by
    intro h
    have h' := norm_eT_lt_one hw
    rw [← sub_eq_zero.1 h, norm_one] at h'
    exact lt_irrefl _ h'
  have hi : HasDerivAt (fun x : ℂ => (1 - eT x)⁻¹) (-(-(2 * (π : ℂ) * I * eT w)) / (1 - eT w) ^ 2) w :=
    ((hasDerivAt_eT w).const_sub 1).inv hne
  have h3 : HasDerivAt (fun x : ℂ => (π : ℂ) * I - 2 * (π : ℂ) * I * (1 - eT x)⁻¹)
      (-(2 * (π : ℂ) * I * (-(-(2 * (π : ℂ) * I * eT w)) / (1 - eT w) ^ 2))) w :=
    (hi.const_mul (2 * (π : ℂ) * I)).const_sub ((π : ℂ) * I)
  rw [h2, derivWithin_of_isOpen UpperHalfPlane.isOpen_upperHalfPlaneSet hwU, h3.deriv] at h1
  have h4 : -(2 * (π : ℂ) * I * (-(-(2 * (π : ℂ) * I * eT w)) / (1 - eT w) ^ 2))
      = -(∑' n : ℤ, 1 / (w + (n : ℂ)) ^ 2) := by
    rw [h1]
    simp
  rw [Lx_eq hw]
  linear_combination h4 + (4 * (π : ℂ) ^ 2 * (eT w / (1 - eT w) ^ 2)) * Complex.I_sq

/-! ### Summability -/

theorem summZ (w : ℂ) : Summable fun n : ℤ => 1 / (w + (n : ℂ)) ^ 2 := by
  refine (EisensteinSeries.linear_right_summable w 1 (k := 2) le_rfl).congr fun n => ?_
  rw [Int.cast_one, one_mul, one_div, zpow_ofNat]

theorem inj_succ : Function.Injective fun n : ℕ => (n : ℤ) + 1 := by
  intro a b h
  have h' : (a : ℤ) + 1 = (b : ℤ) + 1 := h
  omega

theorem inj_neg_succ : Function.Injective fun n : ℕ => -((n : ℤ) + 1) := by
  intro a b h
  have h' : -((a : ℤ) + 1) = -((b : ℤ) + 1) := h
  omega

theorem cast_succ (n : ℕ) : (((n : ℤ) + 1 : ℤ) : ℂ) = ((n + 1 : ℕ) : ℂ) := by
  simp

theorem cast_neg_succ (n : ℕ) : ((-((n : ℤ) + 1) : ℤ) : ℂ) = -((n + 1 : ℕ) : ℂ) := by
  rw [Int.cast_neg, cast_succ]

theorem summN (w : ℂ) : Summable fun n : ℕ => 1 / (w + ((n + 1 : ℕ) : ℂ)) ^ 2 := by
  have h := (summZ w).comp_injective inj_succ
  refine h.congr fun n => ?_
  show 1 / (w + (((n : ℤ) + 1 : ℤ) : ℂ)) ^ 2 = 1 / (w + ((n + 1 : ℕ) : ℂ)) ^ 2
  rw [cast_succ]

theorem summA {z : ℂ} (hz : z ≠ 0) (d : ℕ) :
    Summable fun k : ℕ => 1 / (((k + 1 : ℕ) : ℂ) * z + (d : ℂ)) ^ 2 := by
  have h := (EisensteinSeries.linear_left_summable hz (d : ℤ) (k := 2) le_rfl).comp_injective inj_succ
  refine h.congr fun k => ?_
  show ((((((k : ℤ) + 1 : ℤ) : ℂ) * z + ((d : ℤ) : ℂ)) ^ (2 : ℤ))⁻¹)
    = 1 / (((k + 1 : ℕ) : ℂ) * z + (d : ℂ)) ^ 2
  rw [cast_succ, Int.cast_natCast, one_div, zpow_ofNat]

/-! ### Splitting a sum over `ℤ` -/

/-- `∑_{n≥1} 1/(w+n)²`. -/
def Eh (w : ℂ) : ℂ := ∑' n : ℕ, 1 / (w + ((n + 1 : ℕ) : ℂ)) ^ 2

theorem int_split {f : ℤ → ℂ} (hf : Summable f) :
    ∑' n : ℤ, f n = ∑' n : ℕ, f ((n : ℤ) + 1) + f 0 + ∑' n : ℕ, f (-((n : ℤ) + 1)) :=
  tsum_of_add_one_of_neg_add_one (hf.comp_injective inj_succ) (hf.comp_injective inj_neg_succ)

theorem lip_split {w : ℂ} (hw : 0 < w.im) :
    1 / w ^ 2 + Eh w + Eh (-w) = -(4 * (π : ℂ) ^ 2) * Lx w := by
  have key := int_split (summZ w)
  have e1 : ∑' n : ℕ, 1 / (w + (((n : ℤ) + 1 : ℤ) : ℂ)) ^ 2 = Eh w :=
    tsum_congr fun n => by rw [cast_succ]
  have e2 : ∑' n : ℕ, 1 / (w + ((-((n : ℤ) + 1) : ℤ) : ℂ)) ^ 2 = Eh (-w) :=
    tsum_congr fun n => by
      rw [cast_neg_succ]
      have : (w + -((n + 1 : ℕ) : ℂ)) ^ 2 = (-w + ((n + 1 : ℕ) : ℂ)) ^ 2 := by ring
      rw [this]
  have e0 : 1 / (w + ((0 : ℤ) : ℂ)) ^ 2 = 1 / w ^ 2 := by rw [Int.cast_zero, add_zero]
  rw [← lipZ hw]
  refine Eq.trans ?_ key.symm
  show 1 / w ^ 2 + Eh w + Eh (-w) = ∑' n : ℕ, 1 / (w + (((n : ℤ) + 1 : ℤ) : ℂ)) ^ 2
    + 1 / (w + ((0 : ℤ) : ℂ)) ^ 2 + ∑' n : ℕ, 1 / (w + ((-((n : ℤ) + 1) : ℤ) : ℂ)) ^ 2
  rw [e1, e2, e0]
  ring

/-! ### The twisted form -/

section Twist

variable {m : ℕ} [NeZero m] (c : ZMod m → ℂ)

/-- `ĉ(l) = ∑_{0 ≤ r < m} c(r) e(r l/m)`. -/
def chat (l : ℕ) : ℂ := ∑ r ∈ Finset.range m, c ((r : ℕ) : ZMod m) * eT ((r : ℂ) * (l : ℂ) / (m : ℂ))

theorem twist_summ (w : ℂ) : Summable fun k : ℤ => c (k : ZMod m) * (1 / (w + (k : ℂ)) ^ 2) :=
  summable_bdd_mul (fun k : ℤ => norm_c_le c (k : ZMod m)) (summZ w)

theorem im_div_pos {w : ℂ} (hw : 0 < w.im) (r : ℕ) : 0 < ((w + (r : ℂ)) / (m : ℂ)).im := by
  rw [Complex.div_natCast_im, Complex.add_im, Complex.natCast_im, add_zero]
  exact div_pos hw (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne m)))

theorem eT_shift (w : ℂ) (r l : ℕ) : eT ((w + (r : ℂ)) / (m : ℂ)) ^ l
    = eT (w / (m : ℂ)) ^ l * eT ((r : ℂ) * (l : ℂ) / (m : ℂ)) := by
  rw [eT_pow, eT_pow, ← eT_add]
  congr 1
  ring

/-- One residue class. -/
theorem twist_res {w : ℂ} (hw : 0 < w.im) (r : ℕ) :
    ∑' j : ℤ, c ((j * (m : ℤ) + (r : ℤ) : ℤ) : ZMod m)
        * (1 / (w + ((j * (m : ℤ) + (r : ℤ) : ℤ) : ℂ)) ^ 2)
      = ∑' l : ℕ, -(4 * (π : ℂ) ^ 2) / (m : ℂ) ^ 2 * c ((r : ℕ) : ZMod m)
          * ((l : ℂ) * eT ((w + (r : ℂ)) / (m : ℂ)) ^ l) := by
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  have ha : ∀ j : ℤ, c ((j * (m : ℤ) + (r : ℤ) : ℤ) : ZMod m)
      * (1 / (w + ((j * (m : ℤ) + (r : ℤ) : ℤ) : ℂ)) ^ 2)
      = c ((r : ℕ) : ZMod m) * (1 / (m : ℂ) ^ 2) * (1 / ((w + (r : ℂ)) / (m : ℂ) + (j : ℂ)) ^ 2) := by
    intro j
    have hc1 : ((j * (m : ℤ) + (r : ℤ) : ℤ) : ZMod m) = ((r : ℕ) : ZMod m) := by simp
    have h : (m : ℂ) * ((w + (r : ℂ)) / (m : ℂ)) = w + (r : ℂ) := mul_div_cancel₀ _ hm
    have hc2 : w + ((j * (m : ℤ) + (r : ℤ) : ℤ) : ℂ)
        = (m : ℂ) * ((w + (r : ℂ)) / (m : ℂ) + (j : ℂ)) := by
      push_cast
      linear_combination (-1 : ℂ) * h
    rw [hc1, hc2]
    generalize (w + (r : ℂ)) / (m : ℂ) + (j : ℂ) = X
    ring
  rw [tsum_congr ha, tsum_mul_left, lipZ (im_div_pos hw r), tsum_mul_left]
  unfold Lx
  ring

/-- **The twisted Lipschitz formula.** -/
theorem twist {w : ℂ} (hw : 0 < w.im) :
    ∑' k : ℤ, c (k : ZMod m) * (1 / (w + (k : ℂ)) ^ 2)
      = -(4 * (π : ℂ) ^ 2) / (m : ℂ) ^ 2 * ∑' l : ℕ, (l : ℂ) * chat c l * eT (w / (m : ℂ)) ^ l := by
  let f : ℤ → ℂ := fun k => c (k : ZMod m) * (1 / (w + (k : ℂ)) ^ 2)
  have hf : Summable f := twist_summ c w
  let e : Fin m × ℤ ≃ ℤ := (Equiv.prodComm (Fin m) ℤ).trans (Int.divModEquiv m).symm
  have he : ∀ (r : Fin m) (j : ℤ), e (r, j) = j * (m : ℤ) + ((r : ℕ) : ℤ) := fun _ _ => rfl
  have h1 : ∑' p : Fin m × ℤ, f (e p) = ∑' k : ℤ, f k := e.tsum_eq f
  have hfe : Summable fun p : Fin m × ℤ => f (e p) := (Equiv.summable_iff (f := f) e).2 hf
  have h2 : ∑' p : Fin m × ℤ, f (e p) = ∑ r : Fin m, ∑' j : ℤ, f (e (r, j)) := by
    rw [hfe.tsum_prod, tsum_fintype]
  have h3 : ∀ r : Fin m, ∑' j : ℤ, f (e (r, j))
      = ∑' l : ℕ, -(4 * (π : ℂ) ^ 2) / (m : ℂ) ^ 2 * c (((r : ℕ) : ℕ) : ZMod m)
          * ((l : ℂ) * eT ((w + (((r : ℕ) : ℕ) : ℂ)) / (m : ℂ)) ^ l) := by
    intro r
    exact (tsum_congr fun j : ℤ => congrArg f (he r j)).trans (twist_res c hw (r : ℕ))
  have hs : ∀ r ∈ (Finset.univ : Finset (Fin m)), Summable fun l : ℕ =>
      -(4 * (π : ℂ) ^ 2) / (m : ℂ) ^ 2 * c (((r : ℕ) : ℕ) : ZMod m)
          * ((l : ℂ) * eT ((w + (((r : ℕ) : ℕ) : ℂ)) / (m : ℂ)) ^ l) :=
    fun r _ => (summ_lexp (im_div_pos hw (r : ℕ))).mul_left _
  refine h1.symm.trans (h2.trans ((Finset.sum_congr rfl fun r _ => h3 r).trans ?_))
  rw [← Summable.tsum_finsetSum hs, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have h5 : chat c l = ∑ r : Fin m, c (((r : ℕ) : ℕ) : ZMod m)
      * eT ((((r : ℕ) : ℕ) : ℂ) * (l : ℂ) / (m : ℂ)) :=
    Finset.sum_range (fun r : ℕ => c ((r : ℕ) : ZMod m) * eT ((r : ℂ) * (l : ℂ) / (m : ℂ)))
  have h6 : -(4 * (π : ℂ) ^ 2) / (m : ℂ) ^ 2 * ((l : ℂ) * chat c l * eT (w / (m : ℂ)) ^ l)
      = (-(4 * (π : ℂ) ^ 2) / (m : ℂ) ^ 2 * (l : ℂ) * eT (w / (m : ℂ)) ^ l) * chat c l := by ring
  rw [h6, h5, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [eT_shift]
  ring

end Twist

end

end HT.R.PW

#print axioms HT.R.PW.lipZ
#print axioms HT.R.PW.lip_split
#print axioms HT.R.PW.twist
