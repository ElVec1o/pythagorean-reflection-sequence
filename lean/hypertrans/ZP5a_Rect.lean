import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# ZP5a: rectangle integrals of the principal parts

For the rectangle `[σ₁, σ₂] × [-T, T]` define the boundary integral `rectInt f σ₁ σ₂ T`
(the left-hand side of Mathlib's `Complex.integral_boundary_rect_eq_zero_of_differentiableOn`).

* `rectInt_eq_zero`: Cauchy–Goursat in this notation.
* `rectInt_inv`: `∮ (s - a)⁻¹ = 2πi` for real `σ₁ < a < σ₂`, `T > 0` (primitive `log(s - a)` on three edges,
  `log(a - s)` on the left edge).
* `rectInt_inv_sq`: `∮ ((s - a)²)⁻¹ = 0` (primitive `-(s - a)⁻¹`).
-/

namespace HT.R.ZP5

open Complex Real Set MeasureTheory intervalIntegral
open scoped Interval

noncomputable section

/-- Boundary integral over the rectangle `[σ₁, σ₂] × [-T, T]` (positively oriented). -/
def rectInt (f : ℂ → ℂ) (σ₁ σ₂ T : ℝ) : ℂ :=
  (∫ x : ℝ in σ₁..σ₂, f (x + ((-T : ℝ) : ℂ) * I)) - (∫ x : ℝ in σ₁..σ₂, f (x + (T : ℂ) * I)) +
    I • (∫ y : ℝ in (-T)..T, f ((σ₂ : ℂ) + y * I)) - I • (∫ y : ℝ in (-T)..T, f ((σ₁ : ℂ) + y * I))

theorem rectInt_eq_zero (f : ℂ → ℂ) (σ₁ σ₂ T : ℝ)
    (H : DifferentiableOn ℂ f ([[σ₁, σ₂]] ×ℂ [[-T, T]])) : rectInt f σ₁ σ₂ T = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    ((σ₁ : ℂ) + ((-T : ℝ) : ℂ) * I) ((σ₂ : ℂ) + (T : ℂ) * I) (by simpa using H)
  simpa [rectInt] using h

/-- FTC along a straight path with constant velocity `c`. -/
theorem ftc_path {F F' : ℂ → ℂ} {g : ℝ → ℂ} {c : ℂ} {a b : ℝ} (hg : ∀ t, HasDerivAt g c t)
    (hF : ∀ t ∈ [[a, b]], HasDerivAt F (F' (g t)) (g t))
    (hcont : ContinuousOn (fun t => F' (g t)) [[a, b]]) :
    ∫ t in a..b, F' (g t) * c = F (g b) - F (g a) := by
  refine integral_eq_sub_of_hasDerivAt (f := fun t => F (g t)) (f' := fun t => F' (g t) * c) (fun t ht => ?_) ((hcont.mul continuousOn_const).intervalIntegrable)
  exact (hF t ht).comp t (hg t)

theorem hasDerivAt_hpath (d : ℂ) (t : ℝ) : HasDerivAt (fun x : ℝ => (x : ℂ) + d) 1 t := by
  simpa using ((hasDerivAt_id t).ofReal_comp).add_const d

theorem hasDerivAt_vpath (d : ℂ) (t : ℝ) : HasDerivAt (fun y : ℝ => d + (y : ℂ) * I) I t := by
  simpa using (((hasDerivAt_id t).ofReal_comp).mul_const I).const_add d

theorem log_neg_of_im_pos {v : ℂ} (h : 0 < v.im) : Complex.log (-v) = Complex.log v - π * I := by
  apply Complex.ext <;> simp [log_re, log_im, norm_neg, arg_neg_eq_arg_sub_pi_of_im_pos h]

theorem log_neg_of_im_neg {v : ℂ} (h : v.im < 0) : Complex.log (-v) = Complex.log v + π * I := by
  apply Complex.ext <;> simp [log_re, log_im, norm_neg, arg_neg_eq_arg_add_pi_of_im_neg h]

theorem cont_inv_path {a : ℂ} {g : ℝ → ℂ} (hg : Continuous g) {S : Set ℝ} (h : ∀ t ∈ S, g t - a ≠ 0) :
    ContinuousOn (fun t => (g t - a)⁻¹) S :=
  ((hg.sub continuous_const).continuousOn).inv₀ h

theorem rectInt_inv {σ₁ σ₂ a T : ℝ} (h1 : σ₁ < a) (h2 : a < σ₂) (hT : 0 < T) :
    rectInt (fun s => (s - a)⁻¹) σ₁ σ₂ T = 2 * π * I := by
  have hTc : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  -- the four edges
  have hB : ∫ x : ℝ in σ₁..σ₂, ((x : ℂ) + ((-T : ℝ) : ℂ) * I - a)⁻¹ =
      Complex.log ((σ₂ : ℂ) + ((-T : ℝ) : ℂ) * I - a) - Complex.log ((σ₁ : ℂ) + ((-T : ℝ) : ℂ) * I - a) := by
    have := ftc_path (F := fun s => Complex.log (s - a)) (F' := fun s => (s - a)⁻¹)
      (g := fun x : ℝ => (x : ℂ) + ((-T : ℝ) : ℂ) * I) (c := 1) (a := σ₁) (b := σ₂)
      (hasDerivAt_hpath _) (fun t _ => ?_) (cont_inv_path (by fun_prop) (fun t _ => ?_))
    · simpa using this
    · refine ((hasDerivAt_id _).sub_const (a : ℂ)).clog ?_ |>.congr_deriv (by simp)
      rw [mem_slitPlane_iff]; right; simp; exact hT.ne'
    · intro h0; have := congrArg Complex.im h0; simp at this; exact hT.ne' this
  have hTp : ∫ x : ℝ in σ₁..σ₂, ((x : ℂ) + (T : ℂ) * I - a)⁻¹ =
      Complex.log ((σ₂ : ℂ) + (T : ℂ) * I - a) - Complex.log ((σ₁ : ℂ) + (T : ℂ) * I - a) := by
    have := ftc_path (F := fun s => Complex.log (s - a)) (F' := fun s => (s - a)⁻¹)
      (g := fun x : ℝ => (x : ℂ) + (T : ℂ) * I) (c := 1) (a := σ₁) (b := σ₂)
      (hasDerivAt_hpath _) (fun t _ => ?_) (cont_inv_path (by fun_prop) (fun t _ => ?_))
    · simpa using this
    · refine ((hasDerivAt_id _).sub_const (a : ℂ)).clog ?_ |>.congr_deriv (by simp)
      rw [mem_slitPlane_iff]; right; simp; exact hT.ne'
    · intro h0; have := congrArg Complex.im h0; simp at this; exact hT.ne' this
  have hR : I • ∫ y : ℝ in (-T)..T, ((σ₂ : ℂ) + y * I - a)⁻¹ =
      Complex.log ((σ₂ : ℂ) + (T : ℂ) * I - a) - Complex.log ((σ₂ : ℂ) + ((-T : ℝ) : ℂ) * I - a) := by
    have := ftc_path (F := fun s => Complex.log (s - a)) (F' := fun s => (s - a)⁻¹)
      (g := fun y : ℝ => (σ₂ : ℂ) + (y : ℂ) * I) (c := I) (a := -T) (b := T)
      (hasDerivAt_vpath _) (fun t _ => ?_) (cont_inv_path (by fun_prop) (fun t _ => ?_))
    · rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
      simp only [mul_comm I] at this ⊢
      simpa using this
    · refine ((hasDerivAt_id _).sub_const (a : ℂ)).clog ?_ |>.congr_deriv (by simp)
      rw [mem_slitPlane_iff]; left; simp; linarith
    · intro h0; have := congrArg Complex.re h0; simp at this; linarith
  have hL : I • ∫ y : ℝ in (-T)..T, ((σ₁ : ℂ) + y * I - a)⁻¹ =
      Complex.log (a - ((σ₁ : ℂ) + (T : ℂ) * I)) - Complex.log (a - ((σ₁ : ℂ) + ((-T : ℝ) : ℂ) * I)) := by
    have := ftc_path (F := fun s => Complex.log (a - s)) (F' := fun s => (s - a)⁻¹)
      (g := fun y : ℝ => (σ₁ : ℂ) + (y : ℂ) * I) (c := I) (a := -T) (b := T)
      (hasDerivAt_vpath _) (fun t _ => ?_) (cont_inv_path (by fun_prop) (fun t _ => ?_))
    · rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
      simp only [mul_comm I] at this ⊢
      simpa using this
    · have hne : (σ₁ : ℂ) + (t : ℂ) * I - a ≠ 0 := by
        intro h0; have := congrArg Complex.re h0; simp at this; linarith
      refine ((hasDerivAt_const _ (a : ℂ)).sub (hasDerivAt_id _)).clog ?_ |>.congr_deriv ?_
      · rw [mem_slitPlane_iff]; left; simp; linarith
      · show (0 - 1) / ((a:ℂ) - ((σ₁ : ℂ) + (t : ℂ) * I)) = _
        rw [show (a : ℂ) - ((σ₁ : ℂ) + (t : ℂ) * I) = -((σ₁ : ℂ) + (t : ℂ) * I - a) by ring]
        field_simp
        ring
    · intro h0; have := congrArg Complex.re h0; simp at this; linarith
  have hfun : rectInt (fun s => (s - a)⁻¹) σ₁ σ₂ T =
      (∫ x : ℝ in σ₁..σ₂, ((x : ℂ) + ((-T : ℝ) : ℂ) * I - a)⁻¹) -
        (∫ x : ℝ in σ₁..σ₂, ((x : ℂ) + (T : ℂ) * I - a)⁻¹) +
        I • (∫ y : ℝ in (-T)..T, ((σ₂ : ℂ) + y * I - a)⁻¹) -
        I • (∫ y : ℝ in (-T)..T, ((σ₁ : ℂ) + y * I - a)⁻¹) := rfl
  rw [hfun, hB, hTp, hR, hL]
  set p : ℝ := a - σ₁
  set q : ℝ := σ₂ - a
  have e1 : (σ₂ : ℂ) + ((-T : ℝ) : ℂ) * I - a = (q : ℂ) - T * I := by simp [q]; ring
  have e2 : (σ₁ : ℂ) + ((-T : ℝ) : ℂ) * I - a = -((p : ℂ) + T * I) := by simp [p]; ring
  have e3 : (σ₂ : ℂ) + (T : ℂ) * I - a = (q : ℂ) + T * I := by simp [q]; ring
  have e4 : (σ₁ : ℂ) + (T : ℂ) * I - a = -((p : ℂ) - T * I) := by simp [p]; ring
  have e5 : (a : ℂ) - ((σ₁ : ℂ) + (T : ℂ) * I) = (p : ℂ) - T * I := by simp [p]; ring
  have e6 : (a : ℂ) - ((σ₁ : ℂ) + ((-T : ℝ) : ℂ) * I) = (p : ℂ) + T * I := by simp [p]; ring
  rw [e1, e2, e3, e4, e5, e6, log_neg_of_im_pos (by simp; exact hT),
    log_neg_of_im_neg (by simp; exact hT)]
  ring

theorem rectInt_inv_sq {σ₁ σ₂ a T : ℝ} (h1 : σ₁ < a) (h2 : a < σ₂) (hT : 0 < T) :
    rectInt (fun s => ((s - a) ^ 2)⁻¹) σ₁ σ₂ T = 0 := by
  have hd : ∀ z : ℂ, z - a ≠ 0 → HasDerivAt (fun s : ℂ => -(s - (a : ℂ))⁻¹) (((z - a) ^ 2)⁻¹) z := by
    intro z hz
    have := (((hasDerivAt_id z).sub_const (a : ℂ)).inv hz).neg
    refine this.congr_deriv ?_
    simp only [id]; field_simp
  have hc : ∀ (g : ℝ → ℂ), Continuous g → ∀ S : Set ℝ, (∀ t ∈ S, g t - a ≠ 0) →
      ContinuousOn (fun t => ((g t - a) ^ 2)⁻¹) S := fun g hg S h =>
    ((hg.sub continuous_const).pow 2).continuousOn.inv₀ (fun t ht => pow_ne_zero 2 (h t ht))
  have nh : ∀ (x y : ℝ), y ≠ 0 → (x : ℂ) + (y : ℂ) * I - a ≠ 0 := by
    intro x y hy h0; have := congrArg Complex.im h0; simp at this; exact hy this
  have nv : ∀ (x y : ℝ), x ≠ a → (x : ℂ) + (y : ℂ) * I - a ≠ 0 := by
    intro x y hx h0; have := congrArg Complex.re h0; simp at this; exact hx (by linarith)
  have hB := ftc_path (F := fun s => -(s - a)⁻¹) (F' := fun s => ((s - a) ^ 2)⁻¹)
    (g := fun x : ℝ => (x : ℂ) + ((-T : ℝ) : ℂ) * I) (c := 1) (a := σ₁) (b := σ₂)
    (hasDerivAt_hpath _) (fun t _ => hd _ (nh t _ (by simp; exact hT.ne')))
    (hc _ (by fun_prop) _ (fun t _ => nh t _ (by simp; exact hT.ne')))
  have hTp := ftc_path (F := fun s => -(s - a)⁻¹) (F' := fun s => ((s - a) ^ 2)⁻¹)
    (g := fun x : ℝ => (x : ℂ) + (T : ℂ) * I) (c := 1) (a := σ₁) (b := σ₂)
    (hasDerivAt_hpath _) (fun t _ => hd _ (nh t _ hT.ne'))
    (hc _ (by fun_prop) _ (fun t _ => nh t _ hT.ne'))
  have hR := ftc_path (F := fun s => -(s - a)⁻¹) (F' := fun s => ((s - a) ^ 2)⁻¹)
    (g := fun y : ℝ => (σ₂ : ℂ) + (y : ℂ) * I) (c := I) (a := -T) (b := T)
    (hasDerivAt_vpath _) (fun t _ => hd _ (nv _ t h2.ne'))
    (hc _ (by fun_prop) _ (fun t _ => nv _ t h2.ne'))
  have hL := ftc_path (F := fun s => -(s - a)⁻¹) (F' := fun s => ((s - a) ^ 2)⁻¹)
    (g := fun y : ℝ => (σ₁ : ℂ) + (y : ℂ) * I) (c := I) (a := -T) (b := T)
    (hasDerivAt_vpath _) (fun t _ => hd _ (nv _ t h1.ne))
    (hc _ (by fun_prop) _ (fun t _ => nv _ t h1.ne))
  simp only [mul_one] at hB hTp
  simp only [rectInt, smul_eq_mul, ← intervalIntegral.integral_const_mul]
  simp only [mul_comm I] at hR hL ⊢
  rw [hB, hTp, hR, hL]
  push_cast
  ring

end

end HT.R.ZP5

#print axioms HT.R.ZP5.rectInt_eq_zero
#print axioms HT.R.ZP5.rectInt_inv
#print axioms HT.R.ZP5.rectInt_inv_sq
