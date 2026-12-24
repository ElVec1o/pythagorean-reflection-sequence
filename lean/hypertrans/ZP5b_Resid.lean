import ZP5a_Rect
import ZP3_ZetaStrip

/-!
# ZP5b: the rectangle integral of `Γ(s) ζ(s)² X^{-s}` by subtracting principal parts

`φ(s) = Γ(s+1) X^{-s} E(s)²` (with `E(s) = (s-1)ζ(s)`, ZP3) is holomorphic on `Re s > -1`, and
`Γ(s) ζ(s)² X^{-s} = φ(s) / (s (s-1)²)`.  With `H = dslope φ 0 - dslope φ 1 + dslope (dslope φ 1) 1`
(holomorphic on `Re s > -1`), for `s ≠ 0, 1`
`Γ ζ² X^{-s} = H + φ(0)/s + (φ'(1) - φ(1))/(s-1) + φ(1)/(s-1)²`.
Cauchy for `H` and ZP5a give `rect_Fx`: the boundary integral over `[-1/2, 2] × [-T, T]` equals
`2πi (φ(0) + φ'(1) - φ(1))`.  No residue theorem is used.
-/

namespace HT.R.ZP5

open Complex Real Set MeasureTheory intervalIntegral HT.R.ZP
open scoped Interval

noncomputable section

/-- `Γ(s) ζ(s)² X^{-s}`. -/
def Fx (X : ℝ) (s : ℂ) : ℂ := Complex.Gamma s * riemannZeta s ^ 2 * (X : ℂ) ^ (-s)

/-- `φ(s) = Γ(s+1) X^{-s} E(s)²`. -/
def phi (X : ℝ) (s : ℂ) : ℂ := Complex.Gamma (s + 1) * (X : ℂ) ^ (-s) * Ez s ^ 2

def Uh : Set ℂ := {s | -1 < s.re}

theorem isOpen_Uh : IsOpen Uh := isOpen_lt continuous_const Complex.continuous_re

theorem Gamma_diffAt {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Complex.Gamma s := by
  refine differentiableAt_Gamma s (fun m h => ?_)
  have h1 := congrArg Complex.re h
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  simp at h1; linarith

theorem phi_diffAt {X : ℝ} (hX : 0 < X) {s : ℂ} (hs : -1 < s.re) : DifferentiableAt ℂ (phi X) s := by
  have hG : DifferentiableAt ℂ (fun s => Complex.Gamma (s + 1)) s :=
    (Gamma_diffAt (by simp; linarith)).comp s (differentiableAt_id.add_const 1)
  have hp : DifferentiableAt ℂ (fun s : ℂ => (X : ℂ) ^ (-s)) s :=
    DifferentiableAt.const_cpow differentiableAt_id.neg (Or.inl (ofReal_ne_zero.mpr hX.ne'))
  exact (hG.mul hp).mul ((differentiable_Ez s).pow 2)

theorem phi_diff {X : ℝ} (hX : 0 < X) : DifferentiableOn ℂ (phi X) Uh :=
  fun s hs => (phi_diffAt hX hs).differentiableWithinAt

/-- The holomorphic remainder. -/
def Hrem (X : ℝ) (s : ℂ) : ℂ :=
  dslope (phi X) 0 s - dslope (phi X) 1 s + dslope (dslope (phi X) 1) 1 s

theorem Hrem_diff {X : ℝ} (hX : 0 < X) : DifferentiableOn ℂ (Hrem X) Uh := by
  have h0 : Uh ∈ nhds (0 : ℂ) := isOpen_Uh.mem_nhds (by simp [Uh])
  have h1 : Uh ∈ nhds (1 : ℂ) := isOpen_Uh.mem_nhds (by simp [Uh])
  have d0 := (differentiableOn_dslope h0).mpr (phi_diff hX)
  have d1 := (differentiableOn_dslope h1).mpr (phi_diff hX)
  have d11 := (differentiableOn_dslope h1).mpr d1
  exact (d0.sub d1).add d11

theorem alg {s V A B D : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    V / (s * (s - 1) ^ 2) = ((V - A) / (s - 0) - (V - B) / (s - 1) + ((V - B) / (s - 1) - D) / (s - 1))
      + A * (s - 0)⁻¹ + ((D - B) * (s - 1)⁻¹ + B * ((s - 1) ^ 2)⁻¹) := by
  have h1' : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  simp only [sub_zero]
  field_simp
  ring

theorem Fx_eq {X : ℝ} {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    Fx X s = Hrem X s + phi X 0 * (s - ((0 : ℝ) : ℂ))⁻¹ +
      ((deriv (phi X) 1 - phi X 1) * (s - ((1 : ℝ) : ℂ))⁻¹ + phi X 1 * ((s - ((1 : ℝ) : ℂ)) ^ 2)⁻¹) := by
  have h1' : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hF : Fx X s = phi X s / (s * (s - 1) ^ 2) := by
    rw [Fx, phi, Complex.Gamma_add_one s h0, Ez_of_ne h1]
    field_simp
  rw [hF, alg (A := phi X 0) (B := phi X 1) (D := deriv (phi X) 1) h0 h1, Hrem,
    dslope_of_ne _ h0, dslope_of_ne _ h1, dslope_of_ne _ h1, slope_def_field, slope_def_field,
    slope_def_field, dslope_same, dslope_of_ne _ h1, slope_def_field]
  push_cast
  ring

/-- Continuity off the poles, to the right of `σ₁`. -/
def ContOff (f : ℂ → ℂ) (σ₁ : ℝ) : Prop := ∀ s : ℂ, σ₁ ≤ s.re → s ≠ 0 → s ≠ 1 → ContinuousAt f s

theorem ii_of {f : ℂ → ℂ} {g : ℝ → ℂ} (hg : Continuous g) {a b : ℝ}
    (h : ∀ t ∈ [[a, b]], ContinuousAt f (g t)) : IntervalIntegrable (fun t => f (g t)) volume a b :=
  ContinuousOn.intervalIntegrable fun t ht =>
    (h t ht).comp_continuousWithinAt hg.continuousAt.continuousWithinAt

theorem rectInt_add {f g : ℂ → ℂ} {σ₁ σ₂ T : ℝ} (h1 : σ₁ < 0) (h2 : 1 < σ₂) (hT : 0 < T)
    (hf : ContOff f σ₁) (hg : ContOff g σ₁) :
    rectInt (fun s => f s + g s) σ₁ σ₂ T = rectInt f σ₁ σ₂ T + rectInt g σ₁ σ₂ T := by
  have hσ : σ₁ ≤ σ₂ := by linarith
  have ne0 : ∀ z : ℂ, z.im ≠ 0 → z ≠ 0 ∧ z ≠ 1 := fun z hz =>
    ⟨fun h => hz (by simp [h]), fun h => hz (by simp [h])⟩
  have hH : ∀ (k : ℂ → ℂ), ContOff k σ₁ → ∀ y : ℝ, y ≠ 0 →
      IntervalIntegrable (fun x : ℝ => k ((x : ℂ) + (y : ℂ) * I)) volume σ₁ σ₂ := by
    intro k hk y hy
    refine ii_of (g := fun x : ℝ => (x : ℂ) + (y : ℂ) * I) (by fun_prop) (fun t ht => ?_)
    rw [uIcc_of_le hσ] at ht
    have := ne0 ((t : ℂ) + (y : ℂ) * I) (by simpa using hy)
    exact hk _ (by simpa using ht.1) this.1 this.2
  have hV : ∀ (k : ℂ → ℂ), ContOff k σ₁ → ∀ c : ℝ, σ₁ ≤ c → c ≠ 0 → c ≠ 1 →
      IntervalIntegrable (fun y : ℝ => k ((c : ℂ) + (y : ℂ) * I)) volume (-T) T := by
    intro k hk c hc c0 c1
    refine ii_of (g := fun y : ℝ => (c : ℂ) + (y : ℂ) * I) (by fun_prop) (fun t _ => ?_)
    refine hk _ (by simpa using hc) (fun h => c0 ?_) (fun h => c1 ?_)
    · simpa using congrArg Complex.re h
    · simpa using congrArg Complex.re h
  simp only [rectInt]
  rw [integral_add (hH f hf (-T) (by linarith)) (hH g hg (-T) (by linarith)),
    integral_add (hH f hf T hT.ne') (hH g hg T hT.ne'),
    integral_add (hV f hf σ₂ hσ (by linarith) (by linarith)) (hV g hg σ₂ hσ (by linarith) (by linarith)),
    integral_add (hV f hf σ₁ le_rfl (by linarith) (by linarith))
      (hV g hg σ₁ le_rfl (by linarith) (by linarith))]
  simp only [smul_add]
  ring

theorem rectInt_const_mul (c : ℂ) (f : ℂ → ℂ) (σ₁ σ₂ T : ℝ) :
    rectInt (fun s => c * f s) σ₁ σ₂ T = c * rectInt f σ₁ σ₂ T := by
  simp only [rectInt, intervalIntegral.integral_const_mul, smul_eq_mul]
  ring

theorem rectInt_congr {f g : ℂ → ℂ} {σ₁ σ₂ T : ℝ} (h1 : σ₁ < 0) (h2 : 1 < σ₂) (hT : 0 < T)
    (h : ∀ s : ℂ, s ≠ 0 → s ≠ 1 → f s = g s) : rectInt f σ₁ σ₂ T = rectInt g σ₁ σ₂ T := by
  have hH : ∀ y : ℝ, y ≠ 0 → ∀ x : ℝ, f ((x : ℂ) + (y : ℂ) * I) = g ((x : ℂ) + (y : ℂ) * I) := by
    intro y hy x
    refine h _ (fun h0 => hy ?_) (fun h0 => hy ?_)
    · simpa using congrArg Complex.im h0
    · simpa using congrArg Complex.im h0
  have hV : ∀ c : ℝ, c ≠ 0 → c ≠ 1 → ∀ y : ℝ, f ((c : ℂ) + (y : ℂ) * I) = g ((c : ℂ) + (y : ℂ) * I) := by
    intro c c0 c1 y
    refine h _ (fun h0 => c0 ?_) (fun h0 => c1 ?_)
    · simpa using congrArg Complex.re h0
    · simpa using congrArg Complex.re h0
  simp only [rectInt]
  rw [integral_congr (fun x _ => hH (-T) (by linarith) x), integral_congr (fun x _ => hH T hT.ne' x),
    integral_congr (fun y _ => hV σ₂ (by linarith) (by linarith) y),
    integral_congr (fun y _ => hV σ₁ (by linarith) (by linarith) y)]

theorem contOff_inv (a : ℝ) (ha : a = 0 ∨ a = 1) (σ₁ : ℝ) : ContOff (fun s => (s - (a : ℂ))⁻¹) σ₁ := by
  intro s _ h0 h1
  refine (continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr ?_)
  rcases ha with rfl | rfl <;> simpa

theorem contOff_inv_sq (σ₁ : ℝ) : ContOff (fun s => ((s - ((1 : ℝ) : ℂ)) ^ 2)⁻¹) σ₁ := by
  intro s _ _ h1
  exact ((continuousAt_id.sub continuousAt_const).pow 2).inv₀
    (pow_ne_zero 2 (sub_ne_zero.mpr (by simpa using h1)))

theorem contOff_mul (c : ℂ) {f : ℂ → ℂ} {σ₁ : ℝ} (hf : ContOff f σ₁) :
    ContOff (fun s => c * f s) σ₁ := fun s a b d => continuousAt_const.mul (hf s a b d)

theorem contOff_Hrem {X : ℝ} (hX : 0 < X) {σ₁ : ℝ} (h : -1 < σ₁) : ContOff (Hrem X) σ₁ :=
  fun s hs _ _ => ((Hrem_diff hX).differentiableAt (isOpen_Uh.mem_nhds (by
    show -1 < s.re; linarith))).continuousAt

theorem contOff_add {f g : ℂ → ℂ} {σ₁ : ℝ} (hf : ContOff f σ₁) (hg : ContOff g σ₁) :
    ContOff (fun s => f s + g s) σ₁ := fun s a b d => (hf s a b d).add (hg s a b d)

/-- **ZP5b**: the boundary integral of `Γ ζ² X^{-s}` over `[-1/2, 2] × [-T, T]`. -/
theorem rect_Fx {X T : ℝ} (hX : 0 < X) (hT : 0 < T) :
    rectInt (Fx X) (-1/2) 2 T = 2 * π * I * (phi X 0 + (deriv (phi X) 1 - phi X 1)) := by
  have h1 : (-1/2 : ℝ) < 0 := by norm_num
  have h2 : (1 : ℝ) < 2 := by norm_num
  rw [rectInt_congr h1 h2 hT (fun s a b => Fx_eq (X := X) a b)]
  have cH := contOff_Hrem hX (σ₁ := -1/2) (by norm_num)
  have cA := contOff_mul (phi X 0) (contOff_inv 0 (Or.inl rfl) (-1/2))
  have cC := contOff_mul (deriv (phi X) 1 - phi X 1) (contOff_inv 1 (Or.inr rfl) (-1/2))
  have cB := contOff_mul (phi X 1) (contOff_inv_sq (-1/2))
  rw [rectInt_add h1 h2 hT (contOff_add cH cA) (contOff_add cC cB), rectInt_add h1 h2 hT cH cA,
    rectInt_add h1 h2 hT cC cB, rectInt_const_mul, rectInt_const_mul, rectInt_const_mul,
    rectInt_eq_zero _ _ _ _ ((Hrem_diff hX).mono ?_),
    rectInt_inv (a := 0) (by norm_num) (by norm_num) hT, rectInt_inv (a := 1) (by norm_num) (by norm_num) hT,
    rectInt_inv_sq (a := 1) (by norm_num) (by norm_num) hT]
  · ring
  · intro s hs
    rw [mem_reProdIm, uIcc_of_le (by norm_num)] at hs
    show -1 < s.re
    linarith [hs.1.1]

end

end HT.R.ZP5

#print axioms HT.R.ZP5.Fx_eq
#print axioms HT.R.ZP5.rect_Fx
