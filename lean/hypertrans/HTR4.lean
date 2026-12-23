import HTR1

/-!
# HTR4: the cusp functions `(τ-r)^{-κ} H(c · e(-1/(m(τ-r))))` and their `qD`-jets

* `Lau r`: the functions which, off the point `r`, are built from entire functions and `(σ-r)⁻¹` by sums and
  products.  The class is stable under `d/dσ` (`Lau.deriv`), and its members are bounded by
  `C ‖(σ-r)⁻¹‖^K` on bounded sets where `‖(σ-r)⁻¹‖ ≥ 1` (`Lau.bound`).
* `Hθ H l = θ^l H` with `θ G (Y) = Y G'(Y)`.
* `cusp_jet`: on the open set where `σ ≠ r` and `‖c · e(-1/(m(σ-r)))‖ < 1`,
  `qD^[i] (cusp κ m r H c) = ∑_{l ≤ i} cco κ m r i l · (Hθ H l)(c · e(-1/(m(σ-r))))`.
  The coefficients `cco` depend neither on `H` nor on `c`, and they lie in `Lau r` (`cco_lau`).
-/

namespace HT.R

open Complex Filter Topology Metric HT.W Set Real

noncomputable section

/-! ### The class `Lau r` -/

/-- Functions built off `r` from entire functions and `(σ-r)⁻¹` by sums and products. -/
inductive Lau (r : ℂ) : (ℂ → ℂ) → Prop
  | entire {f : ℂ → ℂ} : Differentiable ℂ f → Lau r f
  | inv : Lau r fun σ => (σ - r)⁻¹
  | add {f g : ℂ → ℂ} : Lau r f → Lau r g → Lau r fun σ => f σ + g σ
  | mul {f g : ℂ → ℂ} : Lau r f → Lau r g → Lau r fun σ => f σ * g σ
  | congr {f g : ℂ → ℂ} : Lau r f → (∀ σ, σ ≠ r → f σ = g σ) → Lau r g

theorem isOpen_ne (r : ℂ) : IsOpen {σ : ℂ | σ ≠ r} := isOpen_compl_singleton

theorem Lau.diff {r : ℂ} {f : ℂ → ℂ} (h : Lau r f) : DifferentiableOn ℂ f {σ | σ ≠ r} := by
  induction h with
  | entire hf => exact hf.differentiableOn
  | inv => exact ((differentiable_id.sub_const r).differentiableOn).inv fun σ hσ => sub_ne_zero.2 hσ
  | add _ _ h1 h2 => exact h1.add h2
  | mul _ _ h1 h2 => exact h1.mul h2
  | congr _ he h1 => exact h1.congr fun σ hσ => (he σ hσ).symm

theorem Lau.const (r c : ℂ) : Lau r fun _ => c := Lau.entire (differentiable_const c)

theorem Lau.pow {r : ℂ} {f : ℂ → ℂ} (h : Lau r f) (n : ℕ) : Lau r fun σ => f σ ^ n := by
  induction n with
  | zero => exact Lau.congr (Lau.const r 1) fun σ _ => by simp
  | succ n ih => exact Lau.congr (Lau.mul ih h) fun σ _ => by rw [pow_succ]

theorem Lau.deriv {r : ℂ} {f : ℂ → ℂ} (h : Lau r f) : Lau r (deriv f) := by
  have hO := isOpen_ne r
  induction h with
  | entire hf =>
    exact Lau.entire (differentiableOn_univ.1 (hf.differentiableOn.deriv isOpen_univ))
  | inv =>
    refine Lau.congr (Lau.mul (Lau.const r (-1)) (Lau.mul Lau.inv Lau.inv)) fun σ hσ => ?_
    have h1 : σ - r ≠ 0 := sub_ne_zero.2 hσ
    rw [show (fun σ => (σ - r)⁻¹) = (fun x => id x - r)⁻¹ from rfl,
      ((hasDerivAt_id σ).sub_const r).inv h1 |>.deriv]
    simp only [id]
    field_simp
  | @add f g hf hg h1 h2 =>
    refine Lau.congr (Lau.add h1 h2) fun σ hσ => ?_
    rw [show (fun σ => f σ + g σ) = f + g from rfl, deriv_add ((hf.diff σ hσ).differentiableAt (hO.mem_nhds hσ))
      ((hg.diff σ hσ).differentiableAt (hO.mem_nhds hσ))]
  | @mul f g hf hg h1 h2 =>
    refine Lau.congr (Lau.add (Lau.mul h1 hg) (Lau.mul hf h2)) fun σ hσ => ?_
    rw [show (fun σ => f σ * g σ) = f * g from rfl, deriv_mul ((hf.diff σ hσ).differentiableAt (hO.mem_nhds hσ))
      ((hg.diff σ hσ).differentiableAt (hO.mem_nhds hσ))]
  | @congr f g _ he h1 =>
    refine Lau.congr h1 fun σ hσ => ?_
    exact (Filter.eventuallyEq_of_mem (hO.mem_nhds hσ) fun x hx => he x hx).deriv_eq

/-- Members of `Lau r` are polynomially bounded in `‖(σ-r)⁻¹‖` on bounded sets where this is `≥ 1`. -/
theorem Lau.bound {r : ℂ} {f : ℂ → ℂ} (h : Lau r f) (c : ℂ) (R : ℝ) :
    ∃ (C : ℝ) (K : ℕ), 0 ≤ C ∧ ∀ σ ∈ closedBall c R, σ ≠ r → 1 ≤ ‖(σ - r)⁻¹‖ →
      ‖f σ‖ ≤ C * ‖(σ - r)⁻¹‖ ^ K := by
  induction h with
  | entire hf =>
    obtain ⟨M, hM⟩ := (isCompact_closedBall c R).exists_bound_of_continuousOn hf.continuous.continuousOn
    exact ⟨max M 0, 0, le_max_right _ _, fun σ hσ _ _ => by
      rw [pow_zero, mul_one]; exact (hM σ hσ).trans (le_max_left _ _)⟩
  | inv => exact ⟨1, 1, zero_le_one, fun σ _ _ _ => by simp⟩
  | add _ _ h1 h2 =>
    obtain ⟨C1, K1, hC1, h1⟩ := h1
    obtain ⟨C2, K2, hC2, h2⟩ := h2
    refine ⟨C1 + C2, K1 + K2, by positivity, fun σ hσ hσr hu => ?_⟩
    have e1 : ‖(σ - r)⁻¹‖ ^ K1 ≤ ‖(σ - r)⁻¹‖ ^ (K1 + K2) := pow_le_pow_right₀ hu (by omega)
    have e2 : ‖(σ - r)⁻¹‖ ^ K2 ≤ ‖(σ - r)⁻¹‖ ^ (K1 + K2) := pow_le_pow_right₀ hu (by omega)
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ C1 * ‖(σ - r)⁻¹‖ ^ K1 + C2 * ‖(σ - r)⁻¹‖ ^ K2 :=
          add_le_add (h1 σ hσ hσr hu) (h2 σ hσ hσr hu)
      _ ≤ C1 * ‖(σ - r)⁻¹‖ ^ (K1 + K2) + C2 * ‖(σ - r)⁻¹‖ ^ (K1 + K2) := by gcongr
      _ = (C1 + C2) * ‖(σ - r)⁻¹‖ ^ (K1 + K2) := by ring
  | mul _ _ h1 h2 =>
    obtain ⟨C1, K1, hC1, h1⟩ := h1
    obtain ⟨C2, K2, hC2, h2⟩ := h2
    refine ⟨C1 * C2, K1 + K2, by positivity, fun σ hσ hσr hu => ?_⟩
    rw [norm_mul, pow_add]
    calc _ ≤ (C1 * ‖(σ - r)⁻¹‖ ^ K1) * (C2 * ‖(σ - r)⁻¹‖ ^ K2) :=
          mul_le_mul (h1 σ hσ hσr hu) (h2 σ hσ hσr hu) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  | congr _ he h1 =>
    obtain ⟨C, K, hC, h1⟩ := h1
    exact ⟨C, K, hC, fun σ hσ hσr hu => by rw [← he σ hσr]; exact h1 σ hσ hσr hu⟩

theorem Lau.zpow_neg (r : ℂ) (κ : ℕ) : Lau r fun σ => (σ - r) ^ (-(κ : ℤ)) :=
  Lau.congr (Lau.pow Lau.inv κ) fun σ _ => by rw [_root_.zpow_neg, zpow_natCast, inv_pow]

theorem Lau.inv_tpe (r : ℂ) : Lau r fun σ => (2 * π * I * eT σ)⁻¹ :=
  Lau.entire ((differentiable_eT.const_mul (2 * π * I)).inv fun σ => tpe_ne_zero σ)

/-- The coefficients `jco` stay in `Lau r`. -/
theorem jco_lau {r : ℂ} {a₀ β : ℂ → ℂ} (ha : Lau r a₀) (hβ : Lau r β) (i l : ℕ) :
    Lau r (jco a₀ β i l) := by
  induction i generalizing l with
  | zero =>
    cases l with
    | zero => exact ha
    | succ l => exact Lau.const r 0
  | succ i ih =>
    cases l with
    | zero =>
      exact Lau.congr (Lau.mul (ih 0).deriv (Lau.inv_tpe r)) fun σ _ => by
        simp only [jco, div_eq_mul_inv]
    | succ l =>
      exact Lau.congr (Lau.mul (Lau.add (ih (l + 1)).deriv (Lau.mul hβ (ih l))) (Lau.inv_tpe r))
        fun σ _ => by simp only [jco, div_eq_mul_inv]

/-! ### `θ`-iterates -/

/-- `θ G (Y) = Y G'(Y)`. -/
def thetaOp (G : ℂ → ℂ) : ℂ → ℂ := fun Y => Y * deriv G Y

/-- `Hθ H l = θ^l H`. -/
def Hθ (H : ℂ → ℂ) (l : ℕ) : ℂ → ℂ := thetaOp^[l] H

theorem Hθ_diff {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H (ball 0 1)) (l : ℕ) :
    DifferentiableOn ℂ (Hθ H l) (ball 0 1) := by
  induction l with
  | zero => exact hH
  | succ l ih =>
    simp only [Hθ, Function.iterate_succ_apply'] at ih ⊢
    exact differentiableOn_id.mul (ih.deriv isOpen_ball)

theorem Hθ_succ (H : ℂ → ℂ) (l : ℕ) : Hθ H (l + 1) = Hθ (thetaOp H) l := by
  simp only [Hθ, Function.iterate_succ_apply]

theorem Hθ_succ' (H : ℂ → ℂ) (l : ℕ) : Hθ H (l + 1) = thetaOp (Hθ H l) := by
  simp only [Hθ, Function.iterate_succ_apply']

/-! ### The cusp functions -/

/-- `e(-1/(m(σ-r)))`. -/
def cE (m : ℕ) (r : ℝ) (σ : ℂ) : ℂ := eT (-1 / (m * (σ - r)))

/-- `(σ-r)^{-κ} H(c · e(-1/(m(σ-r))))`. -/
def cusp (κ m : ℕ) (r : ℝ) (H : ℂ → ℂ) (c : ℂ) : ℂ → ℂ :=
  fun σ => (σ - r) ^ (-(κ : ℤ)) * H (c * cE m r σ)

/-- `2πi/(m(σ-r)²)`, the logarithmic derivative of `cE`. -/
def cB (m : ℕ) (r : ℝ) : ℂ → ℂ := fun σ => 2 * π * I / (m * (σ - r) ^ 2)

/-- The coefficients of the cusp jet formula. -/
def cco (κ m : ℕ) (r : ℝ) : ℕ → ℕ → ℂ → ℂ := jco (fun σ => (σ - r) ^ (-(κ : ℤ))) (cB m r)

/-- The open set where the cusp function with parameter `c` is holomorphic. -/
def Uc (m : ℕ) (r : ℝ) (c : ℂ) : Set ℂ := {σ | σ ≠ r ∧ ‖c * cE m r σ‖ < 1}

theorem cB_lau (m : ℕ) (r : ℝ) : Lau (r : ℂ) (cB m r) :=
  Lau.congr (Lau.mul (Lau.const _ (2 * π * I / m)) (Lau.mul Lau.inv Lau.inv)) fun σ _ => by
    simp only [cB]; rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, ← inv_pow]; ring

theorem cco_lau (κ m : ℕ) (r : ℝ) (i l : ℕ) : Lau (r : ℂ) (cco κ m r i l) :=
  jco_lau (Lau.zpow_neg _ κ) (cB_lau m r) i l

theorem hasDerivAt_cE {m : ℕ} (hm : m ≠ 0) {r : ℝ} {σ : ℂ} (hσ : σ ≠ r) :
    HasDerivAt (cE m r) (cB m r σ * cE m r σ) σ := by
  have hmc : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have h1 : (m : ℂ) * (σ - r) ≠ 0 := mul_ne_zero hmc (sub_ne_zero.2 hσ)
  have hw : HasDerivAt (fun σ : ℂ => -1 / (m * (σ - r))) (1 / (m * (σ - r) ^ 2)) σ := by
    have := (((hasDerivAt_id σ).sub_const (r : ℂ)).const_mul (m : ℂ)).inv h1
    have e : (fun σ : ℂ => -1 / (m * (σ - r))) = fun σ : ℂ => -((m : ℂ) * (id σ - (r : ℂ)))⁻¹ := by
      funext σ; simp [div_eq_mul_inv]
    rw [e]
    convert this.neg using 1
    simp only [id]
    field_simp
  have := (hasDerivAt_eT _).comp σ hw
  unfold cE
  convert this using 1
  simp only [cB]
  field_simp

theorem isOpen_Uc {m : ℕ} (hm : m ≠ 0) (r : ℝ) (c : ℂ) : IsOpen (Uc m r c) := by
  have hc : ContinuousOn (fun σ => c * cE m r σ) {σ | σ ≠ (r : ℂ)} := fun σ hσ =>
    ((hasDerivAt_cE hm hσ).continuousAt.const_mul c).continuousWithinAt
  have := hc.isOpen_inter_preimage (isOpen_ne (r : ℂ)) (t := {b : ℂ | ‖b‖ < 1}) (isOpen_lt continuous_norm continuous_const)
  convert this using 1

theorem im_neg_inv_pos {m : ℕ} (hm : m ≠ 0) {r : ℝ} {σ : ℂ} (hσ : 0 < σ.im) :
    0 < (-1 / ((m : ℂ) * (σ - r))).im := by
  have hσr : σ - r ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have e : -1 / ((m : ℂ) * (σ - r)) = ((-(1 / (m : ℝ))) : ℝ) * (σ - r)⁻¹ := by
    have hmc : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm
    push_cast
    field_simp
  rw [e, Complex.im_ofReal_mul, Complex.inv_im]
  have hns : 0 < Complex.normSq (σ - r) := Complex.normSq_pos.2 hσr
  have him : (σ - r).im = σ.im := by simp
  rw [him]
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm)
  have : -(1 / (m : ℝ)) * (-σ.im / Complex.normSq (σ - r)) = σ.im / Complex.normSq (σ - r) / m := by
    ring
  rw [this]
  positivity

theorem norm_cE_lt_one {m : ℕ} (hm : m ≠ 0) {r : ℝ} {σ : ℂ} (hσ : 0 < σ.im) : ‖cE m r σ‖ < 1 :=
  norm_eT_lt_one (im_neg_inv_pos hm hσ)

theorem UHP_subset_Uc {m : ℕ} (hm : m ≠ 0) (r : ℝ) {c : ℂ} (hc : ‖c‖ ≤ 1) : UHP ⊆ Uc m r c := by
  intro σ hσ
  refine ⟨fun h => ?_, ?_⟩
  · have := congrArg Complex.im h; simp only [Complex.ofReal_im] at this
    exact (ne_of_gt hσ) this
  · rw [norm_mul]
    calc ‖c‖ * ‖cE m r σ‖ ≤ 1 * ‖cE m r σ‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact norm_cE_lt_one hm hσ

/-- **Cusp jet formula.** -/
theorem cusp_jet {κ m : ℕ} (hm : m ≠ 0) (r : ℝ) {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H (ball 0 1))
    (c : ℂ) (i : ℕ) :
    EqOn (qD^[i] (cusp κ m r H c))
      (fun σ => ∑ l ∈ Finset.range (i + 1), cco κ m r i l σ * Hθ H l (c * cE m r σ)) (Uc m r c) := by
  have hφ : ∀ l, ∀ σ ∈ Uc m r c, HasDerivAt (fun σ => Hθ H l (c * cE m r σ))
      (cB m r σ * (fun σ => Hθ H (l + 1) (c * cE m r σ)) σ) σ := by
    intro l σ hσ
    have hY : c * cE m r σ ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; exact hσ.2
    have hd := (((Hθ_diff hH l) _ hY).differentiableAt (isOpen_ball.mem_nhds hY)).hasDerivAt.comp σ
      ((hasDerivAt_cE hm hσ.1).const_mul c)
    convert hd using 1
    simp only [Hθ_succ', thetaOp]
    ring
  have hV := isOpen_ne (r : ℂ)
  have h := jet_formula (φ := fun l σ => Hθ H l (c * cE m r σ)) hV (isOpen_Uc hm r c) (fun σ hσ => hσ.1)
    ((Lau.zpow_neg (r : ℂ) κ).diff) (cB_lau m r).diff hφ i
  exact h

theorem cusp_diff {κ m : ℕ} (hm : m ≠ 0) (r : ℝ) {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H (ball 0 1))
    (c : ℂ) : DifferentiableOn ℂ (cusp κ m r H c) (Uc m r c) := by
  intro σ hσ
  have hY : c * cE m r σ ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; exact hσ.2
  have h1 : DifferentiableAt ℂ (fun σ : ℂ => (σ - r) ^ (-(κ : ℤ))) σ :=
    ((Lau.zpow_neg (r : ℂ) κ).diff σ hσ.1).differentiableAt ((isOpen_ne _).mem_nhds hσ.1)
  have h2 : DifferentiableAt ℂ (fun σ => H (c * cE m r σ)) σ :=
    ((hH _ hY).differentiableAt (isOpen_ball.mem_nhds hY)).comp σ
      ((hasDerivAt_cE hm hσ.1).differentiableAt.const_mul c)
  exact (h1.mul h2).differentiableWithinAt

end

end HT.R

#print axioms HT.R.cusp_jet
#print axioms HT.R.Lau.bound
#print axioms HT.R.cco_lau
