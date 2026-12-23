import HTW2
import HTW5
import HTW11
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Convex

/-!
# HTR0: q-derivative jets on the upper half-plane

`eT τ = exp(2πiτ)` and `qD F = F' / (2πi eT)`, so that for a power series `f` with polynomially bounded
coefficients and `g τ = ev (eT τ) f` one has `qD^[i] g τ = ev (eT τ) f^(i)` on the upper half-plane
(`iter_ev`).  `evalJet P F τ` is the value of a differential polynomial `P ∈ ℂ[q][Y₀, Y₁, …]` at the `qD`-jet
of `F` at `τ`, with `q = eT τ`.

Main result: `ht_of_jets`.  If for every `P` with variables `≤ n`, vanishing of `evalJet P g` on the upper
half-plane implies vanishing of `evalJet (∂P/∂Yₙ) g` there, then `f` satisfies no algebraic differential
equation.  Also: congruence, linearity, holomorphy and integer-translation invariance of `qD`-iterates.
-/

namespace HT.R

open Complex Filter Topology Metric HT.W Set Real

noncomputable section

/-- `e(τ) = exp(2πiτ)`. -/
def eT (τ : ℂ) : ℂ := cexp (2 * π * I * τ)

/-- The q-derivative `F' / (2πi e(τ))`. -/
def qD (F : ℂ → ℂ) : ℂ → ℂ := fun τ => deriv F τ / (2 * π * I * eT τ)

/-- `P(q; F, qD F, qD² F, …)` at `τ`, with `q = e(τ)`. -/
def evalJet (P : MvPolynomial ℕ (Polynomial ℂ)) (F : ℂ → ℂ) (τ : ℂ) : ℂ :=
  MvPolynomial.eval₂ (Polynomial.evalRingHom (eT τ)) (fun i => qD^[i] F τ) P

/-- The upper half-plane. -/
def UHP : Set ℂ := {τ | 0 < τ.im}

theorem isOpen_UHP : IsOpen UHP := isOpen_lt continuous_const Complex.continuous_im

theorem convex_UHP : Convex ℝ UHP := _root_.convex_halfSpace_im_gt 0

/-! ### `eT` -/

theorem hasDerivAt_eT (τ : ℂ) : HasDerivAt eT (2 * π * I * eT τ) τ := by
  have h := ((hasDerivAt_id τ).const_mul (2 * π * I)).cexp
  simp only [mul_one, id] at h
  unfold eT
  convert h using 1
  ring

theorem differentiable_eT : Differentiable ℂ eT := fun τ => (hasDerivAt_eT τ).differentiableAt

theorem eT_ne_zero (τ : ℂ) : eT τ ≠ 0 := Complex.exp_ne_zero _

theorem tpe_ne_zero (τ : ℂ) : 2 * π * I * eT τ ≠ 0 := by
  have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have := eT_ne_zero τ
  simp_all [Complex.I_ne_zero]

theorem eT_add_nat (τ : ℂ) (k : ℕ) : eT (τ + k) = eT τ := by
  unfold eT
  rw [mul_add, Complex.exp_add]
  have : cexp (2 * π * I * k) = 1 := by
    rw [show (2 * π * I * k : ℂ) = k * (2 * π * I) by ring]
    exact Complex.exp_nat_mul_two_pi_mul_I k
  rw [this, mul_one]

theorem norm_eT (τ : ℂ) : ‖eT τ‖ = Real.exp (-2 * π * τ.im) := by
  unfold eT
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

theorem norm_eT_lt_one {τ : ℂ} (h : 0 < τ.im) : ‖eT τ‖ < 1 := by
  rw [norm_eT, Real.exp_lt_one_iff]
  have := Real.pi_pos
  nlinarith

/-- Every point of the punctured unit disc is a value of `eT` on the upper half-plane. -/
theorem exists_eT_eq {q : ℂ} (h0 : q ≠ 0) (h1 : ‖q‖ < 1) : ∃ τ : ℂ, 0 < τ.im ∧ eT τ = q := by
  refine ⟨Complex.log q / (2 * π * I), ?_, ?_⟩
  · have e : Complex.log q / (2 * π * I) = (-(1 / (2 * π)) : ℝ) * I * Complex.log q := by
      have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      field_simp
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring_nf
      field_simp
    rw [e]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.mul_re, Complex.log_re, zero_mul, mul_zero, sub_zero, mul_one, zero_add]
    have hl : Real.log ‖q‖ < 0 := Real.log_neg (norm_pos_iff.2 h0) h1
    have := Real.pi_pos
    have : 0 < 1 / (2 * π) := by positivity
    nlinarith
  · unfold eT
    have : (2 * π * I : ℂ) ≠ 0 := by
      have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      simp_all [Complex.I_ne_zero]
    rw [mul_div_cancel₀ _ this, Complex.exp_log h0]

/-! ### `qD`: congruence, holomorphy, linearity -/

theorem deriv_eq_qD (F : ℂ → ℂ) (τ : ℂ) : deriv F τ = 2 * π * I * eT τ * qD F τ := by
  unfold qD
  field_simp [tpe_ne_zero τ]
  exact (mul_div_cancel_right₀ _ (eT_ne_zero τ)).symm

theorem qD_congr {F G : ℂ → ℂ} {τ : ℂ} (h : F =ᶠ[𝓝 τ] G) : qD F =ᶠ[𝓝 τ] qD G := by
  filter_upwards [h.deriv] with σ hσ
  simp only [qD, hσ]

theorem iter_congr {F G : ℂ → ℂ} {τ : ℂ} (h : F =ᶠ[𝓝 τ] G) (i : ℕ) :
    qD^[i] F =ᶠ[𝓝 τ] qD^[i] G := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact qD_congr ih

theorem iter_eqOn {F G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (h : EqOn F G U) (i : ℕ) :
    EqOn (qD^[i] F) (qD^[i] G) U := fun τ hτ =>
  (iter_congr (Filter.eventuallyEq_of_mem (hU.mem_nhds hτ) h) i).eq_of_nhds

theorem differentiableOn_qD {F : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) :
    DifferentiableOn ℂ (qD F) U :=
  (hF.deriv hU).div (((differentiable_eT.const_mul (2 * π * I)).differentiableOn))
    fun τ _ => tpe_ne_zero τ

theorem differentiableOn_iter {F : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : DifferentiableOn ℂ F U) (i : ℕ) : DifferentiableOn ℂ (qD^[i] F) U := by
  induction i with
  | zero => exact hF
  | succ i ih => rw [Function.iterate_succ_apply']; exact differentiableOn_qD hU ih

theorem qD_add {F G : ℂ → ℂ} {τ : ℂ} (hF : DifferentiableAt ℂ F τ) (hG : DifferentiableAt ℂ G τ) :
    qD (fun σ => F σ + G σ) τ = qD F τ + qD G τ := by
  simp only [qD]
  rw [show (fun σ => F σ + G σ) = F + G from rfl, deriv_add hF hG, add_div]

theorem iter_add {F G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hF : DifferentiableOn ℂ F U)
    (hG : DifferentiableOn ℂ G U) (i : ℕ) :
    EqOn (qD^[i] (fun σ => F σ + G σ)) (fun σ => qD^[i] F σ + qD^[i] G σ) U := by
  induction i with
  | zero => intro τ _; rfl
  | succ i ih =>
    intro τ hτ
    have h1 : qD^[i] (fun σ => F σ + G σ) =ᶠ[𝓝 τ] fun σ => qD^[i] F σ + qD^[i] G σ :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hτ) ih
    simp only [Function.iterate_succ_apply']
    rw [(qD_congr h1).eq_of_nhds]
    exact qD_add (((differentiableOn_iter hU hF i) τ hτ).differentiableAt (hU.mem_nhds hτ))
      (((differentiableOn_iter hU hG i) τ hτ).differentiableAt (hU.mem_nhds hτ))

theorem iter_const_mul (c : ℂ) (F : ℂ → ℂ) (i : ℕ) :
    qD^[i] (fun σ => c * F σ) = fun σ => c * qD^[i] F σ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    funext τ
    simp only [qD]
    rw [deriv_const_mul_field', mul_div_assoc]

theorem iter_zero_fun (i : ℕ) : qD^[i] (fun _ : ℂ => (0 : ℂ)) = fun _ => 0 := by
  have h := iter_const_mul 0 (fun _ => (0 : ℂ)) i
  simp only [zero_mul] at h
  exact h

theorem iter_sum {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : ∀ j ∈ s, DifferentiableOn ℂ (F j) U) (i : ℕ) :
    EqOn (qD^[i] (fun σ => ∑ j ∈ s, F j σ)) (fun σ => ∑ j ∈ s, qD^[i] (F j) σ) U := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro τ _
    simp only [Finset.sum_empty]
    rw [iter_zero_fun]
  | insert a s ha ih =>
    intro τ hτ
    have hs : ∀ j ∈ s, DifferentiableOn ℂ (F j) U := fun j hj => hF j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert ha]
    rw [iter_add hU (hF a (Finset.mem_insert_self a s)) (DifferentiableOn.fun_sum fun j hj => hs j hj) i hτ]
    simp only
    rw [ih hs hτ]

theorem iter_comp_add_nat (F : ℂ → ℂ) (k : ℕ) (i : ℕ) :
    qD^[i] (fun σ => F (σ + k)) = fun σ => qD^[i] F (σ + k) := by
  induction i generalizing F with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have : qD (fun σ => F (σ + k)) = fun σ => qD F (σ + k) := by
      funext τ
      simp only [qD]
      rw [deriv_comp_add_const F (k : ℂ) τ, eT_add_nat]
    rw [this, ih]

/-! ### The bridge to power series -/

/-- The function `τ ↦ ∑ fₙ e(τ)ⁿ`. -/
def gOf (f : PowerSeries ℂ) : ℂ → ℂ := fun τ => ev (eT τ) f

theorem qD_gOf {f : PowerSeries ℂ} (hf : PB f) {τ : ℂ} (hτ : 0 < τ.im) :
    qD (gOf f) τ = gOf (PowerSeries.derivative ℂ f) τ := by
  have h := (hasDerivAt_ev hf (norm_eT_lt_one hτ)).comp τ (hasDerivAt_eT τ)
  simp only [qD]
  unfold gOf
  have e : (fun z => ev z f) ∘ eT = fun τ => ev (eT τ) f := rfl
  rw [e] at h
  rw [h.deriv]
  field_simp [tpe_ne_zero τ]
  exact mul_div_cancel_right₀ _ (eT_ne_zero τ)

theorem iter_ev {f : PowerSeries ℂ} (hf : PB f) (i : ℕ) :
    EqOn (qD^[i] (gOf f)) (gOf ((PowerSeries.derivative ℂ)^[i] f)) UHP := by
  induction i generalizing f with
  | zero => intro τ _; rfl
  | succ i ih =>
    intro τ hτ
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h1 : EqOn (qD (gOf f)) (gOf (PowerSeries.derivative ℂ f)) UHP := fun σ hσ => qD_gOf hf hσ
    rw [iter_eqOn isOpen_UHP h1 i hτ]
    exact ih hf.deriv hτ

theorem differentiableOn_gOf {f : PowerSeries ℂ} (hf : PB f) : DifferentiableOn ℂ (gOf f) UHP :=
  fun τ hτ => ((hasDerivAt_ev hf (norm_eT_lt_one hτ)).comp τ
    (hasDerivAt_eT τ)).differentiableAt.differentiableWithinAt

/-! ### `evalJet` -/

theorem evalJet_congr (P : MvPolynomial ℕ (Polynomial ℂ)) {F G : ℂ → ℂ} {τ : ℂ}
    (h : F =ᶠ[𝓝 τ] G) : evalJet P F τ = evalJet P G τ := by
  unfold evalJet
  congr 1
  funext i
  exact (iter_congr h i).eq_of_nhds

theorem evalJet_eqOn (P : MvPolynomial ℕ (Polynomial ℂ)) {F G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (h : EqOn F G U) : EqOn (evalJet P F) (evalJet P G) U := fun τ hτ =>
  evalJet_congr P (Filter.eventuallyEq_of_mem (hU.mem_nhds hτ) h)

theorem differentiableOn_evalJet (P : MvPolynomial ℕ (Polynomial ℂ)) {F : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) : DifferentiableOn ℂ (evalJet P F) U := by
  unfold evalJet
  induction P using MvPolynomial.induction_on with
  | C p =>
    simp only [MvPolynomial.eval₂_C, Polynomial.coe_evalRingHom]
    exact (p.differentiable.comp differentiable_eT).differentiableOn
  | add p p' hp hp' =>
    simp only [MvPolynomial.eval₂_add]
    exact hp.add hp'
  | mul_X p j hp =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    exact hp.mul (differentiableOn_iter hU hF j)

theorem evalJet_gOf {f : PowerSeries ℂ} (hf : PB f) (P : MvPolynomial ℕ (Polynomial ℂ)) {τ : ℂ}
    (hτ : 0 < τ.im) : evalJet P (gOf f) τ = ev (eT τ) (evalD f P) := by
  rw [ev_evalD hf (norm_eT_lt_one hτ)]
  unfold evalJet
  congr 1
  funext i
  exact iter_ev hf i hτ

/-- **Reduction.**  It suffices to prove the separant statement for the `qD`-jets of `τ ↦ ∑ fₙ e(τ)ⁿ` on the
upper half-plane. -/
theorem ht_of_jets {f : PowerSeries ℂ} (hf : PB f)
    (h : ∀ (n : ℕ) (P : MvPolynomial ℕ (Polynomial ℂ)), (∀ j ∈ P.vars, j ≤ n) →
      (∀ τ : ℂ, 0 < τ.im → evalJet P (gOf f) τ = 0) →
      ∀ τ : ℂ, 0 < τ.im → evalJet (MvPolynomial.pderiv n P) (gOf f) τ = 0) :
    HyperT f := by
  refine ht_of_sep f fun n P hvars hP0 => ?_
  have hP : ∀ τ : ℂ, 0 < τ.im → evalJet P (gOf f) τ = 0 := by
    intro τ hτ
    rw [evalJet_gOf hf P hτ, hP0]
    simp [ev]
  have hS := h n P hvars hP
  set S := MvPolynomial.pderiv n P
  have hPB := hf.evalD S
  have hpunct : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → ev q (evalD f S) = 0 := by
    intro q h0 h1
    obtain ⟨τ, hτ, rfl⟩ := exists_eT_eq h0 h1
    rw [← evalJet_gOf hf S hτ]
    exact hS τ hτ
  have han : AnalyticOnNhd ℂ (fun z => ev z (evalD f S)) (ball 0 1) :=
    (differentiableOn_ev hPB).analyticOnNhd isOpen_ball
  have hz : ∀ q ∈ ball (0 : ℂ) 1, ev q (evalD f S) = 0 := by
    have hhalf : ((1 : ℂ) / 2) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]; norm_num
    have hev : (fun z => ev z (evalD f S)) =ᶠ[𝓝 ((1 : ℂ) / 2)] fun _ => 0 := by
      have hb : ball ((1 : ℂ) / 2) (1 / 2) ∈ 𝓝 ((1 : ℂ) / 2) := ball_mem_nhds _ (by norm_num)
      filter_upwards [hb] with z hz
      have hz1 : ‖z - 1 / 2‖ < 1 / 2 := by rwa [mem_ball, dist_eq_norm] at hz
      have hz0 : z ≠ 0 := by
        rintro rfl
        norm_num at hz1
      have hzn : ‖z‖ < 1 := by
        calc ‖z‖ = ‖(z - 1 / 2) + 1 / 2‖ := by ring_nf
          _ ≤ ‖z - 1 / 2‖ + ‖(1 : ℂ) / 2‖ := norm_add_le _ _
          _ < 1 := by norm_num; linarith
      exact hpunct z hz0 hzn
    exact fun q hq => han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball 0 1).isPreconnected hhalf hev hq
  exact eq_zero_of_ev hPB fun q hq => hz q (mem_ball_zero_iff.2 hq)

end

end HT.R

#print axioms HT.R.ht_of_jets
#print axioms HT.R.iter_sum
#print axioms HT.R.iter_comp_add_nat
#print axioms HT.R.exists_eT_eq
