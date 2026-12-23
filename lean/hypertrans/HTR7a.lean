import HTR2
import HTR6

/-!
# HTR7: Proposition 4 (the separant vanishes) and Theorem A

`theoremA`: let `f` be a power series with polynomially bounded coefficients, `g τ = ∑ fₙ e(τ)ⁿ`, `κ, m ≥ 1`,
`H` holomorphic on the unit disc with `H 0 = 0` and `H ≢ 0`, and `(h|0)(τ) = τ^{-κ} H(e(-1/(mτ)))`.  Suppose that on
the upper half-plane `g = N + h|0` and `Np = g + h|0`, where `N` is holomorphic on `ℂ ∖ (-∞, 0]` with
`‖N^{(i)}(τ)‖ ≤ Cᵢ ‖τ‖^{-Kᵢ}` for `0 < ‖τ‖ ≤ 1`, `Re τ ≥ 0`, and `Np` is holomorphic on `ℂ ∖ [0, ∞)`.  Then `f`
satisfies no algebraic differential equation over `ℂ[q]`.

Proof of Proposition 4 (`prop4`).  Fix parameters `c₀ = … = cₙ = t ∈ (0, 1)`.  Differentiating the relation of
Proposition 3 in `c_j` shows that `v_j = cusp_j(c_j)` built from `θH = Y H'(Y)` solves the linearised equation
`∑ᵢ Sᵢ qD^[i] v = 0`, `Sᵢ = (∂P/∂Yᵢ)[F]` (`lin_eq`; the `qD`-jet of the derivative comes from the jet formula applied
to `θH`, so no mixed partial derivatives occur).  If `Sₙ ≢ 0`, the `n + 1` solutions are dependent (`ode_dependent`);
then `v_{j0}` stays bounded near the cusp `-j0`, and periodicity forces `θH = 0`, so `H` is constant, so `H = 0`
(`no_dep`).  Hence `Sₙ[F] = 0`, and `t → 1` gives `(∂P/∂Yₙ)[g] = 0`.
-/

namespace HT.R

open Complex Filter Topology Metric HT.W Set Real

noncomputable section

theorem iter_sub {F G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hF : DifferentiableOn ℂ F U)
    (hG : DifferentiableOn ℂ G U) (i : ℕ) :
    EqOn (qD^[i] (fun σ => F σ - G σ)) (fun σ => qD^[i] F σ - qD^[i] G σ) U := by
  intro τ hτ
  have e : (fun σ => F σ - G σ) = fun σ => F σ + (-1) * G σ := by funext σ; ring
  rw [e, iter_add hU hF (hG.const_mul (-1)) i hτ]
  simp only [iter_const_mul]
  ring

/-- The `qD`-jet of `cusp_j`, with a free variable `Y`. -/
def Jc (κ m : ℕ) (H : ℂ → ℂ) (j i : ℕ) (τ Y : ℂ) : ℂ :=
  ∑ l ∈ Finset.range (i + 1), cco κ m (-(j : ℝ)) i l τ * Hθ H l Y

/-- The `qD`-jet of `Ffam`. -/
def jetF (g : ℂ → ℂ) (κ m : ℕ) (H : ℂ → ℂ) (c : ℕ → ℂ) (K i : ℕ) (τ : ℂ) : ℂ :=
  qD^[i] g τ + ∑ j ∈ Finset.range K, (2 : ℂ) ^ j *
    (Jc κ m H j i τ (c j * cE m (-(j : ℝ)) τ) - Jc κ m H j i τ (cE m (-(j : ℝ)) τ))

theorem iter_Ffam {f : PowerSeries ℂ} (hf : PB f) {κ m : ℕ} (hm : m ≠ 0) {H : ℂ → ℂ}
    (hH : DifferentiableOn ℂ H (ball 0 1)) {c : ℕ → ℂ} (hc : ∀ j, ‖c j‖ ≤ 1) (K i : ℕ) {τ : ℂ}
    (hτ : 0 < τ.im) : qD^[i] (Ffam (gOf f) κ m H c K) τ = jetF (gOf f) κ m H c K i τ := by
  have hd : ∀ j, ∀ a : ℂ, ‖a‖ ≤ 1 → DifferentiableOn ℂ (cusp κ m (-(j : ℝ)) H a) UHP :=
    fun j a ha => (cusp_diff hm _ hH a).mono (UHP_subset_Uc hm _ ha)
  have hdj : ∀ j ∈ Finset.range K, DifferentiableOn ℂ (fun σ => (2 : ℂ) ^ j *
      (cusp κ m (-(j : ℝ)) H (c j) σ - cusp κ m (-(j : ℝ)) H 1 σ)) UHP :=
    fun j _ => ((hd j (c j) (hc j)).sub (hd j 1 (by simp))).const_mul _
  unfold Ffam jetF
  rw [iter_add isOpen_UHP (differentiableOn_gOf hf) (DifferentiableOn.fun_sum hdj) i hτ]
  simp only
  rw [iter_sum _ isOpen_UHP hdj i hτ]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iter_const_mul]
  beta_reduce
  rw [iter_sub isOpen_UHP (hd j (c j) (hc j)) (hd j 1 (by simp)) i hτ]
  beta_reduce
  rw [cusp_jet hm _ hH (c j) i (UHP_subset_Uc hm _ (hc j) hτ),
    cusp_jet hm _ hH 1 i (UHP_subset_Uc hm _ (by simp) hτ)]
  simp only [one_mul, Jc]

/-- The linearised equation at the parameter `c`: `v_{j0} = cusp_{j0}(c_{j0})` built from `θH` solves
`∑ᵢ (∂P/∂Yᵢ)[Ffam] · qD^[i] v = 0`. -/
theorem lin_eq {f : PowerSeries ℂ} (hf : PB f) {κ m : ℕ} (hm : m ≠ 0) {H N Np : ℂ → ℂ}
    (hH : DifferentiableOn ℂ H (ball 0 1))
    (hN : DifferentiableOn ℂ N slitPlane)
    (hNb : ∀ i, ∃ C K : ℝ, ∀ τ, τ ≠ 0 → ‖τ‖ ≤ 1 → 0 ≤ τ.re → ‖iteratedDeriv i N τ‖ ≤ C * ‖τ‖ ^ (-K))
    (hNp : DifferentiableOn ℂ Np {τ | -τ ∈ slitPlane})
    (hgN : ∀ τ, 0 < τ.im → gOf f τ = N τ + slash κ m H τ)
    (hgNp : ∀ τ, 0 < τ.im → Np τ = gOf f τ + slash κ m H τ)
    (n : ℕ) (P : MvPolynomial ℕ (Polynomial ℂ)) (hvars : ∀ j ∈ P.vars, j ≤ n)
    (hP : ∀ τ, 0 < τ.im → evalJet P (gOf f) τ = 0) (c : ℕ → ℂ) (hc : ∀ j, ‖c j‖ < 1)
    {j0 : ℕ} (hj0 : j0 ≤ n) {τ : ℂ} (hτ : 0 < τ.im) :
    ∑ i ∈ Finset.range (n + 1), evalJet (MvPolynomial.pderiv i P) (Ffam (gOf f) κ m H c (n + 1)) τ *
      qD^[i] (cusp κ m (-(j0 : ℝ)) (thetaOp H) (c j0)) τ = 0 := by
  classical
  set g := gOf f with hgdef
  set K := n + 1 with hK
  have hjK : j0 < K := by omega
  set E := cE m (-(j0 : ℝ)) τ with hE
  have hEn : ‖E‖ < 1 := norm_cE_lt_one hm hτ
  have hcE : ‖c j0 * E‖ < 1 := by
    rw [norm_mul]
    calc ‖c j0‖ * ‖E‖ ≤ 1 * ‖E‖ := mul_le_mul_of_nonneg_right (hc j0).le (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hEn
  set y : ℕ → ℂ → ℂ := fun i t => jetF g κ m H (Function.update c j0 t) K i τ with hy
  have hyid : ∀ i t, y i t = jetF g κ m H c K i τ +
      (2 : ℂ) ^ j0 * (Jc κ m H j0 i τ (t * E) - Jc κ m H j0 i τ (c j0 * E)) := by
    intro i t
    simp only [hy, jetF]
    rw [add_assoc]
    congr 1
    have : ∀ j, (2 : ℂ) ^ j * (Jc κ m H j i τ (Function.update c j0 t j * cE m (-(j : ℝ)) τ) -
        Jc κ m H j i τ (cE m (-(j : ℝ)) τ)) = (2 : ℂ) ^ j * (Jc κ m H j i τ (c j * cE m (-(j : ℝ)) τ) -
        Jc κ m H j i τ (cE m (-(j : ℝ)) τ)) + (if j = j0 then (2 : ℂ) ^ j0 *
          (Jc κ m H j0 i τ (t * E) - Jc κ m H j0 i τ (c j0 * E)) else 0) := by
      intro j
      by_cases h : j = j0
      · rw [h, Function.update_self, if_pos rfl]; ring
      · rw [Function.update_of_ne h, if_neg h, add_zero]
    rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib, Finset.sum_ite_eq',
      if_pos (Finset.mem_range.2 hjK)]
  -- derivatives in `t`
  set y' : ℕ → ℂ := fun i => if i ≤ n then (2 : ℂ) ^ j0 *
    ∑ l ∈ Finset.range (i + 1), cco κ m (-(j0 : ℝ)) i l τ * (deriv (Hθ H l) (c j0 * E) * E) else 0
    with hy'
  set yt : ℕ → ℂ → ℂ := fun i t => if i ≤ n then y i t else y i (c j0) with hyt
  have hJd : ∀ i, HasDerivAt (fun t => Jc κ m H j0 i τ (t * E))
      (∑ l ∈ Finset.range (i + 1), cco κ m (-(j0 : ℝ)) i l τ * (deriv (Hθ H l) (c j0 * E) * E)) (c j0) := by
    intro i
    simp only [Jc]
    refine HasDerivAt.fun_sum fun l _ => HasDerivAt.const_mul _ ?_
    have hY : c j0 * E ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; exact hcE
    have h1 := (((Hθ_diff hH l) _ hY).differentiableAt (isOpen_ball.mem_nhds hY)).hasDerivAt
    have h2 := h1.comp (c j0) ((hasDerivAt_id (c j0)).mul_const E)
    simpa only [id, one_mul, Function.comp_def] using h2
  have hyd : ∀ i, HasDerivAt (yt i) (y' i) (c j0) := by
    intro i
    by_cases hi : i ≤ n
    · have e : yt i = fun t => jetF g κ m H c K i τ +
          (2 : ℂ) ^ j0 * (Jc κ m H j0 i τ (t * E) - Jc κ m H j0 i τ (c j0 * E)) := by
        funext t; simp only [hyt, hi, if_true]; exact hyid i t
      rw [e]
      simp only [hy', hi, if_true]
      exact (((hJd i).sub_const _).const_mul _).const_add _
    · have e : yt i = fun _ => y i (c j0) := by funext t; simp only [hyt, hi, if_false]
      rw [e]
      simp only [hy', hi, if_false]
      exact hasDerivAt_const _ _
  have hchain := hasDerivAt_eval₂ P (eT τ) (Finset.range (n + 1)) hyd fun i hi => by
    simp only [hy']
    rw [if_neg]
    intro h; exact hi (Finset.mem_range.2 (by omega))
  -- the function of `t` vanishes near `c j0`
  have hzero : (fun t => MvPolynomial.eval₂ (Polynomial.evalRingHom (eT τ)) (fun i => yt i t) P) =ᶠ[𝓝 (c j0)]
      fun _ => 0 := by
    have hb : ball (0 : ℂ) 1 ∈ 𝓝 (c j0) := isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; exact hc j0)
    filter_upwards [hb] with t ht
    rw [mem_ball_zero_iff] at ht
    have hupd : ∀ j, ‖Function.update c j0 t j‖ < 1 := by
      intro j
      by_cases h : j = j0
      · rw [h, Function.update_self]; exact ht
      · rw [Function.update_of_ne h]; exact hc j
    rw [eval₂_congr_vars _ P (g₂ := fun i => y i t) fun j hj => by simp [hyt, hvars j hj]]
    have := prop3 hf hm hH hN hNb hNp hgN hgNp P hP (Function.update c j0 t) hupd K τ hτ
    rw [← this]
    unfold evalJet
    congr 1
    funext i
    exact (iter_Ffam hf hm hH (fun j => (hupd j).le) K i hτ).symm
  have h0 := hchain.unique ((hasDerivAt_const (c j0) (0 : ℂ)).congr_of_eventuallyEq hzero)
  -- identify the coefficients
  have hytc : (fun i => yt i (c j0)) = fun i => qD^[i] (Ffam g κ m H c K) τ := by
    funext i
    have : yt i (c j0) = y i (c j0) := by simp only [hyt]; split_ifs <;> rfl
    rw [this, hy]
    simp only [Function.update_eq_self]
    exact (iter_Ffam hf hm hH (fun j => (hc j).le) K i hτ).symm
  rw [hytc] at h0
  have hth : DifferentiableOn ℂ (thetaOp H) (ball 0 1) := by
    have := Hθ_diff hH 1
    simpa [Hθ] using this
  have hv : ∀ i, qD^[i] (cusp κ m (-(j0 : ℝ)) (thetaOp H) (c j0)) τ =
      ∑ l ∈ Finset.range (i + 1), cco κ m (-(j0 : ℝ)) i l τ * (c j0 * E * deriv (Hθ H l) (c j0 * E)) := by
    intro i
    rw [cusp_jet hm _ hth (c j0) i (UHP_subset_Uc hm _ (hc j0).le hτ)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Hθ_succ, Hθ_succ']
    rfl
  have h2 : ∀ i ∈ Finset.range (n + 1),
      evalJet (MvPolynomial.pderiv i P) (Ffam g κ m H c K) τ *
        qD^[i] (cusp κ m (-(j0 : ℝ)) (thetaOp H) (c j0)) τ =
      c j0 / (2 : ℂ) ^ j0 * (MvPolynomial.eval₂ (Polynomial.evalRingHom (eT τ))
        (fun i => qD^[i] (Ffam g κ m H c K) τ) (MvPolynomial.pderiv i P) * y' i) := by
    intro i hi
    have hin : i ≤ n := by have := Finset.mem_range.1 hi; omega
    simp only [hy', hin, if_true, hv i, evalJet]
    have : (2 : ℂ) ^ j0 ≠ 0 := pow_ne_zero _ two_ne_zero
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    field_simp
  rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, h0, mul_zero]

end

end HT.R

#print axioms HT.R.lin_eq
#print axioms HT.R.iter_Ffam
