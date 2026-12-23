import HTR0

/-!
# HTR1: the chain rule for differential polynomials, and a jet formula

* `hasDerivAt_eval₂`: `d/dt P(q; y(t)) = ∑ᵢ (∂P/∂Yᵢ)(q; y(t)) yᵢ'(t)`, the sum over any finite set of indices
  outside of which `yᵢ' = 0`.
* `jet_formula`: if `φ₀, φ₁, …` satisfy `φₗ' = β φₗ₊₁` on an open set `U`, then
  `qD^[i] (a₀ φ₀) = ∑_{l ≤ i} jco a₀ β i l · φₗ` on `U`, with coefficients `jco` defined by a recursion that does
  not involve the `φₗ`.  The coefficients are holomorphic wherever `a₀` and `β` are.
* `iter_bound`: polynomial bounds for the derivatives of a function near `0` (in `|arg τ| < π/2`) give polynomial
  bounds for its `qD`-iterates there.
-/

namespace HT.R

open Complex Filter Topology Metric HT.W Set Real

noncomputable section

/-! ### Chain rule -/

theorem hasDerivAt_eval₂ (P : MvPolynomial ℕ (Polynomial ℂ)) (q : ℂ) (s : Finset ℕ)
    {y : ℕ → ℂ → ℂ} {y' : ℕ → ℂ} {t : ℂ} (hy : ∀ i, HasDerivAt (y i) (y' i) t)
    (hs : ∀ i, i ∉ s → y' i = 0) :
    HasDerivAt (fun u => MvPolynomial.eval₂ (Polynomial.evalRingHom q) (fun i => y i u) P)
      (∑ i ∈ s, MvPolynomial.eval₂ (Polynomial.evalRingHom q) (fun i => y i t)
        (MvPolynomial.pderiv i P) * y' i) t := by
  classical
  induction P using MvPolynomial.induction_on with
  | C p =>
    simp only [MvPolynomial.eval₂_C, MvPolynomial.pderiv_C, MvPolynomial.eval₂_zero, zero_mul,
      Finset.sum_const_zero]
    exact hasDerivAt_const t _
  | add p p' hp hp' =>
    simp only [MvPolynomial.eval₂_add, map_add, add_mul, Finset.sum_add_distrib]
    exact hp.add hp'
  | mul_X p n hp =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    have h := hp.mul (hy n)
    convert h using 1
    set φ := Polynomial.evalRingHom q
    set v : ℕ → ℂ := fun i => y i t
    have key : ∀ i, MvPolynomial.eval₂ φ v (MvPolynomial.pderiv i (p * MvPolynomial.X n)) =
        MvPolynomial.eval₂ φ v (MvPolynomial.pderiv i p) * v n +
          MvPolynomial.eval₂ φ v p * (if i = n then 1 else 0) := by
      intro i
      rw [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, smul_eq_mul,
        MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul,
        MvPolynomial.eval₂_X]
      by_cases h : i = n
      · subst h
        simp only [Pi.single_eq_same, MvPolynomial.eval₂_one, if_true]
        ring
      · rw [Pi.single_eq_of_ne' h, if_neg h]
        simp only [MvPolynomial.eval₂_zero]
        ring
    simp only [key, add_mul, Finset.sum_add_distrib]
    have h2 : ∑ i ∈ s, MvPolynomial.eval₂ φ v p * (if i = n then 1 else 0) * y' i =
        MvPolynomial.eval₂ φ v p * y' n := by
      have : ∀ i, MvPolynomial.eval₂ φ v p * (if i = n then 1 else 0) * y' i =
          if i = n then MvPolynomial.eval₂ φ v p * y' n else 0 := by
        intro i; split_ifs with h <;> simp [h]
      rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_ite_eq']
      split_ifs with hn
      · rfl
      · rw [hs n hn, mul_zero]
    rw [h2, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

/-! ### The jet formula -/

/-- Coefficients of the jet formula `qD^[i] (a₀ φ₀) = ∑ₗ jco a₀ β i l · φₗ`. -/
def jco (a₀ β : ℂ → ℂ) : ℕ → ℕ → ℂ → ℂ
  | 0, 0 => a₀
  | 0, _ + 1 => fun _ => 0
  | i + 1, 0 => fun σ => deriv (jco a₀ β i 0) σ / (2 * π * I * eT σ)
  | i + 1, l + 1 => fun σ =>
      (deriv (jco a₀ β i (l + 1)) σ + β σ * jco a₀ β i l σ) / (2 * π * I * eT σ)

theorem jco_eq_zero (a₀ β : ℂ → ℂ) {i l : ℕ} (h : i < l) : jco a₀ β i l = fun _ => 0 := by
  induction i generalizing l with
  | zero =>
    obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    rfl
  | succ i ih =>
    obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    funext σ
    simp only [jco]
    rw [ih (by omega), ih (by omega)]
    simp

theorem jco_diff {a₀ β : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V) (ha : DifferentiableOn ℂ a₀ V)
    (hβ : DifferentiableOn ℂ β V) (i l : ℕ) : DifferentiableOn ℂ (jco a₀ β i l) V := by
  have hT : DifferentiableOn ℂ (fun σ => 2 * π * I * eT σ) V :=
    (differentiable_eT.const_mul (2 * π * I)).differentiableOn
  induction i generalizing l with
  | zero =>
    cases l with
    | zero => exact ha
    | succ l => exact differentiableOn_const 0
  | succ i ih =>
    cases l with
    | zero => exact ((ih 0).deriv hV).div hT fun σ _ => tpe_ne_zero σ
    | succ l =>
      exact (((ih (l + 1)).deriv hV).add (hβ.mul (ih l))).div hT fun σ _ => tpe_ne_zero σ

theorem jet_formula {a₀ β : ℂ → ℂ} {V U : Set ℂ} (hV : IsOpen V) (hU : IsOpen U) (hUV : U ⊆ V)
    (ha : DifferentiableOn ℂ a₀ V) (hβ : DifferentiableOn ℂ β V) {φ : ℕ → ℂ → ℂ}
    (hφ : ∀ l, ∀ σ ∈ U, HasDerivAt (φ l) (β σ * φ (l + 1) σ) σ) (i : ℕ) :
    EqOn (qD^[i] (fun σ => a₀ σ * φ 0 σ))
      (fun σ => ∑ l ∈ Finset.range (i + 1), jco a₀ β i l σ * φ l σ) U := by
  induction i with
  | zero => intro σ _; simp [jco]
  | succ i ih =>
    intro σ hσ
    set G : ℂ → ℂ := fun σ => ∑ l ∈ Finset.range (i + 1), jco a₀ β i l σ * φ l σ with hG
    have h1 : qD^[i] (fun σ => a₀ σ * φ 0 σ) =ᶠ[𝓝 σ] G :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hσ) ih
    rw [Function.iterate_succ_apply', (qD_congr h1).eq_of_nhds]
    set d : ℕ → ℂ := fun l => deriv (jco a₀ β i l) σ with hd
    set c : ℕ → ℂ := fun l => jco a₀ β i l σ with hc
    have hjd : ∀ l, HasDerivAt (jco a₀ β i l) (d l) σ := fun l =>
      ((jco_diff hV ha hβ i l) σ (hUV hσ)).differentiableAt (hV.mem_nhds (hUV hσ)) |>.hasDerivAt
    have hGd : HasDerivAt G (∑ l ∈ Finset.range (i + 1),
        (d l * φ l σ + c l * (β σ * φ (l + 1) σ))) σ := by
      rw [hG]
      exact HasDerivAt.fun_sum fun l _ => (hjd l).mul (hφ l σ hσ)
    have hdi : d (i + 1) = 0 := by
      simp only [hd]
      rw [jco_eq_zero a₀ β (Nat.lt_succ_self i)]
      simp
    simp only [qD]
    rw [hGd.deriv]
    have e1 : ∑ l ∈ Finset.range (i + 1 + 1), jco a₀ β (i + 1) l σ * φ l σ =
        (d 0 * φ 0 σ + ∑ l ∈ Finset.range (i + 1), (d (l + 1) + β σ * c l) * φ (l + 1) σ) /
          (2 * π * I * eT σ) := by
      rw [Finset.sum_range_succ', add_comm, add_div, Finset.sum_div]
      simp only [jco, hd, hc]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun l _ => ?_
        ring
    rw [e1]
    congr 1
    rw [Finset.sum_add_distrib, Finset.sum_range_succ' (fun l => d l * φ l σ)]
    have e2 : ∑ l ∈ Finset.range (i + 1), (d (l + 1) + β σ * c l) * φ (l + 1) σ =
        ∑ l ∈ Finset.range i, d (l + 1) * φ (l + 1) σ +
          ∑ l ∈ Finset.range (i + 1), c l * (β σ * φ (l + 1) σ) := by
      have : ∑ l ∈ Finset.range (i + 1), (d (l + 1) + β σ * c l) * φ (l + 1) σ =
          ∑ l ∈ Finset.range (i + 1), d (l + 1) * φ (l + 1) σ +
            ∑ l ∈ Finset.range (i + 1), c l * (β σ * φ (l + 1) σ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        ring
      rw [this, Finset.sum_range_succ (fun l => d (l + 1) * φ (l + 1) σ), hdi, zero_mul, add_zero]
    rw [e2]
    ring

/-! ### From bounds on derivatives to bounds on `qD`-iterates -/

theorem iter_eq_sum_iteratedDeriv {N : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hN : DifferentiableOn ℂ N U) (i : ℕ) :
    EqOn (qD^[i] N)
      (fun σ => ∑ l ∈ Finset.range (i + 1), jco (fun _ => 1) (fun _ => 1) i l σ * iteratedDeriv l N σ) U := by
  have hφ : ∀ l, ∀ σ ∈ U, HasDerivAt (iteratedDeriv l N)
      ((fun _ => (1 : ℂ)) σ * iteratedDeriv (l + 1) N σ) σ := by
    intro l σ hσ
    rw [one_mul, iteratedDeriv_succ]
    have : DifferentiableAt ℂ (iteratedDeriv l N) σ := by
      rw [iteratedDeriv_eq_iterate]
      exact (((hN.analyticOnNhd hU).iterated_deriv l) σ hσ).differentiableAt
    exact this.hasDerivAt
  have h := jet_formula isOpen_univ hU (subset_univ U) (differentiableOn_const 1)
    (differentiableOn_const 1) hφ i
  have e : (fun σ => (fun _ => (1 : ℂ)) σ * iteratedDeriv 0 N σ) = N := by
    funext σ; simp
  rw [e] at h
  exact h

theorem iter_bound {N : ℂ → ℂ} (hN : DifferentiableOn ℂ N slitPlane)
    (hNb : ∀ i, ∃ C K : ℝ, ∀ τ, τ ≠ 0 → ‖τ‖ ≤ 1 → 0 ≤ τ.re → ‖iteratedDeriv i N τ‖ ≤ C * ‖τ‖ ^ (-K))
    (i : ℕ) : ∃ (C : ℝ) (K : ℕ), ∀ τ : ℂ, τ ≠ 0 → ‖τ‖ ≤ 1 → 0 < τ.re →
      ‖qD^[i] N τ‖ ≤ C * ‖τ⁻¹‖ ^ K := by
  choose C K hCK using hNb
  have hM : ∀ l, ∃ M : ℝ, ∀ σ ∈ closedBall (0 : ℂ) 1,
      ‖jco (fun _ => 1) (fun _ => 1) i l σ‖ ≤ M := fun l =>
    (isCompact_closedBall 0 1).exists_bound_of_continuousOn
      ((jco_diff isOpen_univ (differentiableOn_const 1) (differentiableOn_const 1) i l).continuousOn.mono
        (subset_univ _))
  choose M hM using hM
  set Kn : ℕ := ∑ l ∈ Finset.range (i + 1), ⌈K l⌉₊ with hKn
  refine ⟨∑ l ∈ Finset.range (i + 1), max (M l) 0 * max (C l) 0, Kn, fun τ hτ0 hτ1 hτre => ?_⟩
  have hslit : τ ∈ slitPlane := mem_slitPlane_iff.2 (Or.inl hτre)
  rw [iter_eq_sum_iteratedDeriv isOpen_slitPlane hN i hslit, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl => ?_)
  have hτpos : 0 < ‖τ‖ := norm_pos_iff.2 hτ0
  have hpow : ‖τ‖ ^ (-K l) ≤ ‖τ⁻¹‖ ^ Kn := by
    have hK1 : K l ≤ (Kn : ℝ) := by
      have h1 : K l ≤ (⌈K l⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ⌈K l⌉₊ ≤ Kn := Finset.single_le_sum (f := fun l => ⌈K l⌉₊)
        (fun _ _ => Nat.zero_le _) hl
      exact h1.trans (by exact_mod_cast h2)
    calc ‖τ‖ ^ (-K l) ≤ ‖τ‖ ^ (-(Kn : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge hτpos hτ1 (by linarith)
      _ = ‖τ⁻¹‖ ^ Kn := by
          rw [Real.rpow_neg hτpos.le, Real.rpow_natCast, norm_inv, inv_pow]
  have hD := hCK l τ hτ0 hτ1 hτre.le
  have hJ := hM l τ (by rw [mem_closedBall_zero_iff]; exact hτ1)
  rw [norm_mul]
  have hx : 0 ≤ ‖τ‖ ^ (-K l) := Real.rpow_nonneg (norm_nonneg _) _
  calc ‖jco (fun _ => 1) (fun _ => 1) i l τ‖ * ‖iteratedDeriv l N τ‖
      ≤ max (M l) 0 * (max (C l) 0 * ‖τ‖ ^ (-K l)) := by
        refine mul_le_mul (hJ.trans (le_max_left _ _)) (hD.trans ?_) (norm_nonneg _)
          (le_max_right _ _)
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) hx
    _ ≤ max (M l) 0 * (max (C l) 0 * ‖τ⁻¹‖ ^ Kn) := by
        gcongr
    _ = max (M l) 0 * max (C l) 0 * ‖τ⁻¹‖ ^ Kn := by ring

end

end HT.R

#print axioms HT.R.hasDerivAt_eval₂
#print axioms HT.R.jet_formula
#print axioms HT.R.iter_bound
