import HTR0
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# HTR2: solutions of a linear `qD`-equation of order `n`

`ode_dependent`: on a disc `V`, let `S₀, …, Sₙ` be holomorphic with `Sₙ` zero-free, and let `v₀, …, vₙ` be
holomorphic solutions of `∑ᵢ Sᵢ · qD^[i] v = 0`.  Then some nontrivial linear combination `∑ αⱼ vⱼ` vanishes on `V`.

Proof.  Choose `α ≠ 0` with `qD^[i] (∑ αⱼ vⱼ) = 0` at the centre for `i < n` (`n + 1` unknowns, `n` equations).  The
functions `∑_{i<n} bᵢ · qD^[i] w`, with `bᵢ` holomorphic on `V`, are stable under `d/dτ` (because of the equation),
so every derivative of `w = ∑ αⱼ vⱼ` vanishes at the centre, and `w = 0` on `V` by Taylor's formula.
-/

namespace HT.R

open Complex Filter Topology Metric Set Real

noncomputable section

/-- Linear algebra: `n + 1` vectors in `ℂⁿ` are dependent. -/
theorem exists_dep (n : ℕ) (M : ℕ → ℕ → ℂ) :
    ∃ α : ℕ → ℂ, (∃ j ≤ n, α j ≠ 0) ∧
      ∀ i < n, ∑ j ∈ Finset.range (n + 1), α j * M i j = 0 := by
  set A : Matrix (Fin n) (Fin (n + 1)) ℂ := fun i j => M i j
  have hlt : Module.finrank ℂ (Fin n → ℂ) < Module.finrank ℂ (Fin (n + 1) → ℂ) := by
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun]; omega
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt
    (f := Matrix.mulVecLin A) hlt)
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
  obtain ⟨j0, hj0⟩ : ∃ j, x j ≠ 0 := by
    by_contra h
    push Not at h
    exact hx0 (funext h)
  refine ⟨fun j => if h : j < n + 1 then x ⟨j, h⟩ else 0, ⟨j0, by omega, ?_⟩, fun i hi => ?_⟩
  · simp only [Fin.is_lt, dif_pos]
    exact hj0
  · have h1 := congrFun hx ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, A] at h1
    rw [Finset.sum_range]
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Fin.is_lt, dif_pos, Fin.eta]
    ring

theorem ode_dependent {τ0 : ℂ} {R : ℝ} {n : ℕ} {S : ℕ → ℂ → ℂ}
    (hS : ∀ i, DifferentiableOn ℂ (S i) (ball τ0 R)) (hSn : ∀ τ ∈ ball τ0 R, S n τ ≠ 0)
    {v : ℕ → ℂ → ℂ} (hv : ∀ j, DifferentiableOn ℂ (v j) (ball τ0 R))
    (hode : ∀ j ≤ n, ∀ τ ∈ ball τ0 R, ∑ i ∈ Finset.range (n + 1), S i τ * qD^[i] (v j) τ = 0) :
    ∃ α : ℕ → ℂ, (∃ j ≤ n, α j ≠ 0) ∧
      ∀ τ ∈ ball τ0 R, ∑ j ∈ Finset.range (n + 1), α j * v j τ = 0 := by
  set V := ball τ0 R with hVdef
  have hV : IsOpen V := isOpen_ball
  obtain ⟨α, hα0, hα⟩ := exists_dep n fun i j => qD^[i] (v j) τ0
  refine ⟨α, hα0, ?_⟩
  set w : ℂ → ℂ := fun τ => ∑ j ∈ Finset.range (n + 1), α j * v j τ with hw
  have hwd : DifferentiableOn ℂ w V :=
    DifferentiableOn.fun_sum fun j _ => (hv j).const_mul (α j)
  have hW : ∀ i, ∀ τ ∈ V, qD^[i] w τ = ∑ j ∈ Finset.range (n + 1), α j * qD^[i] (v j) τ := by
    intro i τ hτ
    rw [hw, iter_sum _ hV (fun j _ => (hv j).const_mul (α j)) i hτ]
    simp only [iter_const_mul]
  intro τ hτ
  by_cases hR : R ≤ 0
  · exfalso
    rw [hVdef, mem_ball] at hτ
    linarith [dist_nonneg (x := τ) (y := τ0)]
  have hτ0 : τ0 ∈ V := mem_ball_self (by linarith)
  have hwode : ∀ τ ∈ V, ∑ i ∈ Finset.range (n + 1), S i τ * qD^[i] w τ = 0 := by
    intro τ hτ
    simp only [hW _ τ hτ, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j hj => ?_
    have := hode j (by have := Finset.mem_range.1 hj; omega) τ hτ
    rw [← mul_zero (α j), ← this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hinit : ∀ i < n, qD^[i] w τ0 = 0 := by
    intro i hi
    rw [hW i τ0 hτ0]
    exact hα i hi
  -- the case `n = 0`
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h1 := hwode τ hτ
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Function.iterate_zero, id] at h1
    exact (mul_eq_zero.1 h1).resolve_left (hSn τ hτ)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set W : ℕ → ℂ → ℂ := fun i => qD^[i] w with hWdef
  have hWd : ∀ i, DifferentiableOn ℂ (W i) V := fun i => differentiableOn_iter hV hwd i
  set T : ℂ → ℂ := fun τ => 2 * π * I * eT τ with hT
  have hTd : DifferentiableOn ℂ T V := (differentiable_eT.const_mul (2 * π * I)).differentiableOn
  -- the module spanned by `W 0, …, W m` over the functions holomorphic on `V`
  let Sp : (ℂ → ℂ) → Prop := fun f => ∃ b : ℕ → ℂ → ℂ, (∀ i, DifferentiableOn ℂ (b i) V) ∧
    ∀ τ ∈ V, f τ = ∑ i ∈ Finset.range (m + 1), b i τ * W i τ
  have hlast : ∀ τ ∈ V, W (m + 1) τ =
      -(S (m + 1) τ)⁻¹ * ∑ i ∈ Finset.range (m + 1), S i τ * W i τ := by
    intro τ hτ
    have h1 := hwode τ hτ
    rw [Finset.sum_range_succ] at h1
    have h2 := hSn τ hτ
    field_simp
    linear_combination h1
  have hderiv : ∀ f, Sp f → Sp (deriv f) := by
    rintro f ⟨b, hb, hf⟩
    let sh : ℕ → ℂ → ℂ := fun i => if i = 0 then fun _ => 0 else b (i - 1)
    have hsh : ∀ i, DifferentiableOn ℂ (sh i) V := by
      intro i
      by_cases hi : i = 0
      · simp only [sh, hi, if_true]; exact differentiableOn_const 0
      · simp only [sh, hi, if_false]; exact hb (i - 1)
    refine ⟨fun i τ => deriv (b i) τ + T τ * sh i τ +
      T τ * b m τ * (-(S i τ / S (m + 1) τ)), fun i => ?_, fun τ hτ => ?_⟩
    · exact (((hb i).deriv hV).add (hTd.mul (hsh i))).add
        ((hTd.mul (hb m)).mul (((hS i).div (hS (m + 1)) hSn).neg))
    · have h1 : f =ᶠ[𝓝 τ] fun τ => ∑ i ∈ Finset.range (m + 1), b i τ * W i τ :=
        Filter.eventuallyEq_of_mem (hV.mem_nhds hτ) hf
      rw [h1.deriv_eq]
      have hb' : ∀ i, HasDerivAt (b i) (deriv (b i) τ) τ := fun i =>
        (((hb i) τ hτ).differentiableAt (hV.mem_nhds hτ)).hasDerivAt
      have hW' : ∀ i, HasDerivAt (W i) (T τ * W (i + 1) τ) τ := by
        intro i
        have := (((hWd i) τ hτ).differentiableAt (hV.mem_nhds hτ)).hasDerivAt
        rw [deriv_eq_qD] at this
        simpa only [hWdef, hT, Function.iterate_succ_apply'] using this
      rw [(HasDerivAt.fun_sum fun i _ => (hb' i).fun_mul (hW' i)).deriv]
      have e1 : ∑ i ∈ Finset.range (m + 1), b i τ * (T τ * W (i + 1) τ) =
          ∑ i ∈ Finset.range (m + 1), T τ * sh i τ * W i τ +
            T τ * b m τ * W (m + 1) τ := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ']
        simp only [sh, Nat.add_sub_cancel, Nat.succ_ne_zero, if_false, if_true, mul_zero, zero_mul,
          add_zero]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          ring
        · ring
      rw [Finset.sum_congr rfl fun i _ => (add_mul _ _ _), Finset.sum_add_distrib, e1, hlast τ hτ]
      simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      have hSn' := hSn τ hτ
      rw [add_assoc]
      congr 1
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
  have hiter : ∀ k, Sp (iteratedDeriv k w) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun i _ => if i = 0 then 1 else 0, fun i => differentiableOn_const _, fun τ _ => ?_⟩
      simp only [iteratedDeriv_zero, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq' (Finset.range (m + 1)) 0 (fun i => W i τ), if_pos (by simp)]
      rfl
    | succ k ih =>
      rw [iteratedDeriv_succ]
      exact hderiv _ ih
  have hall : ∀ k, iteratedDeriv k w τ0 = 0 := by
    intro k
    obtain ⟨b, _, hb⟩ := hiter k
    rw [hb τ0 hτ0]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [show W i τ0 = qD^[i] w τ0 from rfl, hinit i (by have := Finset.mem_range.1 hi; omega),
      mul_zero]
  have hts := Complex.hasSum_taylorSeries_on_ball hwd hτ
  simp only [hall, smul_zero] at hts
  exact hts.unique hasSum_zero

end

end HT.R

#print axioms HT.R.ode_dependent
