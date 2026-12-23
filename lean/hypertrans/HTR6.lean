import HTR5

/-!
# HTR6: Proposition 3 (a family of solutions built at the cusps `0, -1, -2, …`)

Setting of Theorem A: `g τ = ∑ fₙ e(τ)ⁿ`, `(h|0)(τ) = slash κ m H τ = τ^{-κ} H(e(-1/(mτ)))`, and on the upper
half-plane `g = N + h|0` and `Np = g + h|0`, with `N` holomorphic on `ℂ ∖ (-∞, 0]` and polynomially bounded with all
derivatives near `0` in `Re τ ≥ 0`, and `Np` holomorphic on `ℂ ∖ [0, ∞)`.

For parameters `c₀, c₁, …` in the open unit disc put
`Ffam k = g + ∑_{j<k} 2^j (cusp_j(c_j) - cusp_j(1))`, where `cusp_j(c)(τ) = (τ+j)^{-κ} H(c e(-1/(m(τ+j))))`
(so `cusp_j(1) = (h|0)(· + j)`).

`prop3`: if `P[g] = 0` on the upper half-plane, then `P[Ffam k] = 0` there for every `k`.

Proof by induction: on the upper half-plane `Ffam k = Θ_k + 2^k cusp_k(1)` with
`Θ_k = 2^k N(·+k) - ∑_{j<k} 2^j Np(·+j) + ∑_{j<k} 2^j cusp_j(c_j)`, which is holomorphic on a small disc tangent
to the real axis at `-k`, with polynomially bounded `qD`-jets there (also below the axis).  Lemma 2 (`propagate`)
replaces `cusp_k(1)` by `cusp_k(c_k)` on the disc, and the identity theorem extends the relation to the half-plane.
-/

namespace HT.R

open Complex Filter Topology Metric HT.W Set Real

noncomputable section

/-- `(h|0)(τ) = τ^{-κ} H(e(-1/(mτ)))`. -/
def slash (κ m : ℕ) (H : ℂ → ℂ) (τ : ℂ) : ℂ := τ ^ (-(κ : ℤ)) * H (eT (-1 / (m * τ)))

theorem cusp_one (κ m : ℕ) (H : ℂ → ℂ) (j : ℕ) (σ : ℂ) :
    cusp κ m (-(j : ℝ)) H 1 σ = slash κ m H (σ + j) := by
  have e : σ - ((-(j : ℝ) : ℝ) : ℂ) = σ + j := by push_cast; ring
  simp only [cusp, cE, slash, one_mul, e]

/-- The family `g + ∑_{j<k} 2^j (cusp_j(c_j) - cusp_j(1))`. -/
def Ffam (g : ℂ → ℂ) (κ m : ℕ) (H : ℂ → ℂ) (c : ℕ → ℂ) (k : ℕ) : ℂ → ℂ := fun σ =>
  g σ + ∑ j ∈ Finset.range k, (2 : ℂ) ^ j * (cusp κ m (-(j : ℝ)) H (c j) σ - cusp κ m (-(j : ℝ)) H 1 σ)

theorem geom_two (k : ℕ) : ∑ j ∈ Finset.range k, (2 : ℂ) ^ j = 2 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

theorem gOf_add_nat (f : PowerSeries ℂ) (σ : ℂ) (k : ℕ) : gOf f (σ + k) = gOf f σ := by
  simp only [gOf, eT_add_nat]

theorem im_add_nat (σ : ℂ) (k : ℕ) : (σ + k).im = σ.im := by simp

theorem norm_cE_real {m : ℕ} {r : ℝ} {x : ℝ} : ‖cE m r ((x : ℝ) : ℂ)‖ = 1 := by
  unfold cE
  rw [norm_eT]
  have : (-1 / ((m : ℂ) * ((x : ℂ) - r))).im = 0 := by
    have e : -1 / ((m : ℂ) * ((x : ℂ) - r)) = ((-1 / (m * (x - r)) : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.ofReal_im]
  rw [this]; simp

theorem differentiableOn_Ffam {f : PowerSeries ℂ} (hf : PB f) {κ m : ℕ} (hm : m ≠ 0) {H : ℂ → ℂ}
    (hH : DifferentiableOn ℂ H (ball 0 1)) {c : ℕ → ℂ} (hc : ∀ j, ‖c j‖ < 1) (k : ℕ) :
    DifferentiableOn ℂ (Ffam (gOf f) κ m H c k) UHP := by
  refine (differentiableOn_gOf hf).add (DifferentiableOn.fun_sum fun j _ => ?_)
  refine DifferentiableOn.const_mul (DifferentiableOn.sub ?_ ?_) _
  · exact (cusp_diff hm _ hH (c j)).mono (UHP_subset_Uc hm _ (hc j).le)
  · exact (cusp_diff hm _ hH 1).mono (UHP_subset_Uc hm _ (by simp))

/-- **Proposition 3.** -/
theorem prop3 {f : PowerSeries ℂ} (hf : PB f) {κ m : ℕ} (hm : m ≠ 0) {H N Np : ℂ → ℂ}
    (hH : DifferentiableOn ℂ H (ball 0 1))
    (hN : DifferentiableOn ℂ N slitPlane)
    (hNb : ∀ i, ∃ C K : ℝ, ∀ τ, τ ≠ 0 → ‖τ‖ ≤ 1 → 0 ≤ τ.re → ‖iteratedDeriv i N τ‖ ≤ C * ‖τ‖ ^ (-K))
    (hNp : DifferentiableOn ℂ Np {τ | -τ ∈ slitPlane})
    (hgN : ∀ τ, 0 < τ.im → gOf f τ = N τ + slash κ m H τ)
    (hgNp : ∀ τ, 0 < τ.im → Np τ = gOf f τ + slash κ m H τ)
    (P : MvPolynomial ℕ (Polynomial ℂ)) (hP : ∀ τ, 0 < τ.im → evalJet P (gOf f) τ = 0)
    (c : ℕ → ℂ) (hc : ∀ j, ‖c j‖ < 1) :
    ∀ k, ∀ τ, 0 < τ.im → evalJet P (Ffam (gOf f) κ m H c k) τ = 0 := by
  set g := gOf f with hgdef
  intro k
  induction k with
  | zero =>
    intro τ hτ
    have : Ffam g κ m H c 0 = g := by funext σ; simp [Ffam]
    rw [this]; exact hP τ hτ
  | succ k ih =>
    -- the function `Θ_k`
    set ΘB : ℂ → ℂ := fun σ => ∑ j ∈ Finset.range k,
      (-(2 : ℂ) ^ j * Np (σ + j) + (2 : ℂ) ^ j * cusp κ m (-(j : ℝ)) H (c j) σ) with hΘB
    set Θ : ℂ → ℂ := fun σ => (2 : ℂ) ^ k * N (σ + k) + ΘB σ with hΘ
    set r : ℝ := -(k : ℝ) with hr
    -- decomposition on the upper half-plane
    have hdec : ∀ σ, 0 < σ.im → Ffam g κ m H c k σ = Θ σ + (2 : ℂ) ^ k * cusp κ m r H 1 σ := by
      intro σ hσ
      have h1 : g σ = N (σ + k) + cusp κ m r H 1 σ := by
        rw [hr, cusp_one, ← hgN (σ + k) (by rwa [im_add_nat]), hgdef, gOf_add_nat]
      have h2 : ∀ j : ℕ, cusp κ m (-(j : ℝ)) H 1 σ = Np (σ + j) - g σ := by
        intro j
        rw [cusp_one, hgNp (σ + j) (by rwa [im_add_nat]), hgdef, gOf_add_nat]
        ring
      simp only [Ffam, hΘ, hΘB, h2]
      have e1 : ∑ j ∈ Finset.range k, (2 : ℂ) ^ j * (cusp κ m (-(j : ℝ)) H (c j) σ - (Np (σ + j) - g σ))
          = ∑ j ∈ Finset.range k, (-(2 : ℂ) ^ j * Np (σ + j) + (2 : ℂ) ^ j * cusp κ m (-(j : ℝ)) H (c j) σ)
            + g σ * ∑ j ∈ Finset.range k, (2 : ℂ) ^ j := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [e1, geom_two, h1]
      ring
    have hdec' : ∀ σ, 0 < σ.im →
        Ffam g κ m H c (k + 1) σ = Θ σ + (2 : ℂ) ^ k * cusp κ m r H (c k) σ := by
      intro σ hσ
      have : Ffam g κ m H c (k + 1) σ = Ffam g κ m H c k σ +
          (2 : ℂ) ^ k * (cusp κ m r H (c k) σ - cusp κ m r H 1 σ) := by
        simp only [Ffam, Finset.sum_range_succ, hr]
        ring
      rw [this, hdec σ hσ]
      ring
    -- the open set where the terms of `ΘB` are holomorphic
    set W : Set ℂ := ⋂ j ∈ Finset.range k,
      ({σ : ℂ | -(σ + j) ∈ slitPlane} ∩ Uc m (-(j : ℝ)) (c j)) with hW
    have hWo : IsOpen W := by
      refine isOpen_biInter_finset fun j _ => IsOpen.inter ?_ (isOpen_Uc hm _ _)
      exact isOpen_slitPlane.preimage ((continuous_id.add continuous_const).neg)
    have hkW : ((r : ℝ) : ℂ) ∈ W := by
      rw [hW, mem_iInter₂]
      intro j hj
      have hjk : j < k := Finset.mem_range.1 hj
      refine ⟨?_, ?_, ?_⟩
      · rw [mem_setOf_eq, mem_slitPlane_iff]
        left
        simp only [hr, Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.natCast_re]
        have : (j : ℝ) < k := by exact_mod_cast hjk
        linarith
      · intro h
        have := congrArg Complex.re h
        simp only [hr, Complex.ofReal_re, Complex.ofReal_neg, Complex.neg_re] at this
        have : (j : ℝ) = k := by linarith
        exact absurd (by exact_mod_cast this : j = k) (by omega)
      · rw [norm_mul, norm_cE_real, mul_one]; exact hc j
    obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 hWo _ hkW
    set ρ : ℝ := min (ε / 4) (1 / 4) with hρ
    have hρ0 : 0 < ρ := lt_min (by linarith) (by norm_num)
    have hρ1 : ρ ≤ 1 / 2 := (min_le_right _ _).trans (by norm_num)
    have hρε : ρ ≤ ε / 4 := min_le_left _ _
    have hclW : closedBall ((r : ℂ) + ρ) ρ ⊆ W := by
      intro σ hσ
      apply hεW
      rw [mem_ball, dist_eq_norm]
      rw [mem_closedBall, dist_eq_norm] at hσ
      calc ‖σ - r‖ = ‖(σ - (r + ρ)) + (ρ : ℂ)‖ := by ring_nf
        _ ≤ ‖σ - (r + ρ)‖ + ‖(ρ : ℂ)‖ := norm_add_le _ _
        _ ≤ ρ + ρ := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0]; linarith
        _ < ε := by linarith
    have hOmW : Om r ρ ⊆ W := ball_subset_closedBall.trans hclW
    have hWj : ∀ j < k, W ⊆ {σ : ℂ | -(σ + j) ∈ slitPlane} ∩ Uc m (-(j : ℝ)) (c j) := by
      intro j hj σ hσ
      rw [hW, mem_iInter₂] at hσ
      exact hσ j (Finset.mem_range.2 hj)
    have hΘBd : DifferentiableOn ℂ ΘB W := by
      refine DifferentiableOn.fun_sum fun j hj => ?_
      have hj' := hWj j (Finset.mem_range.1 hj)
      refine DifferentiableOn.add ?_ ?_
      · refine DifferentiableOn.const_mul ?_ _
        exact hNp.comp ((differentiable_id.add_const _).differentiableOn) fun σ hσ => (hj' hσ).1
      · exact ((cusp_diff hm _ hH (c j)).mono fun σ hσ => (hj' hσ).2).const_mul _
    -- `N(· + k)` on the disc
    have hNk : ∀ σ ∈ Om r ρ, σ + k ∈ slitPlane ∧ σ + k ≠ 0 ∧ ‖σ + k‖ ≤ 1 ∧ 0 < (σ + k).re ∧
        (σ - r)⁻¹ = (σ + k)⁻¹ := by
      intro σ hσ
      have e : σ - ((r : ℝ) : ℂ) = σ + k := by rw [hr]; push_cast; ring
      have h1 := norm_sub_lt_of_mem_Om hσ
      rw [e] at h1
      have hre : 0 < (σ + k).re := by
        have h2 : ‖σ - (r + ρ)‖ < ρ := by rw [← dist_eq_norm]; exact hσ
        have h3 : σ - ((r : ℂ) + ρ) = (σ + k) - ρ := by rw [hr]; push_cast; ring
        rw [h3] at h2
        have h4 := Complex.abs_re_le_norm ((σ + k) - ρ)
        rw [Complex.sub_re, Complex.ofReal_re] at h4
        have := abs_lt.1 (lt_of_le_of_lt h4 h2)
        linarith
      refine ⟨mem_slitPlane_iff.2 (Or.inl hre), fun h => by rw [h] at hre; simp at hre, by linarith, hre,
        by rw [e]⟩
    have hΘd : DifferentiableOn ℂ Θ (Om r ρ) := by
      refine DifferentiableOn.add ?_ (hΘBd.mono hOmW)
      refine DifferentiableOn.const_mul ?_ _
      exact hN.comp ((differentiable_id.add_const _).differentiableOn) fun σ hσ => (hNk σ hσ).1
    have hΘb : ∀ i, ∃ (C : ℝ) (K : ℕ), ∀ τ ∈ Om r ρ, ‖qD^[i] Θ τ‖ ≤ C * ‖(τ - r)⁻¹‖ ^ K := by
      intro i
      obtain ⟨C1, K1, h1⟩ := iter_bound hN hNb i
      obtain ⟨M, hM⟩ := (isCompact_closedBall ((r : ℂ) + ρ) ρ).exists_bound_of_continuousOn
        ((differentiableOn_iter hWo hΘBd i).continuousOn.mono hclW)
      refine ⟨(2 : ℝ) ^ k * max C1 0 + max M 0, K1, fun τ hτ => ?_⟩
      have hNd : DifferentiableOn ℂ (fun σ => (2 : ℂ) ^ k * N (σ + k)) (Om r ρ) :=
        (hN.comp ((differentiable_id.add_const _).differentiableOn) fun σ hσ => (hNk σ hσ).1).const_mul _
      rw [hΘ, iter_add (isOpen_Om r ρ) hNd (hΘBd.mono hOmW) i hτ]
      simp only [iter_const_mul, iter_comp_add_nat]
      obtain ⟨_, hne, hle, hre, hinv⟩ := hNk τ hτ
      have hu := one_le_of_mem_Om hρ1 hτ
      have hb1 := h1 (τ + k) hne hle hre
      rw [← hinv] at hb1
      have hb2 := hM τ (ball_subset_closedBall hτ)
      have hp : 1 ≤ ‖(τ - r)⁻¹‖ ^ K1 := one_le_pow₀ hu
      calc ‖(2 : ℂ) ^ k * qD^[i] N (τ + k) + qD^[i] ΘB τ‖
          ≤ ‖(2 : ℂ) ^ k * qD^[i] N (τ + k)‖ + ‖qD^[i] ΘB τ‖ := norm_add_le _ _
        _ ≤ (2 : ℝ) ^ k * (max C1 0 * ‖(τ - r)⁻¹‖ ^ K1) + max M 0 * ‖(τ - r)⁻¹‖ ^ K1 := by
            rw [norm_mul, show ‖(2 : ℂ) ^ k‖ = (2 : ℝ) ^ k by simp]
            refine add_le_add (mul_le_mul_of_nonneg_left (hb1.trans ?_) (by positivity)) ?_
            · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
            · calc ‖qD^[i] ΘB τ‖ ≤ max M 0 := hb2.trans (le_max_left _ _)
                _ ≤ max M 0 * ‖(τ - r)⁻¹‖ ^ K1 := le_mul_of_one_le_right (le_max_right _ _) hp
        _ = _ := by ring
    -- Lemma 2 at the cusp `r = -k`
    have hprop := propagate (κ := κ) hm hρ0 hρ1 hH P hΘd hΘb ((2 : ℂ) ^ k)
      (fun τ _ hτi => by
        rw [← evalJet_eqOn P isOpen_UHP (fun σ hσ => hdec σ hσ) hτi]
        exact ih τ hτi) (hc k).le
    -- identity theorem
    have hzero : ∀ τ ∈ Om r ρ, 0 < τ.im → evalJet P (Ffam g κ m H c (k + 1)) τ = 0 := by
      intro τ hτ hτi
      rw [evalJet_eqOn P isOpen_UHP (fun σ hσ => hdec' σ hσ) hτi]
      exact hprop τ hτ hτi
    have han : AnalyticOnNhd ℂ (evalJet P (Ffam g κ m H c (k + 1))) UHP :=
      (differentiableOn_evalJet P isOpen_UHP (differentiableOn_Ffam hf hm hH hc (k + 1))).analyticOnNhd
        isOpen_UHP
    set z0 : ℂ := (r : ℂ) + ρ + (ρ / 2 : ℝ) * I with hz0
    have hz0Om : z0 ∈ Om r ρ := by
      unfold Om
      rw [mem_ball, dist_eq_norm, hz0, add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_I,
        mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    have hz0im : 0 < z0.im := by simp [hz0]; linarith
    have hev : evalJet P (Ffam g κ m H c (k + 1)) =ᶠ[𝓝 z0] 0 := by
      have hmem : Om r ρ ∩ UHP ∈ 𝓝 z0 :=
        ((isOpen_Om r ρ).inter isOpen_UHP).mem_nhds ⟨hz0Om, hz0im⟩
      filter_upwards [hmem] with τ hτ
      exact hzero τ hτ.1 hτ.2
    intro τ hτ
    exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero convex_UHP.isPreconnected hz0im hev hτ

end

end HT.R

#print axioms HT.R.prop3
