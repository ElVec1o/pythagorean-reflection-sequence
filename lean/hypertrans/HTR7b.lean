import HTR7a

/-!
# HTR7b: Proposition 4 (the separant vanishes) and Theorem A

`theta_zero_of_bdd` (periodicity kill): if `cusp_{j0}(c)` built from `K` stays bounded on the upper half-plane near
the cusp `-j0`, then `K(c e(w)) = 0` for `Im w > 0` (use `w + l`, `l → ∞`, and `κ ≥ 1`).
`H_zero_of_theta`: if `θH = Y H'(Y)` vanishes on a punctured disc, then `H = H 0 = 0` on the unit disc.
`prop4`: with all parameters `c_j = t ∈ (0, 1)`, `S_n = (∂P/∂Y_n)[Ffam]` vanishes on the upper half-plane
(otherwise `ode_dependent` on a disc where `S_n ≠ 0`, the identity theorem, and the periodicity kill force `H = 0`);
then `t → 1` (continuity of the jets, `iter_Ffam`) gives `(∂P/∂Y_n)[g] = 0`.
`theoremA`: `prop4` and `ht_of_jets`.
-/

namespace HT.R

open Complex Filter Topology Metric HT.W Set Real

noncomputable section

/-- Periodicity kill. -/
theorem theta_zero_of_bdd {κ m : ℕ} (hκ : 1 ≤ κ) (hm : m ≠ 0) {K : ℂ → ℂ} {c : ℂ} (j0 : ℕ)
    {ε C : ℝ} (hε : 0 < ε)
    (hb : ∀ σ : ℂ, 0 < σ.im → ‖σ + j0‖ < ε → ‖cusp κ m (-(j0 : ℝ)) K c σ‖ ≤ C)
    {w : ℂ} (hw : 0 < w.im) : K (c * eT w) = 0 := by
  by_contra hne
  set a := ‖K (c * eT w)‖ with ha
  have ha0 : 0 < a := norm_pos_iff.2 hne
  obtain ⟨l, hl⟩ := exists_nat_gt (‖w‖ + max 1 (max (C / a) (1 / ε)))
  set u : ℂ := w + l with hu
  have hlu : (l : ℝ) ≤ ‖u‖ + ‖w‖ := by
    have := norm_sub_le u w
    rw [hu, add_sub_cancel_left, Complex.norm_natCast] at this
    linarith
  have hmax1 := le_max_left (1 : ℝ) (max (C / a) (1 / ε))
  have hmax2 := le_max_right (1 : ℝ) (max (C / a) (1 / ε))
  have hu1 : 1 < ‖u‖ := by linarith
  have huC : C / a < ‖u‖ := by linarith [le_max_left (C / a) (1 / ε)]
  have hue : 1 / ε < ‖u‖ := by linarith [le_max_right (C / a) (1 / ε)]
  have hupos : 0 < ‖u‖ := by linarith
  have hu0 : u ≠ 0 := norm_pos_iff.1 hupos
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm
  set σ : ℂ := -(j0 : ℂ) + -1 / (m * u) with hσ
  have hsr : σ - (((-(j0 : ℝ)) : ℝ) : ℂ) = -1 / (m * u) := by rw [hσ]; push_cast; ring
  have hσj : σ + j0 = -1 / (m * u) := by rw [hσ]; ring
  have hσim : 0 < σ.im := by
    have h := im_neg_inv_pos (r := 0) hm (show 0 < u.im by simp [hu, hw])
    have e : σ.im = (-1 / ((m : ℂ) * (u - ((0 : ℝ) : ℂ)))).im := by
      rw [hσ, Complex.add_im]; simp
    rw [e]; exact h
  have hnorm : ‖σ + j0‖ = 1 / (m * ‖u‖) := by
    rw [hσj, norm_div, norm_neg, norm_one, norm_mul, Complex.norm_natCast]
  have hσε : ‖σ + j0‖ < ε := by
    rw [hnorm]
    calc 1 / ((m : ℝ) * ‖u‖) ≤ 1 / ‖u‖ :=
          one_div_le_one_div_of_le hupos (le_mul_of_one_le_left (norm_nonneg _) hm1)
      _ < ε := (one_div_lt hupos hε).2 hue
  have hcE : cE m (-(j0 : ℝ)) σ = eT w := by
    unfold cE
    rw [hsr]
    have : -1 / ((m : ℂ) * (-1 / (m * u))) = u := by field_simp
    rw [this, hu, eT_add_nat]
  have hval := hb σ hσim hσε
  unfold cusp at hval
  rw [hcE, hsr, norm_mul, norm_zpow, ← ha] at hval
  have hn2 : ‖-1 / ((m : ℂ) * u)‖ = (m * ‖u‖)⁻¹ := by
    rw [norm_div, norm_neg, norm_one, norm_mul, Complex.norm_natCast, one_div]
  rw [hn2, zpow_neg, inv_zpow', zpow_neg, inv_inv, zpow_natCast] at hval
  have hmu : ‖u‖ ≤ (m : ℝ) * ‖u‖ := le_mul_of_one_le_left (norm_nonneg _) hm1
  have hpow : (m : ℝ) * ‖u‖ ≤ ((m : ℝ) * ‖u‖) ^ κ :=
    le_self_pow₀ (by linarith) (by omega)
  have h3 : ‖u‖ * a ≤ C := by
    calc ‖u‖ * a ≤ ((m : ℝ) * ‖u‖) ^ κ * a :=
          mul_le_mul_of_nonneg_right (hmu.trans hpow) ha0.le
      _ ≤ C := hval
  have h4 : C < ‖u‖ * a := by rwa [div_lt_iff₀ ha0] at huC
  linarith

/-- If `θH` vanishes on a punctured disc, then `H = 0` on the unit disc. -/
theorem H_zero_of_theta {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H (ball 0 1)) (hH0 : H 0 = 0)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (h : ∀ Y : ℂ, Y ≠ 0 → ‖Y‖ < t → thetaOp H Y = 0) : ∀ Y ∈ ball (0 : ℂ) 1, H Y = 0 := by
  have hd : DifferentiableOn ℂ (deriv H) (ball 0 1) := hH.deriv isOpen_ball
  have han : AnalyticOnNhd ℂ (deriv H) (ball 0 1) := hd.analyticOnNhd isOpen_ball
  set z0 : ℂ := ((t / 2 : ℝ) : ℂ) with hz0d
  have hnz0 : ‖z0‖ = t / 2 := by
    rw [hz0d, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hz0 : z0 ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball, dist_zero_right, hnz0]; linarith
  have hev : deriv H =ᶠ[𝓝 z0] 0 := by
    filter_upwards [ball_mem_nhds z0 (by linarith : (0 : ℝ) < t / 2)] with Y hY
    rw [mem_ball, dist_eq_norm] at hY
    have hY0 : Y ≠ 0 := by
      rintro rfl
      rw [zero_sub, norm_neg, hnz0] at hY
      linarith
    have hYt : ‖Y‖ < t := by
      calc ‖Y‖ = ‖(Y - z0) + z0‖ := by rw [sub_add_cancel]
        _ ≤ ‖Y - z0‖ + ‖z0‖ := norm_add_le _ _
        _ < t := by rw [hnz0]; linarith
    have := h Y hY0 hYt
    simp only [thetaOp] at this
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd h1 hY0
    · simpa using h1
  have hzero := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℂ) 1).isPreconnected hz0 hev
  intro Y hY
  rw [← hH0]
  exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected hH hzero hY
    (mem_ball_self one_pos)

/-- **Proposition 4.** -/
theorem prop4 {f : PowerSeries ℂ} (hf : PB f) {κ m : ℕ} (hκ : 1 ≤ κ) (hm : m ≠ 0) {H N Np : ℂ → ℂ}
    (hH : DifferentiableOn ℂ H (ball 0 1)) (hH0 : H 0 = 0) (hHne : ∃ Y ∈ ball (0 : ℂ) 1, H Y ≠ 0)
    (hN : DifferentiableOn ℂ N slitPlane)
    (hNb : ∀ i, ∃ C K : ℝ, ∀ τ, τ ≠ 0 → ‖τ‖ ≤ 1 → 0 ≤ τ.re → ‖iteratedDeriv i N τ‖ ≤ C * ‖τ‖ ^ (-K))
    (hNp : DifferentiableOn ℂ Np {τ | -τ ∈ slitPlane})
    (hgN : ∀ τ, 0 < τ.im → gOf f τ = N τ + slash κ m H τ)
    (hgNp : ∀ τ, 0 < τ.im → Np τ = gOf f τ + slash κ m H τ)
    (n : ℕ) (P : MvPolynomial ℕ (Polynomial ℂ)) (hvars : ∀ j ∈ P.vars, j ≤ n)
    (hP : ∀ τ, 0 < τ.im → evalJet P (gOf f) τ = 0) :
    ∀ τ, 0 < τ.im → evalJet (MvPolynomial.pderiv n P) (gOf f) τ = 0 := by
  have hth : DifferentiableOn ℂ (thetaOp H) (ball 0 1) := differentiableOn_id.mul (hH.deriv isOpen_ball)
  -- Step A: the separant of the deformed family vanishes
  have hSn : ∀ t : ℝ, 0 < t → t < 1 → ∀ τ : ℂ, 0 < τ.im →
      evalJet (MvPolynomial.pderiv n P) (Ffam (gOf f) κ m H (fun _ => (t : ℂ)) (n + 1)) τ = 0 := by
    intro t ht0 ht1
    have hnt : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
    have hc : ∀ j, ‖(fun _ : ℕ => (t : ℂ)) j‖ < 1 := fun j => by simp only [hnt]; exact ht1
    by_contra hcon
    push_neg at hcon
    obtain ⟨τ1, hτ1, hne⟩ := hcon
    set F := Ffam (gOf f) κ m H (fun _ => (t : ℂ)) (n + 1) with hF
    set S : ℕ → ℂ → ℂ := fun i => evalJet (MvPolynomial.pderiv i P) F with hS
    have hSd : ∀ i, DifferentiableOn ℂ (S i) UHP := fun i =>
      differentiableOn_evalJet _ isOpen_UHP (differentiableOn_Ffam hf hm hH hc (n + 1))
    have h1 : ∀ᶠ σ in 𝓝 τ1, S n σ ≠ 0 :=
      ((hSd n).continuousOn.continuousAt (isOpen_UHP.mem_nhds hτ1)).eventually_ne hne
    have h2 : ∀ᶠ σ in 𝓝 τ1, σ ∈ UHP := isOpen_UHP.mem_nhds hτ1
    obtain ⟨R, hR, hRb⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
    set v : ℕ → ℂ → ℂ := fun j => cusp κ m (-(j : ℝ)) (thetaOp H) (t : ℂ) with hv
    have hvd : ∀ j, DifferentiableOn ℂ (v j) UHP := fun j =>
      (cusp_diff hm _ hth _).mono (UHP_subset_Uc hm _ (hc j).le)
    obtain ⟨α, ⟨j0, hj0n, hαj0⟩, hrel⟩ := ode_dependent (τ0 := τ1) (R := R) (n := n) (S := S)
      (fun i => (hSd i).mono fun σ hσ => (hRb σ hσ).2) (fun σ hσ => (hRb σ hσ).1)
      (v := v) (fun j => (hvd j).mono fun σ hσ => (hRb σ hσ).2)
      (fun j hj σ hσ => lin_eq hf hm hH hN hNb hNp hgN hgNp n P hvars hP _ hc hj (hRb σ hσ).2)
    -- the relation holds on the whole upper half-plane
    set Φ : ℂ → ℂ := fun σ => ∑ j ∈ Finset.range (n + 1), α j * v j σ with hΦ
    have hΦd : DifferentiableOn ℂ Φ UHP :=
      DifferentiableOn.fun_sum fun j _ => (hvd j).const_mul _
    have hΦev : Φ =ᶠ[𝓝 τ1] 0 := by
      filter_upwards [ball_mem_nhds τ1 hR] with σ hσ using hrel σ hσ
    have hΦ0 := (hΦd.analyticOnNhd isOpen_UHP).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      convex_UHP.isPreconnected hτ1 hΦev
    -- the other terms are continuous at the cusp `-j0`
    set x0 : ℂ := (((-(j0 : ℝ)) : ℝ) : ℂ) with hx0
    set Rhs : ℂ → ℂ := fun σ => ∑ j ∈ (Finset.range (n + 1)).erase j0, α j * v j σ with hRhs
    have hRc : ContinuousAt Rhs x0 := by
      refine tendsto_finsetSum _ fun j hj => ?_
      have hjne : j ≠ j0 := Finset.ne_of_mem_erase hj
      have hx : x0 ∈ Uc m (-(j : ℝ)) (t : ℂ) := by
        refine ⟨?_, ?_⟩
        · intro h
          apply hjne
          have := Complex.ofReal_injective h
          exact_mod_cast (neg_inj.1 this).symm
        · rw [hx0, norm_mul, norm_cE_real, mul_one, hnt]; exact ht1
      exact continuousAt_const.mul
        ((cusp_diff hm _ hth _).differentiableAt ((isOpen_Uc hm _ _).mem_nhds hx)).continuousAt
    obtain ⟨δ, hδ, hδb⟩ := Metric.continuousAt_iff.1 hRc 1 one_pos
    have hαpos : 0 < ‖α j0‖ := norm_pos_iff.2 hαj0
    have hb : ∀ σ : ℂ, 0 < σ.im → ‖σ + j0‖ < δ →
        ‖cusp κ m (-(j0 : ℝ)) (thetaOp H) (t : ℂ) σ‖ ≤ ‖α j0‖⁻¹ * (‖Rhs x0‖ + 1) := by
      intro σ hσ hσδ
      have hd : dist σ x0 < δ := by
        rw [dist_eq_norm, hx0]; push_cast; rwa [sub_neg_eq_add]
      have hR1 := hδb hd
      rw [dist_eq_norm] at hR1
      have hsplit : α j0 * v j0 σ + Rhs σ = 0 := by
        rw [hRhs]
        simp only
        rw [Finset.add_sum_erase _ (fun j => α j * v j σ) (Finset.mem_range.2 (by omega))]
        exact hΦ0 hσ
      have hRs : ‖Rhs σ‖ ≤ ‖Rhs x0‖ + 1 := by
        have := norm_sub_norm_le (Rhs σ) (Rhs x0)
        linarith
      rw [le_inv_mul_iff₀ hαpos]
      have e : α j0 * v j0 σ = -Rhs σ := by linear_combination hsplit
      calc ‖α j0‖ * ‖cusp κ m (-(j0 : ℝ)) (thetaOp H) (t : ℂ) σ‖ = ‖α j0 * v j0 σ‖ := by
            rw [norm_mul]
        _ = ‖Rhs σ‖ := by rw [e, norm_neg]
        _ ≤ _ := hRs
    have hK : ∀ w : ℂ, 0 < w.im → thetaOp H ((t : ℂ) * eT w) = 0 := fun w hw =>
      theta_zero_of_bdd hκ hm j0 hδ hb hw
    have hK' : ∀ Y : ℂ, Y ≠ 0 → ‖Y‖ < t → thetaOp H Y = 0 := by
      intro Y hY0 hYt
      have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
      obtain ⟨w, hw, hwe⟩ := exists_eT_eq (q := Y / t) (div_ne_zero hY0 htc)
        (by rw [norm_div, hnt, div_lt_one ht0]; exact hYt)
      have := hK w hw
      rwa [hwe, mul_div_cancel₀ _ htc] at this
    obtain ⟨Y, hY, hYne⟩ := hHne
    exact hYne (H_zero_of_theta hH hH0 ht0 ht1 hK' Y hY)
  -- Step B: `t → 1`
  intro τ hτ
  have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℂ)) := by
    have := (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
    rwa [Complex.ofReal_one] at this
  have hy : ∀ i, Tendsto (fun t : ℝ => jetF (gOf f) κ m H (fun _ => (t : ℂ)) (n + 1) i τ)
      (𝓝[<] (1 : ℝ)) (𝓝 (qD^[i] (gOf f) τ)) := by
    intro i
    have hcont : ContinuousAt (fun c : ℂ => jetF (gOf f) κ m H (fun _ => c) (n + 1) i τ) 1 := by
      unfold jetF
      refine continuousAt_const.add (tendsto_finsetSum _ fun j _ => ?_)
      have hE : cE m (-(j : ℝ)) τ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (norm_cE_lt_one hm hτ)
      have hJ : ContinuousAt (fun Y => Jc κ m H j i τ Y) (cE m (-(j : ℝ)) τ) := by
        simp only [Jc]
        exact tendsto_finsetSum _ fun l _ => continuousAt_const.mul
          ((Hθ_diff hH l).continuousOn.continuousAt (isOpen_ball.mem_nhds hE))
      have hm' : ContinuousAt (fun c : ℂ => c * cE m (-(j : ℝ)) τ) 1 :=
        continuousAt_id.mul continuousAt_const
      have h1 : ContinuousAt (fun c : ℂ => Jc κ m H j i τ (c * cE m (-(j : ℝ)) τ)) 1 :=
        ContinuousAt.comp (g := fun Y => Jc κ m H j i τ Y) (f := fun c : ℂ => c * cE m (-(j : ℝ)) τ)
          (by simpa only [one_mul] using hJ) hm'
      exact continuousAt_const.mul (h1.sub continuousAt_const)
    have hval : jetF (gOf f) κ m H (fun _ => (1 : ℂ)) (n + 1) i τ = qD^[i] (gOf f) τ := by
      simp [jetF]
    have := hcont.tendsto.comp ht
    rw [hval] at this
    exact this
  have hlim := tendsto_eval₂ (MvPolynomial.pderiv n P) (tendsto_const_nhds (x := eT τ)) hy
  have hev : (fun t : ℝ => MvPolynomial.eval₂ (Polynomial.evalRingHom (eT τ))
      (fun i => jetF (gOf f) κ m H (fun _ => (t : ℂ)) (n + 1) i τ) (MvPolynomial.pderiv n P))
      =ᶠ[𝓝[<] (1 : ℝ)] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
    have hnt : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
    have hc : ∀ j, ‖(fun _ : ℕ => (t : ℂ)) j‖ ≤ 1 := fun j => by simp only [hnt]; exact ht.2.le
    rw [← hSn t ht.1 ht.2 τ hτ]
    unfold evalJet
    congr 1
    funext i
    exact (iter_Ffam hf hm hH hc (n + 1) i hτ).symm
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev.symm)

/-- **Theorem A** (abstract criterion), as stated in `LEAN_BLUEPRINT.md` §1. -/
theorem theoremA {f : PowerSeries ℂ} (hf : HT.W.PB f) {κ m : ℕ} (hκ : 1 ≤ κ) (hm : 1 ≤ m)
    {H N Np : ℂ → ℂ} (hH : AnalyticOnNhd ℂ H (Metric.ball 0 1)) (hH0 : H 0 = 0)
    (hHne : ∃ Y ∈ Metric.ball (0 : ℂ) 1, H Y ≠ 0)
    (hN : DifferentiableOn ℂ N Complex.slitPlane)
    (hNb : ∀ i, ∃ C K : ℝ, ∀ τ, τ ≠ 0 → ‖τ‖ ≤ 1 → 0 ≤ τ.re → ‖iteratedDeriv i N τ‖ ≤ C * ‖τ‖ ^ (-K))
    (hNp : DifferentiableOn ℂ Np {τ | -τ ∈ Complex.slitPlane})
    (hgN : ∀ τ, 0 < τ.im → ev (eT τ) f = N τ + slash κ m H τ)
    (hgNp : ∀ τ, 0 < τ.im → Np τ = ev (eT τ) f + slash κ m H τ) :
    HT.W.HyperT f :=
  ht_of_jets hf fun n P hvars hP =>
    prop4 hf hκ (by omega) hH.differentiableOn hH0 hHne hN hNb hNp hgN hgNp n P hvars hP

end

end HT.R

#print axioms HT.R.theta_zero_of_bdd
#print axioms HT.R.H_zero_of_theta
#print axioms HT.R.prop4
#print axioms HT.R.theoremA
