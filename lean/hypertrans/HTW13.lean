import HTW4
import HTW9
import HTW11

/-!
# HTW13: the Hardy bound (hand write-up Lemma 7.3, by the majorant of HTW4)

For every differential polynomial `S` the function `h(z) = S(z, f(z), f'(z), …)`, `f = ∑ aᵏ zᵏ/(1-zᵏ)^(κ+1)`,
has bounded circle means of `|h|^p` for a suitable `p > 0` (`hardy_bound`).
-/

namespace HT.W

open PowerSeries Filter Topology Metric

noncomputable section

theorem poly_bound (S : MvPolynomial ℕ (Polynomial ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d : ℕ, ∀ (q : ℂ) (y : ℕ → ℂ) (Y : ℝ), ‖q‖ ≤ 1 → 1 ≤ Y →
      (∀ j, ‖y j‖ ≤ Y) → ‖MvPolynomial.eval₂ (Polynomial.evalRingHom q) y S‖ ≤ C * Y ^ d := by
  induction S using MvPolynomial.induction_on with
  | C p =>
    refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), ‖p.coeff i‖,
      Finset.sum_nonneg fun _ _ => norm_nonneg _, 0, fun q y Y hq _ _ => ?_⟩
    rw [MvPolynomial.eval₂_C, Polynomial.coe_evalRingHom, Polynomial.eval_eq_sum_range, pow_zero,
      mul_one]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq)
  | add p p' hp hp' =>
    obtain ⟨C1, hC1, d1, h1⟩ := hp
    obtain ⟨C2, hC2, d2, h2⟩ := hp'
    refine ⟨C1 + C2, add_nonneg hC1 hC2, d1 + d2, fun q y Y hq hY hy => ?_⟩
    rw [MvPolynomial.eval₂_add]
    have e1 : Y ^ d1 ≤ Y ^ (d1 + d2) := pow_le_pow_right₀ hY (by omega)
    have e2 : Y ^ d2 ≤ Y ^ (d1 + d2) := pow_le_pow_right₀ hY (by omega)
    have := norm_add_le (MvPolynomial.eval₂ (Polynomial.evalRingHom q) y p)
      (MvPolynomial.eval₂ (Polynomial.evalRingHom q) y p')
    have := h1 q y Y hq hY hy
    have := h2 q y Y hq hY hy
    have := mul_le_mul_of_nonneg_left e1 hC1
    have := mul_le_mul_of_nonneg_left e2 hC2
    have e : (C1 + C2) * Y ^ (d1 + d2) = C1 * Y ^ (d1 + d2) + C2 * Y ^ (d1 + d2) := by ring
    linarith
  | mul_X p i hp =>
    obtain ⟨C, hC, d, h⟩ := hp
    refine ⟨C, hC, d + 1, fun q y Y hq hY hy => ?_⟩
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, norm_mul, pow_succ, ← mul_assoc]
    exact mul_le_mul (h q y Y hq hY hy) (hy i) (norm_nonneg _)
      (mul_nonneg hC (pow_nonneg (by linarith) _))

theorem norm_Gd_le' (κ : ℕ) {j n : ℕ} (hj : j ≤ n) (k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    ‖Gd κ j (k + 1) q‖ ≤ (n.factorial * 2 ^ (κ + 2) * 4 ^ n * 2 ^ n : ℝ) * ((k + 1 : ℕ) : ℝ) ^ n /
      ‖1 - q ^ (k + 1)‖ ^ (κ + 1 + n) := by
  have hqk : q ^ (k + 1) ≠ 1 := fun h => by
    have h1 := congrArg norm h
    rw [norm_pow, norm_one] at h1
    have := pow_lt_one₀ (norm_nonneg q) hq (by omega : k + 1 ≠ 0)
    linarith
  have h := norm_Gd_le κ j (by omega : 1 ≤ k + 1) hq.le hqk
  set v : ℝ := ‖1 - q ^ (k + 1)‖ with hv
  set K : ℝ := ((k + 1 : ℕ) : ℝ) with hK
  have hK1 : 1 ≤ K := by rw [hK]; exact_mod_cast (by omega : 1 ≤ k + 1)
  have hv0 : 0 < v := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hqk))
  have hv2 : v ≤ 2 := by
    have h1 := norm_sub_le (1 : ℂ) (q ^ (k + 1))
    have h2 : ‖q ^ (k + 1)‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hq.le
    rw [norm_one] at h1
    linarith
  refine h.trans ?_
  have f1 : (j.factorial : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hj
  have f2 : (4 : ℝ) ^ j ≤ 4 ^ n := pow_le_pow_right₀ (by norm_num) hj
  have f3 : K ^ j ≤ K ^ n := pow_le_pow_right₀ hK1 hj
  have hX : (j.factorial * 2 ^ (κ + 2) * 4 ^ j : ℝ) * K ^ j ≤
      (n.factorial * 2 ^ (κ + 2) * 4 ^ n : ℝ) * K ^ n :=
    mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right f1 (by positivity)) f2 (by positivity)
      (by positivity)) f3 (by positivity) (by positivity)
  have hvm : v ^ (κ + 1 + n) ≤ v ^ (κ + 1 + j) * 2 ^ n := by
    have e : κ + 1 + n = κ + 1 + j + (n - j) := by omega
    rw [e, pow_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc v ^ (n - j) ≤ 2 ^ (n - j) := pow_le_pow_left₀ hv0.le hv2 _
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (Nat.sub_le n j)
  rw [div_le_div_iff₀ (pow_pos hv0 _) (pow_pos hv0 _)]
  calc (j.factorial * 2 ^ (κ + 2) * 4 ^ j : ℝ) * K ^ j * v ^ (κ + 1 + n)
      ≤ (j.factorial * 2 ^ (κ + 2) * 4 ^ j : ℝ) * K ^ j * (v ^ (κ + 1 + j) * 2 ^ n) :=
        mul_le_mul_of_nonneg_left hvm (by positivity)
    _ ≤ (n.factorial * 2 ^ (κ + 2) * 4 ^ n : ℝ) * K ^ n * (v ^ (κ + 1 + j) * 2 ^ n) :=
        mul_le_mul_of_nonneg_right hX (by positivity)
    _ = (n.factorial * 2 ^ (κ + 2) * 4 ^ n * 2 ^ n : ℝ) * K ^ n * v ^ (κ + 1 + j) := by ring

theorem hardy_bound (κ : ℕ) {a : ℂ} (ha : ‖a‖ < 1) (S : MvPolynomial ℕ (Polynomial ℂ)) :
    ∃ p M : ℝ, 0 < p ∧ ∀ r : ℝ, 0 ≤ r → r < 1 →
      Real.circleAverage (fun z => ‖ev z (evalD (serW κ a) S)‖ ^ p) 0 r ≤ M := by
  obtain ⟨n, hvars⟩ : ∃ n : ℕ, ∀ j ∈ S.vars, j ≤ n :=
    ⟨S.vars.sup id, fun j hj => Finset.le_sup (f := id) hj⟩
  obtain ⟨C, hC, d, hpoly⟩ := poly_bound S
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = κ + 1 + n := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = d + 1 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 1 / (2 * (m : ℝ)) := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = s / (D : ℝ) := ⟨_, rfl⟩
  obtain ⟨C1, hC1def⟩ : ∃ C1 : ℝ, C1 = (n.factorial * 2 ^ (κ + 2) * 4 ^ n * 2 ^ n : ℝ) := ⟨_, rfl⟩
  have hm1 : (1 : ℝ) ≤ m := by rw [hm]; exact_mod_cast (by omega : 1 ≤ κ + 1 + n)
  have hD1 : (1 : ℝ) ≤ D := by rw [hD]; exact_mod_cast (by omega : 1 ≤ d + 1)
  have hs0 : 0 < s := by rw [hs]; positivity
  have hs1 : s ≤ 1 := by
    rw [hs, div_le_one (by positivity)]
    linarith
  have hms : (m : ℝ) * s = 1 / 2 := by rw [hs]; field_simp
  have hp0 : 0 < p := by rw [hp]; positivity
  have hDp : (D : ℝ) * p = s := by rw [hp]; field_simp
  have hC1 : 0 ≤ C1 := by rw [hC1def]; positivity
  have hC1s : 0 ≤ C1 ^ s := Real.rpow_nonneg hC1 s
  have hCp : 0 ≤ C ^ p := Real.rpow_nonneg hC p
  set A : ℕ → ℝ := fun k => ‖a‖ ^ (k + 1) * ((k + 1 : ℕ) : ℝ) ^ n with hA
  set c : ℕ → ℝ := fun k => A k ^ s with hcdef
  have hA0 : ∀ k, 0 ≤ A k := fun k => by simp only [hA]; positivity
  have hc0 : ∀ k, 0 ≤ c k := fun k => Real.rpow_nonneg (hA0 k) s
  have hρ0 : 0 ≤ ‖a‖ ^ s := Real.rpow_nonneg (norm_nonneg a) s
  have hρ1 : ‖a‖ ^ s < 1 := Real.rpow_lt_one (norm_nonneg a) ha hs0
  have hc : Summable c := by
    refine Summable.of_nonneg_of_le hc0 (fun k => ?_)
      ((summable_poly_geom n hρ0 hρ1).mul_right (‖a‖ ^ s))
    simp only [hcdef, hA]
    rw [Real.mul_rpow (pow_nonneg (norm_nonneg a) _) (pow_nonneg (Nat.cast_nonneg _) _)]
    have e1 : (‖a‖ ^ (k + 1)) ^ s = (‖a‖ ^ s) ^ (k + 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg a), mul_comm,
        Real.rpow_mul (norm_nonneg a), Real.rpow_natCast]
    have e2 : (((k + 1 : ℕ) : ℝ) ^ n) ^ s ≤ ((k : ℝ) + 1) ^ n := by
      have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ n :=
        one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ k + 1))
      have h2 := Real.rpow_le_rpow_of_exponent_le h1 hs1
      rw [Real.rpow_one] at h2
      refine h2.trans (le_of_eq ?_)
      push_cast
      ring
    rw [e1, pow_succ]
    have := mul_le_mul_of_nonneg_left e2 (mul_nonneg (pow_nonneg hρ0 k) hρ0)
    linarith
  -- the pointwise bound
  have hpt : ∀ z : ℂ, ‖z‖ < 1 → ‖ev z (evalD (serW κ a) S)‖ ^ p ≤
      C ^ p * (1 + C1 ^ s) * (1 + ∑' k, c k * ‖1 - z ^ (k + 1)‖ ^ (-(1 / 2) : ℝ)) := by
    intro z hz
    have hz' : 0 < 1 - ‖z‖ := by linarith
    have hvl : ∀ k, 1 - ‖z‖ ≤ ‖1 - z ^ (k + 1)‖ := fun k => one_sub_le_norm le_rfl hz.le k
    have hv0 : ∀ k, 0 < ‖1 - z ^ (k + 1)‖ := fun k => hz'.trans_le (hvl k)
    set t : ℕ → ℝ := fun k => A k / ‖1 - z ^ (k + 1)‖ ^ m with ht
    have ht0 : ∀ k, 0 ≤ t k := fun k => div_nonneg (hA0 k) (pow_nonneg (hv0 k).le _)
    have hts : Summable t := by
      refine Summable.of_nonneg_of_le ht0 (fun k => ?_)
        (((summable_poly_geom n (norm_nonneg a) ha).mul_right ‖a‖).div_const ((1 - ‖z‖) ^ m))
      simp only [ht, hA]
      have h1 : (1 - ‖z‖) ^ m ≤ ‖1 - z ^ (k + 1)‖ ^ m := pow_le_pow_left₀ hz'.le (hvl k) m
      have e : ‖a‖ ^ (k + 1) * ((k + 1 : ℕ) : ℝ) ^ n = ((k : ℝ) + 1) ^ n * ‖a‖ ^ k * ‖a‖ := by
        push_cast
        ring
      rw [e]
      exact div_le_div_of_nonneg_left (by positivity) (pow_pos hz' m) h1
    have hT0 : 0 ≤ ∑' k, t k := tsum_nonneg ht0
    have hF : ∀ j, j ≤ n →
        ‖ev z ((PowerSeries.derivative ℂ)^[j] (serW κ a))‖ ≤ C1 * ∑' k, t k := by
      intro j hj
      obtain ⟨hsn, hev⟩ := (serW_family κ j ha.le).2 z hz
      rw [hev, hsn.of_norm.tsum_eq_zero_add, ev_iterate_tser' κ j 0 hz, Gd_zero, mul_zero, zero_add,
        ← tsum_mul_left]
      have hsn' : Summable fun k =>
          ‖a ^ (k + 1) * ev z ((PowerSeries.derivative ℂ)^[j] (tser κ (k + 1)))‖ :=
        (summable_nat_add_iff 1).2 hsn
      refine (norm_tsum_le_tsum_norm hsn').trans
        (hsn'.tsum_le_tsum (fun k => ?_) (hts.mul_left C1))
      rw [norm_mul, norm_pow, ev_iterate_tser' κ j (k + 1) hz]
      have h1 := norm_Gd_le' κ hj k hz
      rw [← hC1def, ← hm] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg (norm_nonneg a) (k + 1))
      refine h2.trans (le_of_eq ?_)
      simp only [ht, hA]
      ring
    obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ, Y = 1 + C1 * ∑' k, t k := ⟨_, rfl⟩
    have hCT : 0 ≤ C1 * ∑' k, t k := mul_nonneg hC1 hT0
    have hY : 1 ≤ Y := by rw [hYdef]; linarith
    have hY0 : 0 ≤ Y := by linarith
    have hh : ‖ev z (evalD (serW κ a) S)‖ ≤ C * Y ^ D := by
      have e := eval₂_congr_vars (Polynomial.evalRingHom z) S
        (g₁ := fun j => ev z ((PowerSeries.derivative ℂ)^[j] (serW κ a)))
        (g₂ := fun j => if j ≤ n then ev z ((PowerSeries.derivative ℂ)^[j] (serW κ a)) else 0)
        (fun j hj => by simp only [if_pos (hvars j hj)])
      rw [ev_evalD (PB_serW κ ha.le) hz, e]
      refine (hpoly z _ Y hz.le hY fun j => ?_).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hY (by omega)) hC)
      split_ifs with hj
      · exact (hF j hj).trans (by linarith)
      · rw [norm_zero]; exact hY0
    have h1 : ‖ev z (evalD (serW κ a) S)‖ ^ p ≤ C ^ p * Y ^ s := by
      calc ‖ev z (evalD (serW κ a) S)‖ ^ p ≤ (C * Y ^ D) ^ p :=
            Real.rpow_le_rpow (norm_nonneg _) hh hp0.le
        _ = C ^ p * (Y ^ D) ^ p := Real.mul_rpow hC (pow_nonneg hY0 _)
        _ = C ^ p * Y ^ s := by rw [← Real.rpow_natCast Y D, ← Real.rpow_mul hY0, hDp]
    have hts_eq : ∀ k, t k ^ s = c k * ‖1 - z ^ (k + 1)‖ ^ (-(1 / 2) : ℝ) := by
      intro k
      simp only [ht, hcdef]
      rw [Real.div_rpow (hA0 k) (pow_nonneg (hv0 k).le _), ← Real.rpow_natCast _ m,
        ← Real.rpow_mul (hv0 k).le, hms, Real.rpow_neg (hv0 k).le, div_eq_mul_inv]
    have htss : Summable fun k => t k ^ s := by
      refine Summable.of_nonneg_of_le (fun k => Real.rpow_nonneg (ht0 k) s) (fun k => ?_)
        (hc.mul_right ((1 - ‖z‖) ^ (-(1 / 2) : ℝ)))
      rw [hts_eq]
      exact mul_le_mul_of_nonneg_left (rpow_neg_anti hz' (hvl k) (by norm_num)) (hc0 k)
    have h2 : Y ^ s ≤ 1 + C1 ^ s * ∑' k, t k ^ s := by
      rw [hYdef]
      have e1 := rpow_add_le' zero_le_one hCT hs0.le hs1
      rw [Real.one_rpow, Real.mul_rpow hC1 hT0] at e1
      have e2 := mul_le_mul_of_nonneg_left (rpow_tsum_le ht0 hts hs0 hs1 htss) hC1s
      linarith
    rw [tsum_congr hts_eq] at h2
    have hSig0 : 0 ≤ ∑' k, c k * ‖1 - z ^ (k + 1)‖ ^ (-(1 / 2) : ℝ) :=
      tsum_nonneg fun k => mul_nonneg (hc0 k) (Real.rpow_nonneg (hv0 k).le _)
    have h3 := mul_le_mul_of_nonneg_left h2 hCp
    have h4 : 1 + C1 ^ s * ∑' k, c k * ‖1 - z ^ (k + 1)‖ ^ (-(1 / 2) : ℝ) ≤
        (1 + C1 ^ s) * (1 + ∑' k, c k * ‖1 - z ^ (k + 1)‖ ^ (-(1 / 2) : ℝ)) := by
      nlinarith
    have h5 := mul_le_mul_of_nonneg_left h4 hCp
    rw [← mul_assoc] at h5
    exact h1.trans (h3.trans h5)
  have hcont : ContinuousOn (fun z => ‖ev z (evalD (serW κ a) S)‖ ^ p) (ball 0 1) :=
    (Real.continuous_rpow_const hp0.le).comp_continuousOn
      (differentiableOn_ev ((PB_serW κ ha.le).evalD S)).continuousOn.norm
  exact ⟨p, C ^ p * (1 + C1 ^ s) * (1 + √2 * ∑' k, c k), hp0, fun r hr0 hr1 =>
    hardy_majorant hc0 hc hcont (mul_nonneg hCp (by linarith)) hpt hr0 hr1⟩

end

end HT.W

#print axioms HT.W.hardy_bound
