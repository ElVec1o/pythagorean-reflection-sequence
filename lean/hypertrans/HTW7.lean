import HTW6

/-!
# HTW7: `∑ₖ aᵏ qᵏ/(1-qᵏ)^(κ+1)` termwise, with all derivatives

`ev_tsum`: interchange of summation for a family of series with a uniform polynomial bound.
`coeff_iterate_serW`, `PB_serW`, `ev_iterate_serW`: for `‖a‖ ≤ 1`, `‖q‖ < 1`,
`ev q (f^(j)) = ∑ₖ aᵏ · ev q (tₖ^(j))` where `f = serW κ a` and `tₖ = tser κ k`.
-/

namespace HT.W

open PowerSeries Filter Topology

noncomputable section

theorem ev_tsum {g : ℕ → PowerSeries ℂ} {s : PowerSeries ℂ} {c : ℕ → ℂ} {C : ℝ} {p J : ℕ}
    (hb : ∀ k n, ‖coeff n (g k)‖ ≤ C * ((n : ℝ) + 1) ^ p)
    (hs : ∀ n, coeff n s = ∑ k ∈ Finset.range (n + J + 1), c k * coeff n (g k))
    (hsupp : ∀ k n, n + J < k → coeff n (g k) = 0)
    (hc : ∀ k, ‖c k‖ ≤ 1) :
    PB s ∧ ∀ q : ℂ, ‖q‖ < 1 →
      Summable (fun k => ‖c k * ev q (g k)‖) ∧ ev q s = ∑' k, c k * ev q (g k) := by
  have hC : 0 ≤ C := PB.const_nonneg (hb 0)
  have hsb : ∀ n, ‖coeff n s‖ ≤ (C * ((J : ℝ) + 1)) * ((n : ℝ) + 1) ^ (p + 1) := by
    intro n
    rw [hs]
    have h1 : ∀ k ∈ Finset.range (n + J + 1), ‖c k * coeff n (g k)‖ ≤ C * ((n : ℝ) + 1) ^ p := by
      intro k _
      rw [norm_mul]
      calc ‖c k‖ * ‖coeff n (g k)‖ ≤ 1 * (C * ((n : ℝ) + 1) ^ p) :=
            mul_le_mul (hc k) (hb k n) (norm_nonneg _) zero_le_one
        _ = C * ((n : ℝ) + 1) ^ p := one_mul _
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum h1).trans ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h2 : ((n + J + 1 : ℕ) : ℝ) ≤ ((J : ℝ) + 1) * ((n : ℝ) + 1) := by
      push_cast
      have : (0 : ℝ) ≤ (J : ℝ) * n := by positivity
      linarith
    calc ((n + J + 1 : ℕ) : ℝ) * (C * ((n : ℝ) + 1) ^ p)
        ≤ ((J : ℝ) + 1) * ((n : ℝ) + 1) * (C * ((n : ℝ) + 1) ^ p) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = C * ((J : ℝ) + 1) * ((n : ℝ) + 1) ^ (p + 1) := by ring
  refine ⟨⟨_, _, hsb⟩, fun q hq => ?_⟩
  set F : ℕ × ℕ → ℂ := fun x => c x.2 * coeff x.1 (g x.2) * q ^ x.1 with hF
  have hzero : ∀ n k, k ∉ Finset.range (n + J + 1) → F (n, k) = 0 := by
    intro n k hk
    have : n + J < k := by simpa using hk
    simp [hF, hsupp k n this]
  have hFn : Summable fun x => ‖F x‖ := by
    rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
    refine ⟨fun n => summable_of_ne_finset_zero (s := Finset.range (n + J + 1)) fun k hk => by
      rw [hzero n k hk, norm_zero], ?_⟩
    have hsum : Summable fun n : ℕ => C * ((J : ℝ) + 1) * (((n : ℝ) + 1) ^ (p + 1) * ‖q‖ ^ n) :=
      (summable_poly_geom (p + 1) (norm_nonneg q) hq).mul_left _
    refine hsum.of_nonneg_of_le (fun n => tsum_nonneg fun _ => norm_nonneg _) fun n => ?_
    rw [tsum_eq_sum (s := Finset.range (n + J + 1)) fun k hk => by rw [hzero n k hk, norm_zero]]
    have h1 : ∀ k ∈ Finset.range (n + J + 1), ‖F (n, k)‖ ≤ C * ((n : ℝ) + 1) ^ p * ‖q‖ ^ n := by
      intro k _
      simp only [hF, norm_mul, norm_pow]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc ‖c k‖ * ‖coeff n (g k)‖ ≤ 1 * (C * ((n : ℝ) + 1) ^ p) :=
            mul_le_mul (hc k) (hb k n) (norm_nonneg _) zero_le_one
        _ = C * ((n : ℝ) + 1) ^ p := one_mul _
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h2 : ((n + J + 1 : ℕ) : ℝ) ≤ ((J : ℝ) + 1) * ((n : ℝ) + 1) := by
      push_cast
      have : (0 : ℝ) ≤ (J : ℝ) * n := by positivity
      linarith
    calc ((n + J + 1 : ℕ) : ℝ) * (C * ((n : ℝ) + 1) ^ p * ‖q‖ ^ n)
        ≤ ((J : ℝ) + 1) * ((n : ℝ) + 1) * (C * ((n : ℝ) + 1) ^ p * ‖q‖ ^ n) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = C * ((J : ℝ) + 1) * (((n : ℝ) + 1) ^ (p + 1) * ‖q‖ ^ n) := by ring
  have hFs : Summable F := hFn.of_norm
  have hswap : Summable fun x : ℕ × ℕ => F (x.2, x.1) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.2 hFs
  have hk : ∀ k, ∑' n, F (n, k) = c k * ev q (g k) := by
    intro k
    unfold ev
    rw [← tsum_mul_left]
    exact tsum_congr fun n => by simp only [hF]; ring
  have hn : ∀ n, ∑' k, F (n, k) = coeff n s * q ^ n := by
    intro n
    rw [tsum_eq_sum (s := Finset.range (n + J + 1)) fun k hk => hzero n k hk, hs, Finset.sum_mul]
  constructor
  · have hswapn : Summable fun x : ℕ × ℕ => ‖F (x.2, x.1)‖ :=
      (Equiv.prodComm ℕ ℕ).summable_iff.2 hFn
    refine hswapn.prod.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
    rw [← hk k]
    exact norm_tsum_le_tsum_norm (hswapn.prod_factor k)
  · have h1 : ev q s = ∑' n, ∑' k, F (n, k) := by
      unfold ev
      exact tsum_congr fun n => (hn n).symm
    rw [h1, ← hFs.tsum_prod, ← (Equiv.prodComm ℕ ℕ).tsum_eq F]
    have h2 : ∑' x : ℕ × ℕ, F ((Equiv.prodComm ℕ ℕ) x) = ∑' x : ℕ × ℕ, F (x.2, x.1) := rfl
    rw [h2, hswap.tsum_prod]
    exact tsum_congr fun k => hk k

theorem coeff_serW (κ : ℕ) (a : ℂ) (n : ℕ) :
    coeff n (serW κ a) = ∑ k ∈ Finset.range (n + 1), a ^ k * coeff n (tser κ k) := by
  rw [serW, coeff_mk, coefW]
  have hsub : n.divisors ⊆ Finset.range (n + 1) := fun d hd =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.divisor_le hd))
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨hdn, hn⟩ := Nat.mem_divisors.1 hd
    rw [coeff_tser, if_pos ⟨hdn, hn⟩, wt, mul_comm]
  · intro k _ hk
    rw [coeff_tser, if_neg, mul_zero]
    rintro ⟨h1, h2⟩
    exact hk (Nat.mem_divisors.2 ⟨h1, h2⟩)

theorem coeff_iterate_serW (κ : ℕ) (a : ℂ) (j n : ℕ) :
    coeff n ((PowerSeries.derivative ℂ)^[j] (serW κ a)) =
      ∑ k ∈ Finset.range (n + j + 1), a ^ k * coeff n ((PowerSeries.derivative ℂ)^[j] (tser κ k)) := by
  rw [coeff_iterate_deriv, coeff_serW, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by rw [coeff_iterate_deriv]; ring

theorem norm_coeff_iterate_tser_le (κ j k n : ℕ) :
    ‖coeff n ((PowerSeries.derivative ℂ)^[j] (tser κ k))‖ ≤
      (((κ : ℝ) + 1) ^ κ * ((j : ℝ) + 1) ^ (κ + j)) * ((n : ℝ) + 1) ^ (κ + j) := by
  rw [coeff_iterate_deriv, norm_mul, Complex.norm_natCast]
  have h1 := norm_coeff_tser_le κ k (n + j)
  have h2 : (((n + j).descFactorial j : ℕ) : ℝ) ≤ (((n + j) ^ j : ℕ) : ℝ) := by
    exact_mod_cast Nat.descFactorial_le_pow _ _
  have h3 : ((n + j : ℕ) : ℝ) + 1 ≤ ((j : ℝ) + 1) * ((n : ℝ) + 1) := by
    push_cast
    have : (0 : ℝ) ≤ (j : ℝ) * n := by positivity
    linarith
  have h4 : (((n + j) ^ j : ℕ) : ℝ) ≤ (((n + j : ℕ) : ℝ) + 1) ^ j := by
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) j
  calc ‖coeff (n + j) (tser κ k)‖ * (((n + j).descFactorial j : ℕ) : ℝ)
      ≤ (((κ : ℝ) + 1) ^ κ * (((n + j : ℕ) : ℝ) + 1) ^ κ) * (((n + j : ℕ) : ℝ) + 1) ^ j :=
        mul_le_mul h1 (h2.trans h4) (by positivity) (by positivity)
    _ = ((κ : ℝ) + 1) ^ κ * (((n + j : ℕ) : ℝ) + 1) ^ (κ + j) := by rw [pow_add]; ring
    _ ≤ ((κ : ℝ) + 1) ^ κ * (((j : ℝ) + 1) * ((n : ℝ) + 1)) ^ (κ + j) := by
        gcongr
    _ = _ := by rw [mul_pow]; ring

theorem coeff_iterate_tser_eq_zero (κ j : ℕ) {k n : ℕ} (h : n + j < k) :
    coeff n ((PowerSeries.derivative ℂ)^[j] (tser κ k)) = 0 := by
  rw [coeff_iterate_deriv, coeff_tser, if_neg, zero_mul]
  rintro ⟨h1, h2⟩
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero h2) h1
  omega

theorem serW_family (κ j : ℕ) {a : ℂ} (ha : ‖a‖ ≤ 1) :
    PB ((PowerSeries.derivative ℂ)^[j] (serW κ a)) ∧ ∀ q : ℂ, ‖q‖ < 1 →
      Summable (fun k => ‖a ^ k * ev q ((PowerSeries.derivative ℂ)^[j] (tser κ k))‖) ∧
      ev q ((PowerSeries.derivative ℂ)^[j] (serW κ a)) =
        ∑' k, a ^ k * ev q ((PowerSeries.derivative ℂ)^[j] (tser κ k)) :=
  ev_tsum (g := fun k => (PowerSeries.derivative ℂ)^[j] (tser κ k)) (c := fun k => a ^ k)
    (fun k n => norm_coeff_iterate_tser_le κ j k n) (coeff_iterate_serW κ a j)
    (fun k n h => coeff_iterate_tser_eq_zero κ j h)
    (fun k => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ha)

theorem PB_serW (κ : ℕ) {a : ℂ} (ha : ‖a‖ ≤ 1) : PB (serW κ a) := (serW_family κ 0 ha).1

end

end HT.W

#print axioms HT.W.serW_family
