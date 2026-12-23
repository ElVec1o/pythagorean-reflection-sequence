import HTW9
import HTW10
import HTW11

/-!
# HTW12: the limit along roots of unity (replaces hand write-up sections 4, 5, 6)

Let `w` be a `Good` point, approximated by `N`-th roots of unity `ζ`.  On the radius through `ζ` the terms with
`N ∣ k` of the `j`-th derivative add up to a number of modulus between `(1/2)‖a‖^N TR j N x` and
`(3/2)‖a‖^N TR j N x` (`polar_part`), and the other terms tend to `phi κ a j w` (`NP_tendsto`).  Choosing `x` on
each radius with `‖a‖^N TR n N x = ε` (intermediate value theorem), the polar parts of order `j < n` tend to `0`
(`b_small`) and that of order `n` stays in the annulus `ε/2 ≤ ‖z‖ ≤ 3ε/2`.  Passing to a limit point `z`:

`exists_root_annulus`: if `P(q, f(q), …, f^(n)(q)) = 0` in the disc, then for every `ε > 0` there is `z` with
`ε/2 ≤ ‖z‖ ≤ 3ε/2` and `P(w, φ₀(w), …, φₙ(w) + z) = 0`.
-/

namespace HT.W

open PowerSeries Filter Topology Metric

noncomputable section

/-- The terms with `N ∤ k` of the `j`-th derivative of `∑ aᵏ qᵏ/(1-qᵏ)^(κ+1)`. -/
def NP (κ j : ℕ) (a : ℂ) (N : ℕ) (q : ℂ) : ℂ :=
  ∑' k, if (k = 0 ∨ ¬ N ∣ k) then a ^ k * Gd κ j k q else 0

theorem TR_zero_k (κ j : ℕ) (x : ℝ) : TR κ j 0 x = 0 := by
  unfold TR
  have : ∀ n, tcN κ j 0 n = 0 := by
    intro n
    unfold tcN
    rw [if_neg, zero_mul]
    rintro ⟨h1, h2⟩
    exact h2 (Nat.eq_zero_of_zero_dvd h1)
  simp [this]

theorem polar_part (κ j : ℕ) {a : ℂ} (ha : ‖a‖ < 1) {N : ℕ} (hN : 1 ≤ N) (haN : ‖a‖ ^ N ≤ 1 / 3)
    {ζ : ℂ} (hζ : ζ ^ N = 1) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    1 / 2 * (‖a‖ ^ N * TR κ j N x) ≤
      ‖ev ((x : ℂ) * ζ) ((PowerSeries.derivative ℂ)^[j] (serW κ a)) - NP κ j a N ((x : ℂ) * ζ)‖ ∧
    ‖ev ((x : ℂ) * ζ) ((PowerSeries.derivative ℂ)^[j] (serW κ a)) - NP κ j a N ((x : ℂ) * ζ)‖ ≤
      3 / 2 * (‖a‖ ^ N * TR κ j N x) := by
  have hζ1 : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζ (by omega)
  set q : ℂ := (x : ℂ) * ζ with hq
  have hqn : ‖q‖ < 1 := by
    rw [hq, norm_mul, hζ1, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0]
    exact hx1
  obtain ⟨hsn, hev⟩ := (serW_family κ j ha.le).2 q hqn
  set s : ℕ → ℂ := fun k => a ^ k * ev q ((PowerSeries.derivative ℂ)^[j] (tser κ k)) with hs
  set f1 : ℕ → ℂ := fun k => if (k = 0 ∨ ¬ N ∣ k) then a ^ k * Gd κ j k q else 0 with hf1
  set f2 : ℕ → ℂ := fun k => if N ∣ k then s k else 0 with hf2
  have hs0 : s 0 = 0 := by
    simp only [hs]
    rw [ev_iterate_tser' κ j 0 hqn, Gd_zero, mul_zero]
  have hadd : ∀ k, f1 k + f2 k = s k := by
    intro k
    simp only [hf1, hf2]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [if_pos (Or.inl rfl), if_pos (dvd_zero N), Gd_zero, mul_zero, zero_add]
    · by_cases hd : N ∣ k
      · rw [if_neg (by rintro (h | h); omega; exact h hd), if_pos hd, zero_add]
      · rw [if_pos (Or.inr hd), if_neg hd, add_zero]
        simp only [hs]
        rw [ev_iterate_tser' κ j k hqn]
  have hf2n : ∀ k, ‖f2 k‖ ≤ ‖s k‖ := by
    intro k
    simp only [hf2]
    split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _
  have hf1n : ∀ k, ‖f1 k‖ ≤ ‖s k‖ := by
    intro k
    have h := hadd k
    simp only [hf1, hf2] at h ⊢
    by_cases hd : N ∣ k
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [if_pos (Or.inl rfl), Gd_zero, mul_zero, norm_zero]; exact norm_nonneg _
      · rw [if_neg (by rintro (h | h); omega; exact h hd), norm_zero]; exact norm_nonneg _
    · rw [if_neg hd, add_zero] at h
      rw [h]
  have hsum1 : Summable f1 := Summable.of_norm_bounded hsn hf1n
  have hsum2 : Summable f2 := Summable.of_norm_bounded hsn hf2n
  have hdiff : ev q ((PowerSeries.derivative ℂ)^[j] (serW κ a)) - NP κ j a N q = ∑' k, f2 k := by
    rw [hev, NP]
    have : ∑' k, s k = ∑' k, f1 k + ∑' k, f2 k := by
      rw [← hsum1.tsum_add hsum2]
      exact tsum_congr fun k => (hadd k).symm
    rw [this]
    ring
  rw [hdiff]
  have htw : ζ ^ j * ∑' k, f2 k =
      ∑' k, (if N ∣ k then a ^ k * ((TR κ j k x : ℝ) : ℂ) else 0) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    simp only [hf2, hs]
    by_cases hd : N ∣ k
    · obtain ⟨m, rfl⟩ := hd
      have hζk : ζ ^ (N * m) = 1 := by rw [pow_mul, hζ, one_pow]
      rw [if_pos (Dvd.intro _ rfl), if_pos (Dvd.intro _ rfl), ← twist κ j hζk x]
      ring
    · rw [if_neg hd, if_neg hd, mul_zero]
  have hnorm : ‖∑' k, f2 k‖ = ‖∑' k, (if N ∣ k then a ^ k * ((TR κ j k x : ℝ) : ℂ) else 0)‖ := by
    rw [← htw, norm_mul, norm_pow, hζ1, one_pow, one_mul]
  rw [hnorm]
  obtain ⟨_, hup, hlo⟩ := polar_bounds hN haN (T := fun k => TR κ j k x)
    (fun k => TR_nonneg κ j k hx0) (fun k hk => TR_le_of_dvd κ j hk hx0 hx1) (TR_zero_k κ j x)
  constructor
  · linarith
  · linarith

theorem sep_bound {w ζ : ℂ} {c : ℝ} (hw1 : ‖w‖ = 1) (hc : 0 < c)
    (hdio : ∀ k : ℕ, 1 ≤ k → c / (k : ℝ) ^ 2 ≤ ‖1 - w ^ k‖) {N : ℕ} (hN : 1 ≤ N) (hζ : ζ ^ N = 1)
    (hsep : ∀ k : ℕ, ¬ N ∣ k → 4 / (N : ℝ) ≤ ‖1 - ζ ^ k‖) (hζw : ‖w - ζ‖ ≤ 8 / (N : ℝ) ^ 2)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {k : ℕ} (hk : 1 ≤ k) (hd : ¬ N ∣ k) :
    c / 16 / (k : ℝ) ^ 3 ≤ ‖1 - ((x : ℂ) * ζ) ^ k‖ := by
  have hζ1 : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζ (by omega)
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hM : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set K : ℝ := (k : ℝ) with hKdef
  set M : ℝ := (N : ℝ) with hMdef
  set D : ℝ := ‖1 - ζ ^ k‖ with hD
  have hD0 : 0 ≤ D := norm_nonneg _
  have hK2 : (0 : ℝ) < K ^ 2 := by positivity
  have hK3 : (0 : ℝ) < K ^ 3 := by positivity
  have hM2 : (0 : ℝ) < M ^ 2 := by positivity
  have h1 : ‖w ^ k - ζ ^ k‖ ≤ K * ‖w - ζ‖ := by
    have := norm_pow_sub_pow_le w ζ (B := 1) le_rfl hw1.le hζ1.le k
    simpa using this
  have h2 : ‖1 - w ^ k‖ ≤ D + K * ‖w - ζ‖ := by
    have e : 1 - w ^ k = (1 - ζ ^ k) - (w ^ k - ζ ^ k) := by ring
    rw [e]
    exact (norm_sub_le _ _).trans (by linarith)
  have h3 : c ≤ K ^ 2 * ‖1 - w ^ k‖ := by
    have := hdio k hk
    rw [div_le_iff₀ hK2] at this
    linarith
  have h4 : ‖w - ζ‖ * M ^ 2 ≤ 8 := by
    rw [le_div_iff₀ hM2] at hζw
    exact hζw
  have h5 : 4 ≤ D * M := by
    have := hsep k hd
    rw [div_le_iff₀ (by linarith)] at this
    exact this
  have hnn : 0 ≤ ‖w - ζ‖ := norm_nonneg _
  have key : c ≤ 8 * K ^ 3 * D := by
    by_cases hcase : 16 * K ^ 3 ≤ c * M ^ 2
    · -- K^3 ‖w - ζ‖ ≤ c / 2
      have h6 : K ^ 3 * ‖w - ζ‖ * M ^ 2 ≤ c / 2 * M ^ 2 := by
        have : K ^ 3 * ‖w - ζ‖ * M ^ 2 = K ^ 3 * (‖w - ζ‖ * M ^ 2) := by ring
        rw [this]
        have := mul_le_mul_of_nonneg_left h4 hK3.le
        linarith
      have h7 : K ^ 3 * ‖w - ζ‖ ≤ c / 2 := le_of_mul_le_mul_right h6 hM2
      have h8 : K ^ 2 * ‖1 - w ^ k‖ ≤ K ^ 2 * D + K ^ 3 * ‖w - ζ‖ := by
        have := mul_le_mul_of_nonneg_left h2 hK2.le
        have e : K ^ 2 * (D + K * ‖w - ζ‖) = K ^ 2 * D + K ^ 3 * ‖w - ζ‖ := by ring
        linarith
      have h9 : K ^ 2 * D ≤ K ^ 3 * D := by
        have : K ^ 2 ≤ K ^ 3 := pow_le_pow_right₀ hK (by norm_num)
        exact mul_le_mul_of_nonneg_right this hD0
      linarith
    · push Not at hcase
      have h6 : c * M ≤ c * M ^ 2 := by
        have : M ≤ M ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_left this hc.le
      have h7 : c * 4 ≤ c * (D * M) := mul_le_mul_of_nonneg_left h5 hc.le
      have h8 : c * (D * M) = (c * M) * D := by ring
      have h9 : (c * M) * D ≤ 16 * K ^ 3 * D := mul_le_mul_of_nonneg_right (by linarith) hD0
      linarith
  have hζk : ‖ζ ^ k‖ = 1 := by rw [norm_pow, hζ1, one_pow]
  have h10 := norm_one_sub_le hζk (R := x ^ k) (pow_nonneg hx0 k) (pow_le_one₀ hx0 hx1)
  have e : ((x ^ k : ℝ) : ℂ) * ζ ^ k = ((x : ℂ) * ζ) ^ k := by push_cast; ring
  rw [e] at h10
  rw [div_div, div_le_iff₀ (by positivity)]
  nlinarith

section Sequence

variable {κ n : ℕ} {a w : ℂ} {ε c : ℝ} {N : ℕ → ℕ} {ζ : ℕ → ℂ} {x : ℕ → ℝ}

theorem tendsto_aN (ha : ‖a‖ < 1) (hNge : ∀ i, i ≤ N i) :
    Tendsto (fun i => ‖a‖ ^ N i) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg a) ha).comp
    (tendsto_atTop_mono hNge tendsto_id)

theorem x_gt (ha : ‖a‖ < 1) (hε : 0 < ε) (hNge : ∀ i, i ≤ N i) (hx0 : ∀ i, 0 ≤ x i)
    (hxε : ∀ i, n < N i → ‖a‖ ^ N i * TR κ n (N i) (x i) = ε) {x' : ℝ} (h0 : 0 ≤ x') (h1 : x' < 1) :
    ∀ᶠ i in atTop, x' < x i := by
  have hN : Tendsto N atTop atTop := tendsto_atTop_mono hNge tendsto_id
  have e : Tendsto (fun i => ‖a‖ ^ N i * TR κ n 1 x') atTop (𝓝 0) := by
    simpa using (tendsto_aN ha hNge).mul_const (TR κ n 1 x')
  filter_upwards [(tendsto_order.1 e).2 ε hε, hN.eventually_gt_atTop n] with i h2 h3
  by_contra hle
  push Not at hle
  have m1 := TR_mono κ n (N i) (hx0 i) hle h1
  have m2 := TR_le_of_dvd κ n (one_dvd (N i)) h0 h1
  have := mul_le_mul_of_nonneg_left (m1.trans m2) (pow_nonneg (norm_nonneg a) (N i))
  rw [hxε i h3] at this
  linarith

theorem tendsto_x (ha : ‖a‖ < 1) (hε : 0 < ε) (hNge : ∀ i, i ≤ N i) (hx0 : ∀ i, 0 ≤ x i)
    (hx1 : ∀ i, x i < 1) (hxε : ∀ i, n < N i → ‖a‖ ^ N i * TR κ n (N i) (x i) = ε) :
    Tendsto x atTop (𝓝 1) := by
  refine tendsto_order.2 ⟨fun a' ha' => ?_, fun a' ha' => Eventually.of_forall fun i => (hx1 i).trans ha'⟩
  exact (x_gt ha hε hNge hx0 hxε (le_max_right a' 0) (max_lt ha' one_pos)).mono
    fun i hi => (le_max_left _ _).trans_lt hi

theorem tendsto_ζ (hNge : ∀ i, i ≤ N i) (hζw : ∀ i, ‖w - ζ i‖ ≤ 8 / (N i : ℝ) ^ 2) :
    Tendsto ζ atTop (𝓝 w) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (8 : ℝ))
  filter_upwards [eventually_ge_atTop 1] with i hi
  rw [norm_sub_rev]
  refine (hζw i).trans ?_
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hiN : (i : ℝ) ≤ N i := by exact_mod_cast hNge i
  have : (i : ℝ) ≤ (N i : ℝ) ^ 2 := by nlinarith
  exact div_le_div_of_nonneg_left (by norm_num) (by linarith) this

theorem b_step (ha : ‖a‖ < 1) (hε : 0 < ε) (hNge : ∀ i, i ≤ N i) (hx0 : ∀ i, 0 ≤ x i)
    (hx1 : ∀ i, x i < 1) (hxε : ∀ i, n < N i → ‖a‖ ^ N i * TR κ n (N i) (x i) = ε) (j : ℕ)
    (hQ : ∃ B : ℝ, ∀ᶠ i in atTop, ‖a‖ ^ N i * TR κ (j + 1) (N i) (x i) ≤ B) :
    Tendsto (fun i => ‖a‖ ^ N i * TR κ j (N i) (x i)) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := hQ
  set B' : ℝ := max B 1 with hB'
  have hB1 : 1 ≤ B' := le_max_right _ _
  refine tendsto_order.2 ⟨fun a' ha' => Eventually.of_forall fun i =>
    lt_of_lt_of_le ha' (mul_nonneg (pow_nonneg (norm_nonneg a) _) (TR_nonneg κ j _ (hx0 i))),
    fun δ hδ => ?_⟩
  set τ : ℝ := min (δ / (2 * B')) (1 / 2) with hτ
  have hτ0 : 0 < τ := lt_min (by positivity) (by norm_num)
  have hτ1 : τ ≤ 1 / 2 := min_le_right _ _
  have hτB : τ * B' ≤ δ / 2 := by
    have : τ ≤ δ / (2 * B') := min_le_left _ _
    calc τ * B' ≤ δ / (2 * B') * B' := mul_le_mul_of_nonneg_right this (by linarith)
      _ = δ / 2 := by field_simp
  have h00 : (0 : ℝ) ≤ 1 - τ := by linarith
  have h01 : 1 - τ < 1 := by linarith
  have e : Tendsto (fun i => ‖a‖ ^ N i * TR κ j 1 (1 - τ)) atTop (𝓝 0) := by
    simpa using (tendsto_aN ha hNge).mul_const (TR κ j 1 (1 - τ))
  filter_upwards [x_gt ha hε hNge hx0 hxε h00 h01, hB,
    (tendsto_order.1 e).2 (δ / 2) (by positivity)] with i h1 h2 h3
  have hA : 0 ≤ ‖a‖ ^ N i := pow_nonneg (norm_nonneg a) _
  have m := TR_le_add κ j (N i) h00 h1.le (hx1 i)
  have m2 := TR_le_of_dvd κ j (one_dvd (N i)) h00 h01
  have hT1 : 0 ≤ TR κ (j + 1) (N i) (x i) := TR_nonneg κ (j + 1) _ (hx0 i)
  have m3 : (x i - (1 - τ)) * TR κ (j + 1) (N i) (x i) ≤ τ * TR κ (j + 1) (N i) (x i) :=
    mul_le_mul_of_nonneg_right (by linarith [hx1 i]) hT1
  have m4 : ‖a‖ ^ N i * TR κ j (N i) (x i) ≤
      ‖a‖ ^ N i * TR κ j 1 (1 - τ) + τ * (‖a‖ ^ N i * TR κ (j + 1) (N i) (x i)) := by
    have := mul_le_mul_of_nonneg_left (m.trans (add_le_add m2 m3)) hA
    linarith
  have m5 : τ * (‖a‖ ^ N i * TR κ (j + 1) (N i) (x i)) ≤ τ * B' :=
    mul_le_mul_of_nonneg_left (h2.trans (le_max_left _ _)) hτ0.le
  linarith

theorem b_small (ha : ‖a‖ < 1) (hε : 0 < ε) (hNge : ∀ i, i ≤ N i) (hx0 : ∀ i, 0 ≤ x i)
    (hx1 : ∀ i, x i < 1) (hxε : ∀ i, n < N i → ‖a‖ ^ N i * TR κ n (N i) (x i) = ε) {j : ℕ}
    (hj : j < n) : Tendsto (fun i => ‖a‖ ^ N i * TR κ j (N i) (x i)) atTop (𝓝 0) := by
  have hN : Tendsto N atTop atTop := tendsto_atTop_mono hNge tendsto_id
  have Q : ∀ d j : ℕ, j + d = n →
      ∃ B : ℝ, ∀ᶠ i in atTop, ‖a‖ ^ N i * TR κ j (N i) (x i) ≤ B := by
    intro d
    induction d with
    | zero =>
      intro j hj
      have : j = n := by omega
      subst this
      exact ⟨ε, by filter_upwards [hN.eventually_gt_atTop j] with i hi; rw [hxε i hi]⟩
    | succ d ih =>
      intro j hj
      have h1 := b_step ha hε hNge hx0 hx1 hxε j (ih (j + 1) (by omega))
      exact ⟨1, ((tendsto_order.1 h1).2 1 one_pos).mono fun i hi => hi.le⟩
  exact b_step ha hε hNge hx0 hx1 hxε j (Q (n - (j + 1)) (j + 1) (by omega))

theorem NP_tendsto (ha : ‖a‖ < 1) (hε : 0 < ε) (hw1 : ‖w‖ = 1) (hc : 0 < c)
    (hdio : ∀ k : ℕ, 1 ≤ k → c / (k : ℝ) ^ 2 ≤ ‖1 - w ^ k‖)
    (hNge : ∀ i, i ≤ N i) (hN1 : ∀ i, 1 ≤ N i) (hζN : ∀ i, ζ i ^ N i = 1)
    (hζsep : ∀ i, ∀ k : ℕ, ¬ N i ∣ k → 4 / (N i : ℝ) ≤ ‖1 - ζ i ^ k‖)
    (hζw : ∀ i, ‖w - ζ i‖ ≤ 8 / (N i : ℝ) ^ 2)
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i < 1)
    (hxε : ∀ i, n < N i → ‖a‖ ^ N i * TR κ n (N i) (x i) = ε) (j : ℕ) :
    Tendsto (fun i => NP κ j a (N i) ((x i : ℂ) * ζ i)) atTop (𝓝 (phi κ a j w)) := by
  have hN : Tendsto N atTop atTop := tendsto_atTop_mono hNge tendsto_id
  have hq : Tendsto (fun i => (x i : ℂ) * ζ i) atTop (𝓝 w) := by
    have h1 : Tendsto (fun i => (x i : ℂ)) atTop (𝓝 ((1 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 1).comp (tendsto_x ha hε hNge hx0 hx1 hxε)
    have := h1.mul (tendsto_ζ hNge hζw)
    simpa using this
  have hwk : ∀ k : ℕ, 1 ≤ k → w ^ k ≠ 1 := by
    intro k hk h1
    have := hdio k hk
    rw [h1, sub_self, norm_zero] at this
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have : 0 < c / (k : ℝ) ^ 2 := by positivity
    linarith
  unfold NP
  refine tendsto_terms κ j ha hwk (A := fun i k => k = 0 ∨ ¬ N i ∣ k) (c := c / 16) (by positivity) hq
    (Eventually.of_forall fun i => ⟨?_, fun k hk hA => ?_⟩) (fun k => ?_)
  · have hζ1 : ‖ζ i‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (hζN i) (by have := hN1 i; omega)
    rw [norm_mul, hζ1, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hx0 i)]
    exact (hx1 i).le
  · exact sep_bound hw1 hc hdio (hN1 i) (hζN i) (hζsep i) (hζw i) (hx0 i) (hx1 i).le hk
      (hA.resolve_left (by omega))
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact Eventually.of_forall fun _ => Or.inl rfl
    · filter_upwards [hN.eventually_gt_atTop k] with i hi
      exact Or.inr fun hd => by
        have := Nat.le_of_dvd hk hd
        omega

end Sequence

theorem exists_root_annulus (κ n : ℕ) {a w : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1) (hw : Good w)
    (P : MvPolynomial ℕ (Polynomial ℂ)) (hvars : ∀ j ∈ P.vars, j ≤ n)
    (hP : ∀ q : ℂ, ‖q‖ < 1 → MvPolynomial.eval₂ (Polynomial.evalRingHom q)
      (fun j => ev q ((PowerSeries.derivative ℂ)^[j] (serW κ a))) P = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ z : ℂ, ε / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 3 * ε / 2 ∧
      MvPolynomial.eval₂ (Polynomial.evalRingHom w)
        (fun j => phi κ a j w + if j = n then z else 0) P = 0 := by
  obtain ⟨hw1, c, hc, hdio, happ⟩ := hw
  obtain ⟨M0, hM0⟩ : ∃ M0 : ℕ, ∀ m ≥ M0, ‖a‖ ^ m ≤ 1 / 3 := by
    have := (tendsto_order.1 (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg a) ha)).2 (1 / 3)
      (by norm_num)
    obtain ⟨M0, h⟩ := eventually_atTop.1 this
    exact ⟨M0, fun m hm => (h m hm).le⟩
  choose N hNge' hN1 ζ hζN hζsep hζw using fun i : ℕ => happ (max i (max M0 (n + 1)))
  have hNge : ∀ i, i ≤ N i := fun i => (le_max_left _ _).trans (hNge' i)
  have hNM : ∀ i, M0 ≤ N i := fun i =>
    ((le_max_left _ _).trans (le_max_right _ _)).trans (hNge' i)
  have hNn : ∀ i, n < N i := fun i =>
    ((le_max_right _ _).trans (le_max_right _ _)).trans (hNge' i)
  have hA : ∀ i, 0 < ‖a‖ ^ N i := fun i => pow_pos (norm_pos_iff.2 ha0) _
  have hx : ∀ i, ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ ‖a‖ ^ N i * TR κ n (N i) x = ε := by
    intro i
    obtain ⟨x1, h0, h1, hgt⟩ := TR_unbounded κ (hNn i) (ε / ‖a‖ ^ N i)
    have hcont : ContinuousOn (TR κ n (N i)) (Set.Icc 0 x1) :=
      (continuousOn_TR κ n (N i)).mono fun t ht => ⟨ht.1, ht.2.trans_lt h1⟩
    have hmem : ε / ‖a‖ ^ N i ∈ Set.Icc (TR κ n (N i) 0) (TR κ n (N i) x1) := by
      rw [TR_zero_arg κ (hNn i)]
      exact ⟨(div_pos hε (hA i)).le, hgt.le⟩
    obtain ⟨t, ht, hte⟩ := intermediate_value_Icc h0 hcont hmem
    have hne := (hA i).ne'
    exact ⟨t, ht.1, ht.2.trans_lt h1, by rw [hte]; field_simp⟩
  choose x hx0 hx1 hxε' using hx
  have hxε : ∀ i, n < N i → ‖a‖ ^ N i * TR κ n (N i) (x i) = ε := fun i _ => hxε' i
  set q : ℕ → ℂ := fun i => (x i : ℂ) * ζ i with hqdef
  have hqn : ∀ i, ‖q i‖ < 1 := by
    intro i
    have hζ1 : ‖ζ i‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (hζN i) (by have := hN1 i; omega)
    simp only [hqdef]
    rw [norm_mul, hζ1, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hx0 i)]
    exact hx1 i
  have hq : Tendsto q atTop (𝓝 w) := by
    have h1 : Tendsto (fun i => (x i : ℂ)) atTop (𝓝 ((1 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 1).comp (tendsto_x ha hε hNge hx0 hx1 hxε)
    have := h1.mul (tendsto_ζ hNge hζw)
    simpa using this
  set b : ℕ → ℕ → ℂ := fun i j =>
    ev (q i) ((PowerSeries.derivative ℂ)^[j] (serW κ a)) - NP κ j a (N i) (q i) with hbdef
  have hb : ∀ i j, 1 / 2 * (‖a‖ ^ N i * TR κ j (N i) (x i)) ≤ ‖b i j‖ ∧
      ‖b i j‖ ≤ 3 / 2 * (‖a‖ ^ N i * TR κ j (N i) (x i)) := fun i j =>
    polar_part κ j ha (hN1 i) (hM0 _ (hNM i)) (hζN i) (hx0 i) (hx1 i)
  have hbn : ∀ i, b i n ∈ closedBall (0 : ℂ) (3 * ε / 2) := by
    intro i
    rw [mem_closedBall, dist_zero_right]
    have := (hb i n).2
    rw [hxε' i] at this
    linarith
  obtain ⟨z, hz, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : ℂ) (3 * ε / 2)).tendsto_subseq hbn
  rw [mem_closedBall, dist_zero_right] at hz
  refine ⟨z, ?_, hz, ?_⟩
  · refine ge_of_tendsto' ((continuous_norm.tendsto z).comp hlim) fun i => ?_
    have := (hb (φ i) n).1
    rw [hxε' (φ i)] at this
    simp only [Function.comp_apply]
    linarith
  · have hy : ∀ j, j ≤ n →
        Tendsto (fun i => ev (q (φ i)) ((PowerSeries.derivative ℂ)^[j] (serW κ a))) atTop
          (𝓝 (phi κ a j w + if j = n then z else 0)) := by
      intro j hj
      have hNPt := (NP_tendsto ha hε hw1 hc hdio hNge hN1 hζN hζsep hζw hx0 hx1 hxε j).comp
        hφ.tendsto_atTop
      have hbt : Tendsto (fun i => b (φ i) j) atTop (𝓝 (if j = n then z else 0)) := by
        by_cases h : j = n
        · subst h
          rw [if_pos rfl]
          exact hlim
        · rw [if_neg h]
          have h0 := (b_small ha hε hNge hx0 hx1 hxε (lt_of_le_of_ne hj h)).const_mul (3 / 2)
          rw [mul_zero] at h0
          exact (squeeze_zero_norm (fun i => (hb i j).2) h0).comp hφ.tendsto_atTop
      refine (hNPt.add hbt).congr fun i => ?_
      simp only [Function.comp_apply, hbdef, hqdef]
      ring
    set y0 : ℕ → ℂ := fun j => phi κ a j w + if j = n then z else 0 with hy0
    have ht := tendsto_eval₂ P (hq.comp hφ.tendsto_atTop)
      (y := fun i j => if j ≤ n then ev (q (φ i)) ((PowerSeries.derivative ℂ)^[j] (serW κ a)) else y0 j)
      (y0 := y0) (fun j => by
        by_cases hj : j ≤ n
        · simp only [if_pos hj]
          exact hy j hj
        · simp only [if_neg hj]
          exact tendsto_const_nhds)
    have hz0 : ∀ i, MvPolynomial.eval₂ (Polynomial.evalRingHom ((q ∘ φ) i))
        (fun j => if j ≤ n then ev (q (φ i)) ((PowerSeries.derivative ℂ)^[j] (serW κ a)) else y0 j)
        P = 0 := by
      intro i
      rw [← hP (q (φ i)) (hqn _)]
      exact eval₂_congr_vars _ P fun j hj => by rw [if_pos (hvars j hj)]
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr fun i => (hz0 i).symm)

/-- **The separant vanishes on the boundary.** If `P(q, f, …, f^(n)) = 0` in the disc (`P` in the variables
`Y₀, …, Yₙ`), then `(∂P/∂Yₙ)(w, φ₀(w), …, φₙ(w)) = 0` at every `Good` point `w`. -/
theorem sep_boundary (κ n : ℕ) {a w : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1) (hw : Good w)
    (P : MvPolynomial ℕ (Polynomial ℂ)) (hvars : ∀ j ∈ P.vars, j ≤ n)
    (hP : ∀ q : ℂ, ‖q‖ < 1 → MvPolynomial.eval₂ (Polynomial.evalRingHom q)
      (fun j => ev q ((PowerSeries.derivative ℂ)^[j] (serW κ a))) P = 0) :
    MvPolynomial.eval₂ (Polynomial.evalRingHom w) (fun j => phi κ a j w)
      (MvPolynomial.pderiv n P) = 0 :=
  line_root_imp w (fun j => phi κ a j w) n P fun _ hε =>
    exists_root_annulus κ n ha0 ha hw P hvars hP hε

end

end HT.W

#print axioms HT.W.sep_boundary
