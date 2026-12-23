import HTW5
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# HTW6: the terms `q^k/(1-q^k)^(κ+1)` and their derivatives (hand write-up Lemma 2.1)

`tser κ k` is the formal series of `G κ k z = z^k/(1-z^k)^(κ+1)`; `Gd κ j k` is the `j`-th derivative of `G κ k`.
* `ev_tser`: the series sums to `G κ k` in the unit disc; `ev_iterate_tser`: same for all derivatives.
* `norm_Gd_le`: `‖Gd κ j k q‖ ≤ C_j k^j ‖1 - q^k‖^-(κ+1+j)` for `‖q‖ ≤ 1`, `q^k ≠ 1` (Cauchy estimate on a disc of
  radius `‖1 - q^k‖/(4k)`; no lower bound on `‖q‖` is needed).
* `continuousAt_Gd`: `Gd κ j k` is continuous where `z^k ≠ 1`.
-/

namespace HT.W

open PowerSeries Filter Topology Metric

noncomputable section

/-- The coefficient of `X^m` (`m ≥ 1`) in `X/(1-X)^(κ+1)`. -/
def wt (κ m : ℕ) : ℕ := (m - 1 + κ).choose κ

theorem wt_pos (κ m : ℕ) : 1 ≤ wt κ m := Nat.choose_pos (Nat.le_add_left _ _)

theorem wt_mono (κ : ℕ) {m m' : ℕ} (h : m ≤ m') : wt κ m ≤ wt κ m' :=
  Nat.choose_le_choose κ (by omega)

/-- The formal power series of `q^k/(1-q^k)^(κ+1)`. -/
def tser (κ k : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => if k ∣ n ∧ n ≠ 0 then ((wt κ (n / k) : ℕ) : ℂ) else 0

theorem coeff_tser (κ k n : ℕ) :
    coeff n (tser κ k) = if k ∣ n ∧ n ≠ 0 then ((wt κ (n / k) : ℕ) : ℂ) else 0 := by
  rw [tser, coeff_mk]

theorem norm_coeff_tser_le (κ k n : ℕ) :
    ‖coeff n (tser κ k)‖ ≤ ((κ : ℝ) + 1) ^ κ * ((n : ℝ) + 1) ^ κ := by
  rw [coeff_tser]
  split_ifs with h
  · rw [Complex.norm_natCast, ← mul_pow]
    have h1 : wt κ (n / k) ≤ (n + κ) ^ κ := by
      refine (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left ?_ κ)
      have : n / k ≤ n := Nat.div_le_self n k
      omega
    have h2 : ((wt κ (n / k) : ℕ) : ℝ) ≤ (((n + κ) ^ κ : ℕ) : ℝ) := by exact_mod_cast h1
    refine h2.trans ?_
    push_cast
    refine pow_le_pow_left₀ (by positivity) ?_ κ
    have : (0 : ℝ) ≤ (n : ℝ) * κ := by positivity
    nlinarith
  · rw [norm_zero]; positivity

theorem PB_tser (κ k : ℕ) : PB (tser κ k) := ⟨_, κ, norm_coeff_tser_le κ k⟩

/-- `G κ k z = z^k/(1-z^k)^(κ+1)`. -/
def G (κ k : ℕ) (z : ℂ) : ℂ := z ^ k / (1 - z ^ k) ^ (κ + 1)

/-- The `j`-th derivative of `G κ k`. -/
def Gd (κ j k : ℕ) (z : ℂ) : ℂ := iteratedDeriv j (G κ k) z

theorem ev_tser (κ : ℕ) {k : ℕ} (hk : 1 ≤ k) {q : ℂ} (hq : ‖q‖ < 1) : ev q (tser κ k) = G κ k q := by
  have hqk : ‖q ^ k‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hinj : Function.Injective fun l : ℕ => k * (l + 1) := fun a b h => by
    have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) h
    omega
  have hsupp : Function.support (fun n => coeff n (tser κ k) * q ^ n) ⊆
      Set.range fun l : ℕ => k * (l + 1) := by
    intro n hn
    rw [Function.mem_support, coeff_tser] at hn
    by_cases h : k ∣ n ∧ n ≠ 0
    · obtain ⟨⟨c, rfl⟩, h0⟩ := h
      have hc : c ≠ 0 := by rintro rfl; simp at h0
      exact ⟨c - 1, by show k * (c - 1 + 1) = k * c; rw [Nat.sub_add_cancel (by omega)]⟩
    · rw [if_neg h, zero_mul] at hn
      exact absurd rfl hn
  unfold ev
  rw [← hinj.tsum_eq hsupp]
  have hterm : ∀ l : ℕ, coeff (k * (l + 1)) (tser κ k) * q ^ (k * (l + 1)) =
      (((l + κ).choose κ : ℕ) : ℂ) * (q ^ k) ^ l * q ^ k := by
    intro l
    rw [coeff_tser, if_pos ⟨Dvd.intro _ rfl, by positivity⟩, Nat.mul_div_cancel_left _ (by omega : 0 < k)]
    simp only [wt, Nat.add_sub_cancel]
    rw [pow_mul, pow_succ]
    ring
  simp only [hterm]
  rw [tsum_mul_right, tsum_choose_mul_geometric_of_norm_lt_one κ hqk, G]
  ring

theorem differentiableAt_G (κ k : ℕ) {z : ℂ} (hz : z ^ k ≠ 1) : DifferentiableAt ℂ (G κ k) z := by
  unfold G
  refine (differentiableAt_pow k).div (((differentiableAt_const _).sub (differentiableAt_pow k)).pow _) ?_
  exact pow_ne_zero _ (sub_ne_zero.2 (Ne.symm hz))

theorem isOpen_pow_ne (k : ℕ) : IsOpen {z : ℂ | z ^ k ≠ 1} :=
  isOpen_ne_fun (continuous_pow k) continuous_const

theorem continuousAt_Gd (κ j k : ℕ) {z : ℂ} (hz : z ^ k ≠ 1) : ContinuousAt (Gd κ j k) z := by
  have hd : DifferentiableOn ℂ (G κ k) {z : ℂ | z ^ k ≠ 1} := fun w hw =>
    (differentiableAt_G κ k hw).differentiableWithinAt
  have han := (hd.analyticOnNhd (isOpen_pow_ne k)).iterated_deriv j
  have : Gd κ j k = deriv^[j] (G κ k) := by
    funext w; rw [Gd, iteratedDeriv_eq_iterate]
  rw [this]
  exact (han z hz).continuousAt

theorem ev_iterate_tser (κ j : ℕ) {k : ℕ} (hk : 1 ≤ k) {q : ℂ} (hq : ‖q‖ < 1) :
    ev q ((PowerSeries.derivative ℂ)^[j] (tser κ k)) = Gd κ j k q := by
  rw [← iteratedDeriv_ev (PB_tser κ k) j hq, Gd]
  refine Filter.EventuallyEq.iteratedDeriv_eq j ?_
  have : ∀ᶠ z in 𝓝 q, ‖z‖ < 1 := (continuous_norm.tendsto q).eventually (gt_mem_nhds hq)
  filter_upwards [this] with z hz
  exact ev_tser κ hk hz

theorem norm_pow_sub_pow_le (z w : ℂ) {B : ℝ} (hB : 1 ≤ B) (hz : ‖z‖ ≤ B) (hw : ‖w‖ ≤ B) (k : ℕ) :
    ‖z ^ k - w ^ k‖ ≤ k * ‖z - w‖ * B ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : z ^ (k + 1) - w ^ (k + 1) = z * (z ^ k - w ^ k) + (z - w) * w ^ k := by ring
    have h1 : ‖z * (z ^ k - w ^ k)‖ ≤ B * (k * ‖z - w‖ * B ^ k) := by
      rw [norm_mul]
      exact mul_le_mul hz ih (norm_nonneg _) (by linarith)
    have h2 : ‖(z - w) * w ^ k‖ ≤ ‖z - w‖ * B ^ (k + 1) := by
      rw [norm_mul, norm_pow]
      have : ‖w‖ ^ k ≤ B ^ (k + 1) :=
        (pow_le_pow_left₀ (norm_nonneg _) hw k).trans (pow_le_pow_right₀ hB (Nat.le_succ k))
      exact mul_le_mul_of_nonneg_left this (norm_nonneg _)
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    push_cast
    ring

theorem exp_half_le_two : Real.exp (1 / 2) ≤ 2 := by
  by_contra h
  push Not at h
  have h1 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have h2 := Real.exp_one_lt_d9
  nlinarith

/-- **Lemma 2.1.** -/
theorem norm_Gd_le (κ j : ℕ) {k : ℕ} (hk : 1 ≤ k) {q : ℂ} (hq : ‖q‖ ≤ 1) (hqk : q ^ k ≠ 1) :
    ‖Gd κ j k q‖ ≤ (j.factorial * 2 ^ (κ + 2) * 4 ^ j : ℝ) * (k : ℝ) ^ j / ‖1 - q ^ k‖ ^ (κ + 1 + j) := by
  set D : ℝ := ‖1 - q ^ k‖ with hD
  have hD0 : 0 < D := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hqk))
  have hD2 : D ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_pow]
    have : ‖q‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) hq
    linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set δ : ℝ := D / (4 * k) with hδ
  have hδ0 : 0 < δ := by positivity
  have hkδ : (k : ℝ) * δ = D / 4 := by rw [hδ]; field_simp
  have hBk : (1 + δ) ^ k ≤ 2 := by
    have h1 : 1 + δ ≤ Real.exp δ := by have := Real.add_one_le_exp δ; linarith
    have h2 : (1 + δ) ^ k ≤ Real.exp δ ^ k := pow_le_pow_left₀ (by positivity) h1 k
    have h3 : Real.exp δ ^ k = Real.exp (k * δ) := by rw [← Real.exp_nat_mul]
    have h4 : Real.exp (k * δ) ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 (by rw [hkδ]; linarith)
    exact (h2.trans (h3.le.trans h4)).trans exp_half_le_two
  have hball : ∀ z ∈ closedBall q δ, ‖z ^ k‖ ≤ 2 ∧ D / 2 ≤ ‖1 - z ^ k‖ := by
    intro z hz
    have hzq : ‖z - q‖ ≤ δ := by simpa [dist_eq_norm] using hz
    have hzB : ‖z‖ ≤ 1 + δ := by
      have := norm_add_le q (z - q)
      rw [add_sub_cancel] at this
      linarith
    have hqB : ‖q‖ ≤ 1 + δ := by linarith
    have h1 := norm_pow_sub_pow_le z q (by linarith : (1 : ℝ) ≤ 1 + δ) hzB hqB k
    have h2 : ‖z ^ k - q ^ k‖ ≤ D / 2 := by
      refine h1.trans ?_
      have : (k : ℝ) * ‖z - q‖ * (1 + δ) ^ k ≤ k * δ * 2 := by
        gcongr
      rw [hkδ] at this
      linarith
    constructor
    · rw [norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) hzB k).trans hBk
    · have h3 : 1 - q ^ k = (1 - z ^ k) + (z ^ k - q ^ k) := by ring
      have h4 := norm_add_le (1 - z ^ k) (z ^ k - q ^ k)
      rw [← h3] at h4
      linarith
  have hsub : closedBall q δ ⊆ {z : ℂ | z ^ k ≠ 1} := by
    intro z hz h1
    have := (hball z hz).2
    rw [h1, sub_self, norm_zero] at this
    linarith
  have hd : DifferentiableOn ℂ (G κ k) {z : ℂ | z ^ k ≠ 1} := fun w hw =>
    (differentiableAt_G κ k hw).differentiableWithinAt
  have hC : ∀ z ∈ sphere q δ, ‖G κ k z‖ ≤ 2 ^ (κ + 2) / D ^ (κ + 1) := by
    intro z hz
    obtain ⟨h1, h2⟩ := hball z (sphere_subset_closedBall hz)
    rw [G, norm_div, norm_pow (1 - z ^ k)]
    have h3 : (D / 2) ^ (κ + 1) ≤ ‖1 - z ^ k‖ ^ (κ + 1) := pow_le_pow_left₀ (by positivity) h2 _
    calc ‖z ^ k‖ / ‖1 - z ^ k‖ ^ (κ + 1) ≤ 2 / (D / 2) ^ (κ + 1) :=
          div_le_div₀ (by norm_num) h1 (by positivity) h3
      _ = 2 ^ (κ + 2) / D ^ (κ + 1) := by
          rw [div_pow]; field_simp; ring
  have hcau := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hδ0 (hd.diffContOnCl_ball hsub) hC
  refine hcau.trans (le_of_eq ?_)
  rw [hδ, div_pow, pow_add D]
  field_simp
  ring

end

end HT.W

#print axioms HT.W.norm_Gd_le
#print axioms HT.W.ev_iterate_tser
#print axioms HT.W.continuousAt_Gd
