import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# HTW4: the Hardy majorant (replaces the kernel integral of hand write-up Lemmas 7.1, 7.2)

For `Re u > 0` the principal branch `u^(-1/2)` has argument in `(-π/4, π/4)`, so `|u|^(-1/2) ≤ √2 · Re u^(-1/2)`.
With `u = 1 - z^(k+1)` the right side is the real part of a function analytic in the unit disc, whose circle
average is its value at `0`.  Hence no integral has to be computed:

`hardy_majorant`: if `H z ≤ C (1 + ∑ₖ cₖ |1 - z^(k+1)|^(-1/2))` in the disc, with `∑ cₖ < ∞`, then every circle
average of `H` is at most `C (1 + √2 ∑ₖ cₖ)`.

`rpow_tsum_le`: `(∑ xₖ)^s ≤ ∑ xₖ^s` for `0 < s ≤ 1`, `xₖ ≥ 0`.
-/

namespace HT.W

open Filter Topology Metric

noncomputable section

/-- The principal branch of `u^(-1/2)`. -/
def hk (u : ℂ) : ℂ := u ^ ((-(1 / 2) : ℝ) : ℂ)

theorem norm_hk (u : ℂ) : ‖hk u‖ = ‖u‖ ^ (-(1 / 2) : ℝ) := Complex.norm_cpow_real u _

theorem hk_one : hk 1 = 1 := Complex.one_cpow _

theorem kernel_re {u : ℂ} (hu : 0 < u.re) : ‖hk u‖ ≤ √2 * (hk u).re := by
  have hu0 : u ≠ 0 := fun h => by rw [h] at hu; simp at hu
  unfold hk
  rw [Complex.cpow_def_of_ne_zero hu0, Complex.norm_exp, Complex.exp_re]
  have him : (Complex.log u * ((-(1 / 2) : ℝ) : ℂ)).im = -(Complex.arg u / 2) := by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.log_im]
    ring
  rw [him, Real.cos_neg]
  have harg : |Complex.arg u| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hu)
  have hcos : √2 / 2 ≤ Real.cos (Complex.arg u / 2) := by
    rw [← Real.cos_pi_div_four, ← Real.cos_abs (Complex.arg u / 2)]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) ?_
    rw [abs_div, abs_two]
    linarith
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  set E : ℝ := Real.exp (Complex.log u * ((-(1 / 2) : ℝ) : ℂ)).re with hE
  have he : 0 < E := Real.exp_pos _
  calc E = √2 * (E * (√2 / 2)) := by
        have : √2 * (E * (√2 / 2)) = E * (√2 * √2) / 2 := by ring
        rw [this, hs]
        ring
    _ ≤ √2 * (E * Real.cos (Complex.arg u / 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcos he.le) (Real.sqrt_nonneg 2)

theorem rpow_neg_anti {x y t : ℝ} (hx : 0 < x) (hxy : x ≤ y) (ht : 0 ≤ t) : y ^ (-t) ≤ x ^ (-t) := by
  rw [Real.rpow_neg hx.le, Real.rpow_neg (hx.le.trans hxy)]
  exact inv_anti₀ (Real.rpow_pos_of_pos hx t) (Real.rpow_le_rpow hx.le hxy ht)

theorem re_pos_one_sub_pow {z : ℂ} (hz : ‖z‖ < 1) (k : ℕ) : 0 < (1 - z ^ (k + 1)).re := by
  rw [Complex.sub_re, Complex.one_re]
  have h1 : (z ^ (k + 1)).re ≤ ‖z ^ (k + 1)‖ := Complex.re_le_norm _
  have h2 : ‖z ^ (k + 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hz (by omega)
  linarith

theorem one_sub_le_norm {z : ℂ} {ρ : ℝ} (hz : ‖z‖ ≤ ρ) (hρ : ρ ≤ 1) (k : ℕ) :
    1 - ρ ≤ ‖1 - z ^ (k + 1)‖ := by
  have h1 : ‖(1 : ℂ)‖ - ‖z ^ (k + 1)‖ ≤ ‖1 - z ^ (k + 1)‖ := norm_sub_norm_le _ _
  have h2 : ‖z ^ (k + 1)‖ ≤ ‖z‖ := by
    rw [norm_pow]
    exact pow_le_of_le_one (norm_nonneg _) (hz.trans hρ) (by omega)
  rw [norm_one] at h1
  linarith

theorem hardy_majorant {c : ℕ → ℝ} (hc0 : ∀ k, 0 ≤ c k) (hc : Summable c) {H : ℂ → ℝ}
    (hH : ContinuousOn H (ball 0 1)) {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ z : ℂ, ‖z‖ < 1 →
      H z ≤ C * (1 + ∑' k, c k * ‖1 - z ^ (k + 1)‖ ^ (-(1 / 2) : ℝ)))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Real.circleAverage H 0 r ≤ C * (1 + √2 * ∑' k, c k) := by
  set g : ℕ → ℂ → ℂ := fun k z => (c k : ℂ) * hk (1 - z ^ (k + 1)) with hg
  set G : ℂ → ℂ := fun z => 1 + ((√2 : ℝ) : ℂ) * ∑' k, g k z with hG
  have hgn : ∀ k z, ‖g k z‖ = c k * ‖1 - z ^ (k + 1)‖ ^ (-(1 / 2) : ℝ) := by
    intro k z
    simp only [hg]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc0 k), norm_hk]
  have hgb : ∀ {ρ : ℝ}, ρ < 1 → ∀ k z, ‖z‖ ≤ ρ → ‖g k z‖ ≤ c k * (1 - ρ) ^ (-(1 / 2) : ℝ) := by
    intro ρ hρ k z hz
    rw [hgn]
    exact mul_le_mul_of_nonneg_left
      (rpow_neg_anti (by linarith) (one_sub_le_norm hz hρ.le k) (by norm_num)) (hc0 k)
  have hgre : ∀ k z, (g k z).re = c k * (hk (1 - z ^ (k + 1))).re := fun k z => by
    simp only [hg]
    rw [Complex.re_ofReal_mul]
  -- the pointwise bound
  have hpt : ∀ z : ℂ, ‖z‖ < 1 → H z ≤ C * (G z).re := by
    intro z hz
    have hsn : Summable fun k => ‖g k z‖ :=
      (hc.mul_right _).of_nonneg_of_le (fun _ => norm_nonneg _) fun k => hgb hz k z le_rfl
    have hsum : Summable fun k => g k z := hsn.of_norm
    have hsre : Summable fun k => (g k z).re := (Complex.hasSum_re hsum.hasSum).summable
    have hGre : (G z).re = 1 + √2 * ∑' k, (g k z).re := by
      simp only [hG]
      rw [Complex.add_re, Complex.one_re, Complex.re_ofReal_mul, Complex.re_tsum hsum]
    have h1 : ∑' k, c k * ‖1 - z ^ (k + 1)‖ ^ (-(1 / 2) : ℝ) ≤ √2 * ∑' k, (g k z).re := by
      rw [← tsum_mul_left]
      refine (hsn.congr fun k => hgn k z).tsum_le_tsum (fun k => ?_) (hsre.mul_left _)
      rw [hgre, ← norm_hk]
      have := mul_le_mul_of_nonneg_left (kernel_re (re_pos_one_sub_pow hz k)) (hc0 k)
      linarith
    rw [hGre]
    exact (hle z hz).trans (mul_le_mul_of_nonneg_left (by linarith) hC)
  -- analyticity of `G`
  set ρ : ℝ := (1 + r) / 2 with hρdef
  have hρ1 : ρ < 1 := by rw [hρdef]; linarith
  have hrρ : r < ρ := by rw [hρdef]; linarith
  have hdiff : DifferentiableOn ℂ (fun z => ∑' k, g k z) (ball 0 ρ) := by
    refine Complex.differentiableOn_tsum_of_summable_norm (hc.mul_right ((1 - ρ) ^ (-(1 / 2) : ℝ)))
      (fun k z hz => ?_) isOpen_ball fun k z hz => hgb hρ1 k z (mem_ball_zero_iff.1 hz).le
    have hz1 : ‖z‖ < 1 := (mem_ball_zero_iff.1 hz).trans hρ1
    have hd : DifferentiableAt ℂ (fun z : ℂ => 1 - z ^ (k + 1)) z :=
      (differentiableAt_const _).sub (differentiableAt_id.pow _)
    have : DifferentiableAt ℂ (g k) z :=
      (differentiableAt_const _).mul
        (hd.cpow_const (Complex.mem_slitPlane_iff.2 (Or.inl (re_pos_one_sub_pow hz1 k))))
    exact this.differentiableWithinAt
  have hGd : DifferentiableOn ℂ G (ball 0 ρ) :=
    (differentiableOn_const _).add (hdiff.const_mul _)
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 ρ := closedBall_subset_ball hrρ
  have hDC : DiffContOnCl ℂ G (ball 0 |r|) :=
    hGd.diffContOnCl_ball (by rw [abs_of_nonneg hr0]; exact hsub)
  have hmv : Real.circleAverage G 0 r = G 0 := hDC.circleAverage
  have hG0 : (G 0).re = 1 + √2 * ∑' k, c k := by
    have : ∀ k, g k 0 = (c k : ℂ) := fun k => by
      simp only [hg]
      rw [zero_pow (by omega), sub_zero, hk_one, mul_one]
    simp only [hG, this]
    rw [← Complex.ofReal_tsum, Complex.add_re, Complex.one_re, Complex.re_ofReal_mul,
      Complex.ofReal_re]
  have hss : sphere (0 : ℂ) r ⊆ ball 0 ρ := sphere_subset_closedBall.trans hsub
  have hHi : CircleIntegrable H 0 r :=
    (hH.mono (hss.trans (ball_subset_ball hρ1.le))).circleIntegrable hr0
  have hGi : CircleIntegrable G 0 r := (hGd.continuousOn.mono hss).circleIntegrable hr0
  have hLi : CircleIntegrable ((C • Complex.reCLM) ∘ G) 0 r :=
    ((C • Complex.reCLM).continuous.comp_continuousOn (hGd.continuousOn.mono hss)).circleIntegrable hr0
  calc Real.circleAverage H 0 r ≤ Real.circleAverage ((C • Complex.reCLM) ∘ G) 0 r := by
        refine Real.circleAverage_mono hHi hLi fun x hx => ?_
        rw [abs_of_nonneg hr0, mem_sphere_zero_iff_norm] at hx
        have := hpt x (hx.trans_lt hr1)
        simpa using this
    _ = (C • Complex.reCLM) (Real.circleAverage G 0 r) :=
        ContinuousLinearMap.circleAverage_comp_comm _ hGi
    _ = C * (1 + √2 * ∑' k, c k) := by
        rw [hmv, ← hG0]
        simp

theorem rpow_add_le' {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (a + b) ^ s ≤ a ^ s + b ^ s := by
  have := NNReal.rpow_add_le_add_rpow ⟨a, ha⟩ ⟨b, hb⟩ hs0 hs1
  exact_mod_cast this

theorem rpow_sum_le (x : ℕ → ℝ) (hx : ∀ k, 0 ≤ x k) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (n : ℕ) :
    (∑ k ∈ Finset.range n, x k) ^ s ≤ ∑ k ∈ Finset.range n, x k ^ s := by
  induction n with
  | zero => simp [Real.zero_rpow hs0.ne']
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact (rpow_add_le' (Finset.sum_nonneg fun k _ => hx k) (hx n) hs0.le hs1).trans (by linarith)

theorem rpow_tsum_le {x : ℕ → ℝ} (hx : ∀ k, 0 ≤ x k) (hsx : Summable x) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s ≤ 1) (hsxs : Summable fun k => x k ^ s) : (∑' k, x k) ^ s ≤ ∑' k, x k ^ s := by
  have h1 : Tendsto (fun n => (∑ k ∈ Finset.range n, x k) ^ s) atTop (𝓝 ((∑' k, x k) ^ s)) :=
    ((Real.continuous_rpow_const hs0.le).tendsto _).comp hsx.hasSum.tendsto_sum_nat
  refine le_of_tendsto' h1 fun n => (rpow_sum_le x hx hs0 hs1 n).trans ?_
  exact hsxs.sum_le_tsum _ fun k _ => Real.rpow_nonneg (hx k) s

end

end HT.W

#print axioms HT.W.hardy_majorant
#print axioms HT.W.rpow_tsum_le
