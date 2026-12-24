import ZP1_Gvert
import ZP2_LamBound
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# ZP3: polynomial growth of `ζ` on the strip `-1/2 ≤ Re s ≤ 3/2`

* `zetaStrip_bound`: `∃ C, ∀ s, -1/2 ≤ Re s ≤ 3/2 → ‖(s - 1) ζ(s)‖ ≤ C (1 + |Im s|)^2`.
* `zeta_bound_horizontal`: `∃ C, ∀ s, -1/2 ≤ Re s ≤ 2, 1 ≤ |Im s| → ‖ζ(s)‖ ≤ C (1 + |Im s|)^2`
  (the form used for the horizontal edges of the contour shift in ZP5).

Proof: `E = (s-1)ζ(s)` (value 1 at `s = 1`) is entire. On `Re s = 3/2` it is `≤ ζ(3/2)(1+|t|)`;
on `Re s = -1/2` the functional equation and the exact modulus of `Γ(w) cos(πw/2)` on
`Re w = 3/2` (ZP1) give `≤ C(1+|t|)^2`. Inside, `ζ = Λ/Γℝ` with `Λ₀` bounded (ZP2) and
`1/Γ(s/2) = O(e^{π|t|/2})` (ZP1) give `E = O(e^{(1+π/2)|t|})`, far below the
`exp(B e^{c|t|})`, `c < π/2`, allowed by `PhragmenLindelof.vertical_strip`, which is applied to
`E(s)/(s+2)^2`.
-/

namespace HT.R.ZP

open Complex Set Filter Topology

local notation "π" => Real.pi

noncomputable section

/-- `ζ(3/2)` as a real series. -/
def Z32 : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ (3/2 : ℝ)

theorem summable_Z32 : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ (3/2 : ℝ)) := by
  have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_rpow.2 (by norm_num : (1:ℝ) < 3/2))
  simpa [Nat.cast_add] using this

theorem Z32_nonneg : 0 ≤ Z32 := tsum_nonneg fun n => by positivity

theorem norm_zeta_le_Z32 {s : ℂ} (hs : 3/2 ≤ s.re) : ‖riemannZeta s‖ ≤ Z32 := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by linarith)]
  refine tsum_of_norm_bounded summable_Z32.hasSum (fun n => ?_)
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hc : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [hc, norm_div, norm_one, norm_cpow_eq_rpow_re_of_pos hpos]
  apply one_div_le_one_div_of_le (by positivity)
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]) hs

/-- Left edge: `‖ζ(s)‖ ≤ L (1/2 + |Im s|)` on `Re s = -1/2`. -/
def Lc : ℝ := 2 * (2 * π) ^ (-(3/2 : ℝ)) * Real.sqrt (π / 2) * Z32

theorem Lc_nonneg : 0 ≤ Lc := by
  unfold Lc; have := Z32_nonneg; have := Real.pi_pos; positivity

theorem norm_zeta_left {s : ℂ} (hs : s.re = -1/2) :
    ‖riemannZeta s‖ ≤ Lc * (1/2 + |s.im|) := by
  set u : ℝ := -s.im
  set w : ℂ := 3/2 + u * I
  have hsw : s = 1 - w := by
    apply Complex.ext <;> simp [w, u, hs]; norm_num
  have hwre : w.re = 3/2 := by simp [w]
  have hn : ∀ n : ℕ, w ≠ -n := fun n h => by
    have := congrArg re h; rw [hwre] at this; simp at this
    linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have h1 : w ≠ 1 := fun h => by have := congrArg re h; rw [hwre] at this; norm_num at this
  rw [show riemannZeta s = riemannZeta (1 - w) by rw [hsw], riemannZeta_one_sub hn h1]
  have h2pi : (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) := by push_cast; ring
  have hp : (0 : ℝ) < 2 * π := by positivity
  rw [mul_assoc (2 * (2 * (π:ℂ)) ^ (-w)) (Gamma w), norm_mul, norm_mul, norm_mul,
    norm_Gamma_mul_cos u, h2pi, norm_cpow_eq_rpow_re_of_pos hp, Complex.norm_ofNat]
  have hre : (-w).re = -(3/2) := by simp [hwre]
  rw [hre]
  have hz := norm_zeta_le_Z32 (s := w) (by rw [hwre])
  have hu : ‖(1/2 : ℂ) + u * I‖ ≤ 1/2 + |s.im| := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    simp [u]
  have a0 : 0 ≤ (2 * π) ^ (-(3/2 : ℝ)) := by positivity
  have a1 : 0 ≤ Real.sqrt (π / 2) := Real.sqrt_nonneg _
  unfold Lc
  calc 2 * (2 * π) ^ (-(3/2 : ℝ)) * (Real.sqrt (π / 2) * ‖(1/2 : ℂ) + u * I‖) * ‖riemannZeta w‖
      ≤ 2 * (2 * π) ^ (-(3/2 : ℝ)) * (Real.sqrt (π / 2) * (1/2 + |s.im|)) * Z32 := by
        gcongr
    _ = _ := by ring

/-- `E(s) = (s - 1) ζ(s)`, completed by its limit `1` at `s = 1`. -/
def Ez : ℂ → ℂ := by
  classical exact Function.update (fun s => (s - 1) * riemannZeta s) 1 1

theorem Ez_of_ne {s : ℂ} (hs : s ≠ 1) : Ez s = (s - 1) * riemannZeta s := by
  classical
  simp [Ez, Function.update_of_ne hs]

theorem differentiable_Ez : Differentiable ℂ Ez := by
  classical
  rw [← differentiableOn_univ]
  refine (differentiableOn_compl_singleton_and_continuousAt_iff (c := (1 : ℂ))
    Filter.univ_mem).mp ⟨?_, ?_⟩
  · intro z hz
    have hz1 : z ≠ 1 := hz.2
    have hd : DifferentiableAt ℂ (fun s => (s - 1) * riemannZeta s) z :=
      ((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hz1))
    refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_compl_singleton.mem_nhds hz1] with s hs
    exact Ez_of_ne hs
  · have : Ez = Function.update (fun s => (s - 1) * riemannZeta s) 1 1 := by
      unfold Ez; congr
    rw [this, continuousAt_update_same]
    exact riemannZeta_residue_one

/-- A-priori growth: `‖E s‖ ≤ C exp((1 + π/2)|Im s|)` for `|Im s| ≥ 1` in the strip. -/
theorem Ez_apriori : ∃ C : ℝ, ∀ s : ℂ, -1/2 ≤ s.re → s.re ≤ 3/2 → 1 ≤ |s.im| →
    ‖Ez s‖ ≤ C * Real.exp ((1 + π / 2) * |s.im|) := by
  obtain ⟨M, hM⟩ := completedRiemannZeta₀_bounded (-1/2) (3/2)
  obtain ⟨K, hK⟩ := norm_inv_Gamma_le
  refine ⟨2 * (M + 2) * (π * K), fun s h1 h2 ht => ?_⟩
  have him0 : s.im ≠ 0 := fun h => by rw [h] at ht; norm_num at ht
  have hs0 : s ≠ 0 := fun h => him0 (by rw [h]; simp)
  have hs1 : s ≠ 1 := fun h => him0 (by rw [h]; simp)
  rw [Ez_of_ne hs1, riemannZeta_def_of_ne_zero hs0, completedRiemannZeta_eq, Gammaℝ_def,
    div_eq_mul_inv, mul_inv]
  have hMs := hM s h1 h2
  have hns : 1 ≤ ‖s‖ := ht.trans (abs_im_le_norm s)
  have hn1s : 1 ≤ ‖1 - s‖ := ht.trans (by
    have := abs_im_le_norm (1 - s); simpa [abs_neg] using this)
  have hinv1 : ‖1 / s‖ ≤ 1 := by
    rw [norm_div, norm_one]; exact div_le_one_of_le₀ hns (norm_nonneg _)
  have hinv2 : ‖1 / (1 - s)‖ ≤ 1 := by
    rw [norm_div, norm_one]; exact div_le_one_of_le₀ hn1s (norm_nonneg _)
  have hΛ : ‖completedRiemannZeta₀ s - 1 / s - 1 / (1 - s)‖ ≤ M + 2 :=
    (norm_sub_le _ _).trans (by linarith [norm_sub_le (completedRiemannZeta₀ s) (1 / s)])
  have hpi : ‖((π : ℂ) ^ (-s / 2))⁻¹‖ ≤ π := by
    rw [norm_inv, norm_cpow_eq_rpow_re_of_pos Real.pi_pos, ← Real.rpow_neg Real.pi_pos.le]
    have : -(-s / 2).re ≤ 1 := by simp; linarith
    calc π ^ (-(-s / 2).re) ≤ π ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) this
      _ = π := Real.rpow_one _
  have hG : ‖(Gamma (s / 2))⁻¹‖ ≤ K * Real.exp (π / 2 * |s.im|) := by
    have := hK (s / 2) (by simp; linarith) (by simp; linarith) (by simpa using him0)
    have e : |(s / 2).im| = |s.im| / 2 := by simp [abs_div]
    rw [e] at this; convert this using 3; ring
  have hs1n : ‖s - 1‖ ≤ 2 * Real.exp |s.im| := by
    have : ‖s - 1‖ ≤ |(s - 1).re| + |(s - 1).im| := norm_le_abs_re_add_abs_im _
    have h3 : |s.re - 1| ≤ 2 := by rw [abs_le]; constructor <;> linarith
    have h4 := Real.add_one_le_exp |s.im|
    simp at this; linarith
  have hK0 : 0 ≤ K := by
    rcases le_or_gt 0 K with hk | hk
    · exact hk
    · have := mul_neg_of_neg_of_pos hk (Real.exp_pos (π / 2 * |s.im|))
      linarith [(norm_nonneg _).trans hG]
  have hM2 : 0 ≤ M + 2 := (norm_nonneg _).trans hΛ
  rw [norm_mul, norm_mul, norm_mul]
  calc ‖s - 1‖ * (‖completedRiemannZeta₀ s - 1 / s - 1 / (1 - s)‖ *
        (‖((π : ℂ) ^ (-s / 2))⁻¹‖ * ‖(Gamma (s / 2))⁻¹‖))
      ≤ (2 * Real.exp |s.im|) * ((M + 2) * (π * (K * Real.exp (π / 2 * |s.im|)))) := by
        gcongr
    _ = 2 * (M + 2) * (π * K) * (Real.exp |s.im| * Real.exp (π / 2 * |s.im|)) := by ring
    _ = _ := by rw [← Real.exp_add]; ring_nf

theorem norm_add_two_lower {s : ℂ} (hs : -1/2 ≤ s.re) : 1 + |s.im| ≤ 2 * ‖s + 2‖ := by
  have a := abs_re_le_norm (s + 2)
  have b := abs_im_le_norm (s + 2)
  simp only [add_re, add_im, re_ofNat, im_ofNat, add_zero] at a b
  rw [abs_of_pos (by linarith)] at a
  linarith

theorem norm_add_two_upper {s : ℂ} (h1 : -1/2 ≤ s.re) (h2 : s.re ≤ 3/2) :
    ‖s + 2‖ ≤ 4 * (1 + |s.im|) := by
  have a := norm_le_abs_re_add_abs_im (s + 2)
  simp only [add_re, add_im, re_ofNat, im_ofNat, add_zero] at a
  rw [abs_of_pos (by linarith)] at a
  linarith [abs_nonneg s.im]

/-- **Polynomial growth of `ζ` on `-1/2 ≤ Re s ≤ 3/2`.** -/
theorem zetaStrip_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, -1/2 ≤ s.re → s.re ≤ 3/2 →
    ‖(s - 1) * riemannZeta s‖ ≤ C * (1 + |s.im|) ^ 2 := by
  set C1 : ℝ := Z32 + 2 * Lc
  have hC1 : 0 ≤ C1 := by have := Z32_nonneg; have := Lc_nonneg; positivity
  -- edge bounds for `E`
  have hedge : ∀ s : ℂ, (s.re = -1/2 ∨ s.re = 3/2) → ‖Ez s‖ ≤ C1 * (1 + |s.im|) ^ 2 := by
    intro s hs
    have hs1 : s ≠ 1 := fun h => by rw [h] at hs; norm_num at hs
    rw [Ez_of_ne hs1, norm_mul]
    have ht := abs_nonneg s.im
    have hsub : ‖s - 1‖ ≤ |(s - 1).re| + |s.im| := by
      simpa using norm_le_abs_re_add_abs_im (s - 1)
    rcases hs with hs | hs
    · have hz := norm_zeta_left hs
      have hr : |(s - 1).re| = 3/2 := by simp [hs]; norm_num
      rw [hr] at hsub
      have := Lc_nonneg; have := Z32_nonneg
      calc ‖s - 1‖ * ‖riemannZeta s‖ ≤ (3/2 + |s.im|) * (Lc * (1/2 + |s.im|)) :=
            mul_le_mul hsub hz (norm_nonneg _) (by positivity)
        _ ≤ C1 * (1 + |s.im|) ^ 2 := by simp only [C1]; nlinarith [mul_nonneg ht ht]
    · have hz := norm_zeta_le_Z32 (s := s) hs.ge
      have hr : |(s - 1).re| = 1/2 := by simp [hs]; norm_num
      rw [hr] at hsub
      have := Lc_nonneg; have := Z32_nonneg
      calc ‖s - 1‖ * ‖riemannZeta s‖ ≤ (1/2 + |s.im|) * Z32 :=
            mul_le_mul hsub hz (norm_nonneg _) (by positivity)
        _ ≤ C1 * (1 + |s.im|) ^ 2 := by simp only [C1]; nlinarith [mul_nonneg ht ht]
  -- Phragmén–Lindelöf for `f = E / (s+2)^2`
  set f : ℂ → ℂ := fun s => Ez s / (s + 2) ^ 2
  have hfd : DiffContOnCl ℂ f (re ⁻¹' Ioo (-1/2 : ℝ) (3/2)) := by
    apply DifferentiableOn.diffContOnCl
    have hcl : closure (re ⁻¹' Ioo (-1/2 : ℝ) (3/2)) ⊆ re ⁻¹' Icc (-1/2 : ℝ) (3/2) :=
      closure_minimal (fun z hz => Ioo_subset_Icc_self hz) (isClosed_Icc.preimage continuous_re)
    intro z hz
    have hz' := hcl hz
    have hne : (z + 2) ^ 2 ≠ 0 := pow_ne_zero _ (fun h => by
      have := congrArg re h; simp at this; linarith [hz'.1])
    exact ((differentiable_Ez z).div ((differentiableAt_id.add_const 2).pow 2) hne).differentiableWithinAt
  obtain ⟨C0, hC0⟩ := Ez_apriori
  have hB : ∃ c < π / (3/2 - (-1/2 : ℝ)), ∃ B, f =O[comap (_root_.abs ∘ im) atTop ⊓
      𝓟 (re ⁻¹' Ioo (-1/2 : ℝ) (3/2))] fun z ↦ Real.exp (B * Real.exp (c * |z.im|)) := by
    refine ⟨1, by rw [lt_div_iff₀ (by norm_num)]; linarith [Real.pi_gt_three], 1 + π / 2, ?_⟩
    refine Asymptotics.IsBigO.of_bound (|C0|) ?_
    rw [eventually_inf_principal, eventually_comap]
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with b hb z hz hzs
    have ht : 1 ≤ |z.im| := by simpa [← hz] using hb
    have hE := hC0 z hzs.1.le hzs.2.le ht
    have hden : 1 ≤ ‖(z + 2) ^ 2‖ := by
      rw [norm_pow]
      have := norm_add_two_lower (s := z) hzs.1.le
      nlinarith [abs_nonneg z.im]
    simp only [f, norm_div, Real.norm_eq_abs, Real.abs_exp]
    have hx : (1 + π / 2) * |z.im| ≤ (1 + π / 2) * Real.exp (1 * |z.im|) := by
      have := Real.add_one_le_exp |z.im|
      have : 0 ≤ 1 + π / 2 := by positivity
      rw [one_mul]; nlinarith
    calc ‖Ez z‖ / ‖(z + 2) ^ 2‖ ≤ ‖Ez z‖ := div_le_self (norm_nonneg _) hden
      _ ≤ C0 * Real.exp ((1 + π / 2) * |z.im|) := hE
      _ ≤ |C0| * Real.exp ((1 + π / 2) * Real.exp (1 * |z.im|)) :=
          mul_le_mul (le_abs_self _) (Real.exp_le_exp.2 hx) (Real.exp_pos _).le (abs_nonneg _)
  have hfe : ∀ z : ℂ, (z.re = -1/2 ∨ z.re = 3/2) → ‖f z‖ ≤ 4 * C1 := by
    intro z hz
    have hlow := norm_add_two_lower (s := z) (by rcases hz with h | h <;> rw [h] <;> norm_num)
    have hpos : 0 < ‖z + 2‖ := by linarith [abs_nonneg z.im]
    simp only [f, norm_div, norm_pow]
    rw [div_le_iff₀ (by positivity)]
    calc ‖Ez z‖ ≤ C1 * (1 + |z.im|) ^ 2 := hedge z hz
      _ ≤ C1 * (2 * ‖z + 2‖) ^ 2 := by gcongr
      _ = 4 * C1 * ‖z + 2‖ ^ 2 := by ring
  have hPL : ∀ z : ℂ, -1/2 ≤ z.re → z.re ≤ 3/2 → ‖f z‖ ≤ 4 * C1 := fun z h1 h2 =>
    PhragmenLindelof.vertical_strip hfd hB (fun w hw => hfe w (Or.inl hw))
      (fun w hw => hfe w (Or.inr hw)) h1 h2
  refine ⟨64 * C1, by positivity, fun s h1 h2 => ?_⟩
  have hle : ‖Ez s‖ ≤ 4 * C1 * ‖s + 2‖ ^ 2 := by
    have := hPL s h1 h2
    have hpos : 0 < ‖s + 2‖ := by
      have := norm_add_two_lower (s := s) h1; linarith [abs_nonneg s.im]
    simp only [f, norm_div, norm_pow] at this
    rwa [div_le_iff₀ (by positivity)] at this
  have hup := norm_add_two_upper h1 h2
  have hfin : 4 * C1 * ‖s + 2‖ ^ 2 ≤ 64 * C1 * (1 + |s.im|) ^ 2 := by
    have : ‖s + 2‖ ^ 2 ≤ (4 * (1 + |s.im|)) ^ 2 := by gcongr
    nlinarith
  by_cases hs1 : s = 1
  · rw [hs1]; simp only [sub_self, zero_mul, norm_zero]; positivity
  · rw [← Ez_of_ne hs1]; linarith

/-- The form used on horizontal segments of the contour shift (ZP5). -/
theorem zeta_bound_horizontal : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, -1/2 ≤ s.re → s.re ≤ 2 →
    1 ≤ |s.im| → ‖riemannZeta s‖ ≤ C * (1 + |s.im|) ^ 2 := by
  obtain ⟨C, hC, hb⟩ := zetaStrip_bound
  refine ⟨C + Z32, by have := Z32_nonneg; positivity, fun s h1 h2 ht => ?_⟩
  have hsq : 1 ≤ (1 + |s.im|) ^ 2 := by nlinarith [abs_nonneg s.im]
  have hZ := Z32_nonneg
  rcases le_or_gt s.re (3/2) with h | h
  · have hb' := hb s h1 h
    have hn : 1 ≤ ‖s - 1‖ := ht.trans (by simpa using abs_im_le_norm (s - 1))
    rw [norm_mul] at hb'
    have : ‖riemannZeta s‖ ≤ ‖s - 1‖ * ‖riemannZeta s‖ := le_mul_of_one_le_left (norm_nonneg _) hn
    nlinarith
  · have := norm_zeta_le_Z32 (s := s) h.le
    nlinarith

end

end HT.R.ZP

#print axioms HT.R.ZP.differentiable_Ez
#print axioms HT.R.ZP.Ez_apriori
#print axioms HT.R.ZP.zetaStrip_bound
#print axioms HT.R.ZP.zeta_bound_horizontal
