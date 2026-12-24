import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Divisors
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# ZP8a: the Lambert series `G(x) = ∑ d(n) e^{-2πnx}`

* `card_divisors_le`: `d(n) ≤ 2 ⌊√n⌋`, hence `d(n) ≤ l n + 1/l` for every `l > 0`.
* `Gfun_differentiableOn`: `G` is holomorphic on `{Re x > 0}`.
* `norm_Gfun_le`: `‖G x‖ ≤ 3 / (a √a)` with `a = 2π Re x`.
-/

namespace HT.R.ZP8

open Complex Real Filter Topology Set

noncomputable section

theorem card_divisors_le (n : ℕ) : n.divisors.card ≤ 2 * Nat.sqrt n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  classical
  have hST := Finset.card_filter_add_card_filter_not (s := n.divisors) (fun d => d * d ≤ n)
  set S := n.divisors.filter (fun d => d * d ≤ n)
  set T := n.divisors.filter (fun d => ¬ d * d ≤ n)
  have hS : S.card ≤ Nat.sqrt n := by
    calc S.card ≤ (Finset.Icc 1 (Nat.sqrt n)).card := by
          apply Finset.card_le_card
          intro d hd
          rw [Finset.mem_filter, Nat.mem_divisors] at hd
          rw [Finset.mem_Icc]
          exact ⟨Nat.pos_of_dvd_of_pos hd.1.1 hn, Nat.le_sqrt.2 hd.2⟩
      _ = Nat.sqrt n := by simp
  have hT : T.card ≤ S.card := by
    apply Finset.card_le_card_of_injOn (fun d => n / d)
    · intro d hd
      simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors, T, S] at hd ⊢
      obtain ⟨⟨⟨e, he⟩, -⟩, h2⟩ := hd
      have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at he; omega)
      subst he
      rw [Nat.mul_div_cancel_left e hd0]
      refine ⟨⟨Dvd.intro_left d rfl, hn.ne'⟩, ?_⟩
      have : e < d := by
        by_contra h; push Not at h; exact h2 (Nat.mul_le_mul_left d h)
      exact Nat.mul_le_mul_right e this.le
    · intro d1 h1 d2 h2 h
      simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors, T] at h1 h2
      have := congrArg (fun m => n / m) h
      simp only at this
      rwa [Nat.div_div_self h1.1.1 h1.1.2, Nat.div_div_self h2.1.1 h2.1.2] at this
  omega

theorem card_divisors_real_le (n : ℕ) {l : ℝ} (hl : 0 < l) :
    (n.divisors.card : ℝ) ≤ l * n + 1 / l := by
  have h1 : (n.divisors.card : ℝ) ≤ 2 * (Nat.sqrt n : ℝ) := by exact_mod_cast card_divisors_le n
  have h2 : ((Nat.sqrt n : ℕ) : ℝ) * (Nat.sqrt n : ℕ) ≤ n := by exact_mod_cast Nat.sqrt_le n
  have hp : (0 : ℝ) ≤ (Nat.sqrt n : ℕ) := Nat.cast_nonneg _
  have hX : 0 < l * n + 1 / l := by positivity
  have hll : l * (1 / l) = 1 := by field_simp
  have hsq : 4 * ((Nat.sqrt n : ℕ) : ℝ) ^ 2 ≤ (l * n + 1 / l) ^ 2 := by
    nlinarith [sq_nonneg (l * n - 1 / l)]
  have : 2 * ((Nat.sqrt n : ℕ) : ℝ) ≤ l * n + 1 / l := by nlinarith
  linarith

/-- One term of `G`. -/
def Gterm (n : ℕ) (x : ℂ) : ℂ := (n.divisors.card : ℂ) * cexp (((-2 * π * n : ℝ) : ℂ) * x)

/-- `G(x) = ∑ d(n) e^{-2πnx}`. -/
def Gfun (x : ℂ) : ℂ := ∑' n, Gterm n x

theorem norm_Gterm (n : ℕ) (x : ℂ) :
    ‖Gterm n x‖ = (n.divisors.card : ℝ) * (Real.exp (-(2 * π * x.re))) ^ n := by
  rw [Gterm, norm_mul, Complex.norm_natCast, Complex.norm_exp, Complex.re_ofReal_mul,
    ← Real.exp_nat_mul]
  ring_nf

theorem exp_neg_lt_one {a : ℝ} (ha : 0 < a) : Real.exp (-a) < 1 := by
  calc Real.exp (-a) < Real.exp 0 := Real.exp_lt_exp.2 (by linarith)
    _ = 1 := Real.exp_zero

theorem norm_Gterm_le {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) {x : ℂ} (hx : δ ≤ x.re) :
    ‖Gterm n x‖ ≤ (n : ℝ) ^ 1 * (Real.exp (-(2 * π * δ))) ^ n := by
  rw [norm_Gterm, pow_one]
  have h1 : (n.divisors.card : ℝ) ≤ n := by exact_mod_cast Nat.card_divisors_le_self n
  have h2 : (Real.exp (-(2 * π * x.re))) ^ n ≤ (Real.exp (-(2 * π * δ))) ^ n := by
    apply pow_le_pow_left₀ (Real.exp_pos _).le
    rw [Real.exp_le_exp]; nlinarith [Real.pi_pos]
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

theorem summable_geom_delta {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun n : ℕ => (n : ℝ) ^ 1 * (Real.exp (-(2 * π * δ))) ^ n) := by
  apply summable_pow_mul_geometric_of_norm_lt_one 1
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact exp_neg_lt_one (by positivity)

theorem Gterm_differentiable (n : ℕ) : Differentiable ℂ (Gterm n) := by
  intro x
  unfold Gterm
  fun_prop

theorem Gfun_differentiableOn_delta {δ : ℝ} (hδ : 0 < δ) :
    DifferentiableOn ℂ Gfun {x | δ < x.re} := by
  have := differentiableOn_tsum_of_summable_norm (summable_geom_delta hδ)
    (fun n => (Gterm_differentiable n).differentiableOn)
    (isOpen_lt continuous_const Complex.continuous_re)
    (fun n w hw => norm_Gterm_le hδ.le n (le_of_lt hw))
  exact this

theorem Gfun_differentiableAt {x : ℂ} (hx : 0 < x.re) : DifferentiableAt ℂ Gfun x := by
  have h := Gfun_differentiableOn_delta (by linarith : 0 < x.re / 2)
  exact h.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (by show x.re / 2 < x.re; linarith))

theorem Gfun_differentiableOn : DifferentiableOn ℂ Gfun {x | 0 < x.re} :=
  fun _ hx => (Gfun_differentiableAt hx).differentiableWithinAt

theorem summable_norm_Gterm {x : ℂ} (hx : 0 < x.re) : Summable (fun n => ‖Gterm n x‖) :=
  (summable_geom_delta hx).of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => norm_Gterm_le hx.le n le_rfl)

/-- `r/(1-r)² ≤ 2/a²` for `r = e^{-a}`. -/
theorem geom_bound1 {a : ℝ} (ha : 0 < a) :
    Real.exp (-a) / (1 - Real.exp (-a)) ^ 2 ≤ 2 / a ^ 2 := by
  have hE := Real.quadratic_le_exp_of_nonneg ha.le
  rw [Real.exp_neg]
  set E := Real.exp a
  have hE1 : 1 < E := by nlinarith
  have hEpos : 0 < E := by linarith
  have h1 : E⁻¹ / (1 - E⁻¹) ^ 2 = E / (E - 1) ^ 2 := by
    have : E - 1 ≠ 0 := by linarith
    field_simp
  have hE0 : 0 < E - 1 := by linarith
  rw [h1, div_le_div_iff₀ (pow_pos hE0 2) (pow_pos ha 2)]
  nlinarith [mul_pos hE0 ha, mul_pos (mul_pos hE0 ha) ha]

/-- `r/(1-r) ≤ 1/a` for `r = e^{-a}`. -/
theorem geom_bound2 {a : ℝ} (ha : 0 < a) :
    Real.exp (-a) / (1 - Real.exp (-a)) ≤ 1 / a := by
  have hE := Real.add_one_le_exp a
  rw [Real.exp_neg]
  set E := Real.exp a
  have hEpos : 0 < E := by linarith
  have : E⁻¹ / (1 - E⁻¹) = 1 / (E - 1) := by
    field_simp
  rw [this]
  exact one_div_le_one_div_of_le ha (by linarith)

theorem norm_Gfun_le {x : ℂ} (hx : 0 < x.re) :
    ‖Gfun x‖ ≤ 3 / ((2 * π * x.re) * Real.sqrt (2 * π * x.re)) := by
  set a := 2 * π * x.re with ha_def
  have ha : 0 < a := by positivity
  set r := Real.exp (-a)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := exp_neg_lt_one ha
  set l := Real.sqrt a
  have hl : 0 < l := Real.sqrt_pos.2 ha
  have hll : l * l = a := Real.mul_self_sqrt ha.le
  have hs := summable_norm_Gterm hx
  have h0 : ‖Gfun x‖ ≤ ∑' n, ‖Gterm n x‖ := norm_tsum_le_tsum_norm hs
  rw [hs.tsum_eq_zero_add] at h0
  have hz : ‖Gterm 0 x‖ = 0 := by simp [Gterm]
  rw [hz, zero_add] at h0
  -- termwise bound
  have hterm : ∀ n : ℕ, ‖Gterm (n + 1) x‖ ≤ (l * r) * (((n : ℝ) * r ^ n) + r ^ n) + (r / l) * r ^ n := by
    intro n
    rw [norm_Gterm]
    have hd := card_divisors_real_le (n + 1) hl
    push_cast at hd ⊢
    have : r ^ (n + 1) = r * r ^ n := by ring
    rw [this]
    have hrn : 0 ≤ r * r ^ n := by positivity
    calc ((n + 1).divisors.card : ℝ) * (r * r ^ n) ≤ (l * (n + 1) + 1 / l) * (r * r ^ n) :=
          mul_le_mul_of_nonneg_right hd hrn
      _ = _ := by field_simp
  have hA : HasSum (fun n : ℕ => (n : ℝ) * r ^ n) (r / (1 - r) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one (by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1)
  have hB : HasSum (fun n : ℕ => r ^ n) (1 - r)⁻¹ := hasSum_geometric_of_lt_one hr0 hr1
  have hsum : HasSum (fun n : ℕ => (l * r) * (((n : ℝ) * r ^ n) + r ^ n) + (r / l) * r ^ n)
      ((l * r) * (r / (1 - r) ^ 2 + (1 - r)⁻¹) + (r / l) * (1 - r)⁻¹) :=
    ((hA.add hB).mul_left (l * r)).add (hB.mul_left (r / l))
  have hs1 : Summable (fun n : ℕ => ‖Gterm (n + 1) x‖) := (summable_nat_add_iff 1).2 hs
  have h1 := hasSum_le hterm hs1.hasSum hsum
  -- simplify the value
  have h1r : 0 < 1 - r := by linarith
  have hval : (l * r) * (r / (1 - r) ^ 2 + (1 - r)⁻¹) + (r / l) * (1 - r)⁻¹
      = l * (r / (1 - r) ^ 2) + (1 / l) * (r / (1 - r)) := by
    field_simp; ring
  rw [hval] at h1
  have g1 := geom_bound1 ha
  have g2 := geom_bound2 ha
  have hfin : l * (r / (1 - r) ^ 2) + (1 / l) * (r / (1 - r)) ≤ 3 / (a * l) := by
    calc l * (r / (1 - r) ^ 2) + (1 / l) * (r / (1 - r)) ≤ l * (2 / a ^ 2) + (1 / l) * (1 / a) := by
          gcongr
      _ = 3 / (a * l) := by
          field_simp
          rw [← hll]; ring
  linarith

end

end HT.R.ZP8

#print axioms HT.R.ZP8.norm_Gfun_le
#print axioms HT.R.ZP8.Gfun_differentiableOn
