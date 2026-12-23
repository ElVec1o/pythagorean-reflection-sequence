import HTW1
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# HTW5: values of power series with polynomially bounded coefficients in the open unit disc

`PB g`: the coefficients of `g` are bounded by a polynomial in the index.  `ev q g = ∑ gₙ qⁿ`.
On `PB` series and `‖q‖ < 1`, `ev q` is additive and multiplicative, sends polynomials to their values, and the formal
derivative to the complex derivative (`hasDerivAt_ev`).  Consequences: `ev_evalD` (a differential polynomial in `f`
evaluates to the same polynomial in the functions `q ↦ ev q (f^(j))`) and `eq_zero_of_ev` (uniqueness).
-/

namespace HT.W

open PowerSeries Filter Topology Metric

noncomputable section

/-- Polynomially bounded coefficients. -/
def PB (g : PowerSeries ℂ) : Prop :=
  ∃ (C : ℝ) (p : ℕ), ∀ n, ‖coeff n g‖ ≤ C * ((n : ℝ) + 1) ^ p

/-- The value `∑ gₙ qⁿ`. -/
def ev (q : ℂ) (g : PowerSeries ℂ) : ℂ := ∑' n, coeff n g * q ^ n

theorem summable_poly_geom (p : ℕ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    Summable fun n : ℕ => ((n : ℝ) + 1) ^ p * r ^ n := by
  have hr : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg h0]
  have s1 := summable_pow_mul_geometric_of_norm_lt_one p hr
  have s2 := summable_geometric_of_lt_one h0 h1
  refine ((s1.add s2).mul_left (2 ^ p)).of_nonneg_of_le (fun n => by positivity) fun n => ?_
  have key : ((n : ℝ) + 1) ^ p ≤ 2 ^ p * ((n : ℝ) ^ p + 1) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h2 : (1 : ℝ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
      have h3 : (0 : ℝ) ≤ ((0 : ℕ) : ℝ) ^ p := by positivity
      simp only [Nat.cast_zero, zero_add, one_pow] at h3 ⊢
      nlinarith
    · have h1 : (n : ℝ) + 1 ≤ 2 * n := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      calc ((n : ℝ) + 1) ^ p ≤ (2 * n) ^ p := pow_le_pow_left₀ (by positivity) h1 p
        _ = 2 ^ p * (n : ℝ) ^ p := mul_pow _ _ _
        _ ≤ 2 ^ p * ((n : ℝ) ^ p + 1) := by gcongr; linarith
  calc ((n : ℝ) + 1) ^ p * r ^ n ≤ 2 ^ p * ((n : ℝ) ^ p + 1) * r ^ n := by gcongr
    _ = 2 ^ p * ((n : ℝ) ^ p * r ^ n + r ^ n) := by ring

theorem PB.summable_norm {g : PowerSeries ℂ} (hg : PB g) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n => ‖coeff n g * q ^ n‖ := by
  obtain ⟨C, p, h⟩ := hg
  refine ((summable_poly_geom p (norm_nonneg q) hq).mul_left C).of_nonneg_of_le
    (fun _ => norm_nonneg _) fun n => ?_
  rw [norm_mul, norm_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h n) (by positivity)

theorem PB.summable {g : PowerSeries ℂ} (hg : PB g) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n => coeff n g * q ^ n := (hg.summable_norm hq).of_norm

theorem PB.const_nonneg {g : PowerSeries ℂ} {C : ℝ} {p : ℕ}
    (h : ∀ n, ‖coeff n g‖ ≤ C * ((n : ℝ) + 1) ^ p) : 0 ≤ C := by
  have := (norm_nonneg _).trans (h 0)
  simpa using this

theorem PB.add {g g' : PowerSeries ℂ} (hg : PB g) (hg' : PB g') : PB (g + g') := by
  obtain ⟨C, p, h⟩ := hg
  obtain ⟨C', p', h'⟩ := hg'
  have hC := PB.const_nonneg h
  have hC' := PB.const_nonneg h'
  refine ⟨C + C', max p p', fun n => ?_⟩
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have e1 : ((n : ℝ) + 1) ^ p ≤ ((n : ℝ) + 1) ^ max p p' := pow_le_pow_right₀ h1 (le_max_left _ _)
  have e2 : ((n : ℝ) + 1) ^ p' ≤ ((n : ℝ) + 1) ^ max p p' := pow_le_pow_right₀ h1 (le_max_right _ _)
  rw [map_add]
  calc ‖coeff n g + coeff n g'‖ ≤ ‖coeff n g‖ + ‖coeff n g'‖ := norm_add_le _ _
    _ ≤ C * ((n : ℝ) + 1) ^ p + C' * ((n : ℝ) + 1) ^ p' := add_le_add (h n) (h' n)
    _ ≤ C * ((n : ℝ) + 1) ^ max p p' + C' * ((n : ℝ) + 1) ^ max p p' := by gcongr
    _ = (C + C') * ((n : ℝ) + 1) ^ max p p' := by ring

theorem PB.mul {g g' : PowerSeries ℂ} (hg : PB g) (hg' : PB g') : PB (g * g') := by
  obtain ⟨C, p, h⟩ := hg
  obtain ⟨C', p', h'⟩ := hg'
  have hC := PB.const_nonneg h
  have hC' := PB.const_nonneg h'
  refine ⟨C * C', p + p' + 1, fun n => ?_⟩
  rw [coeff_mul]
  have hb : ∀ kl ∈ Finset.antidiagonal n, ‖coeff kl.1 g * coeff kl.2 g'‖ ≤
      C * ((n : ℝ) + 1) ^ p * (C' * ((n : ℝ) + 1) ^ p') := by
    intro kl hkl
    have hs := Finset.mem_antidiagonal.1 hkl
    have h1 : (kl.1 : ℝ) ≤ n := by exact_mod_cast (by omega : kl.1 ≤ n)
    have h2 : (kl.2 : ℝ) ≤ n := by exact_mod_cast (by omega : kl.2 ≤ n)
    rw [norm_mul]
    refine mul_le_mul ((h kl.1).trans ?_) ((h' kl.2).trans ?_) (norm_nonneg _) (by positivity)
    · gcongr
    · gcongr
  calc ‖∑ kl ∈ Finset.antidiagonal n, coeff kl.1 g * coeff kl.2 g'‖
      ≤ ∑ kl ∈ Finset.antidiagonal n, ‖coeff kl.1 g * coeff kl.2 g'‖ := norm_sum_le _ _
    _ ≤ ∑ _kl ∈ Finset.antidiagonal n, C * ((n : ℝ) + 1) ^ p * (C' * ((n : ℝ) + 1) ^ p') :=
        Finset.sum_le_sum hb
    _ = C * C' * ((n : ℝ) + 1) ^ (p + p' + 1) := by
        rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
        push_cast
        ring

theorem PB.coe (P : Polynomial ℂ) : PB (P : PowerSeries ℂ) := by
  refine ⟨∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖, 0, fun n => ?_⟩
  rw [Polynomial.coeff_coe, pow_zero, mul_one]
  by_cases hn : n ∈ Finset.range (P.natDegree + 1)
  · exact Finset.single_le_sum (f := fun i => ‖P.coeff i‖) (fun _ _ => norm_nonneg _) hn
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hn), norm_zero]
    exact Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem PB.deriv {g : PowerSeries ℂ} (hg : PB g) : PB (PowerSeries.derivative ℂ g) := by
  obtain ⟨C, p, h⟩ := hg
  have hC := PB.const_nonneg h
  refine ⟨C * 2 ^ p, p + 1, fun n => ?_⟩
  rw [coeff_derivative, norm_mul]
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have e1 : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
    rw [show ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
    push_cast; ring
  have e2 : (((n + 1 : ℕ) : ℝ) + 1) ^ p ≤ (2 * ((n : ℝ) + 1)) ^ p :=
    pow_le_pow_left₀ (by positivity) (by push_cast; linarith) p
  rw [e1]
  calc ‖coeff (n + 1) g‖ * ((n : ℝ) + 1) ≤ C * (((n + 1 : ℕ) : ℝ) + 1) ^ p * ((n : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right (h (n + 1)) (by positivity)
    _ ≤ C * (2 * ((n : ℝ) + 1)) ^ p * ((n : ℝ) + 1) := by gcongr
    _ = C * 2 ^ p * ((n : ℝ) + 1) ^ (p + 1) := by rw [mul_pow]; ring

theorem PB.iterate {g : PowerSeries ℂ} (hg : PB g) (j : ℕ) :
    PB ((PowerSeries.derivative ℂ)^[j] g) := by
  induction j with
  | zero => exact hg
  | succ j ih => rw [Function.iterate_succ_apply']; exact ih.deriv

theorem coeff_iterate_deriv (g : PowerSeries ℂ) (j n : ℕ) :
    coeff n ((PowerSeries.derivative ℂ)^[j] g) = coeff (n + j) g * ((n + j).descFactorial j : ℂ) := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', coeff_derivative, ih, Nat.descFactorial_succ]
    have : n + 1 + j = n + (j + 1) := by ring
    rw [this]
    have h2 : n + (j + 1) - j = n + 1 := by omega
    rw [h2]
    push_cast
    ring

/-! ### `ev` on `PB` series -/

theorem ev_zero_arg (g : PowerSeries ℂ) : ev 0 g = coeff 0 g := by
  unfold ev
  rw [tsum_eq_single 0 (fun n hn => by simp [hn])]
  simp

theorem ev_add {g g' : PowerSeries ℂ} (hg : PB g) (hg' : PB g') {q : ℂ} (hq : ‖q‖ < 1) :
    ev q (g + g') = ev q g + ev q g' := by
  unfold ev
  rw [← (hg.summable hq).tsum_add (hg'.summable hq)]
  exact tsum_congr fun n => by rw [map_add, add_mul]

theorem ev_mul {g g' : PowerSeries ℂ} (hg : PB g) (hg' : PB g') {q : ℂ} (hq : ‖q‖ < 1) :
    ev q (g * g') = ev q g * ev q g' := by
  unfold ev
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hg.summable_norm hq)
    (hg'.summable_norm hq)]
  refine tsum_congr fun n => ?_
  rw [coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hkl => ?_
  rw [← Finset.mem_antidiagonal.1 hkl, pow_add]
  ring

theorem ev_coe (P : Polynomial ℂ) (q : ℂ) : ev q (P : PowerSeries ℂ) = P.eval q := by
  unfold ev
  rw [tsum_eq_sum (s := Finset.range (P.natDegree + 1)), Polynomial.eval_eq_sum_range]
  · exact Finset.sum_congr rfl fun n _ => by rw [Polynomial.coeff_coe]
  · intro n hn
    rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hn), zero_mul]

theorem hasDerivAt_ev {g : PowerSeries ℂ} (hg : PB g) {q : ℂ} (hq : ‖q‖ < 1) :
    HasDerivAt (fun z => ev z g) (ev q (PowerSeries.derivative ℂ g)) q := by
  set r : ℝ := (1 + ‖q‖) / 2 with hr
  have hr1 : r < 1 := by rw [hr]; linarith
  have hr0 : 0 ≤ r := by rw [hr]; have := norm_nonneg q; linarith
  have hqr : q ∈ ball (0 : ℂ) r := by rw [mem_ball_zero_iff, hr]; linarith
  have hu : Summable fun n => ‖coeff n g‖ * r ^ n := by
    have := hg.summable_norm (q := (r : ℂ)) (by rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0])
    simpa [norm_mul, norm_pow, abs_of_nonneg hr0] using this
  have hF : ∀ n : ℕ, DifferentiableOn ℂ (fun z : ℂ => coeff n g * z ^ n) (ball 0 r) := fun n =>
    ((differentiable_pow n).const_mul _).differentiableOn
  have hle : ∀ (n : ℕ) (w : ℂ), w ∈ ball (0 : ℂ) r → ‖coeff n g * w ^ n‖ ≤ ‖coeff n g‖ * r ^ n := by
    intro n w hw
    rw [norm_mul, norm_pow]
    have : ‖w‖ ≤ r := (mem_ball_zero_iff.1 hw).le
    gcongr
  have hd := Complex.differentiableOn_tsum_of_summable_norm hu hF isOpen_ball hle
  have hs := Complex.hasSum_deriv_of_summable_norm hu hF isOpen_ball hle hqr
  have hda : HasDerivAt (fun z => ev z g) (deriv (fun w : ℂ => ∑' n, coeff n g * w ^ n) q) q :=
    (hd.differentiableAt (isOpen_ball.mem_nhds hqr)).hasDerivAt
  have hval : deriv (fun w : ℂ => ∑' n, coeff n g * w ^ n) q = ev q (PowerSeries.derivative ℂ g) := by
    have h1 : ∀ n : ℕ, deriv (fun z : ℂ => coeff n g * z ^ n) q = coeff n g * (n * q ^ (n - 1)) := by
      intro n
      rw [deriv_const_mul _ (differentiableAt_pow n), deriv_pow_field]
    simp only [h1] at hs
    have h2 := (hasSum_nat_add_iff' 1).2 hs
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, mul_zero, sub_zero,
      Nat.add_sub_cancel] at h2
    rw [← h2.tsum_eq]
    unfold ev
    refine tsum_congr fun n => ?_
    rw [coeff_derivative]
    push_cast
    ring
  rw [← hval]
  exact hda

theorem differentiableOn_ev {g : PowerSeries ℂ} (hg : PB g) :
    DifferentiableOn ℂ (fun z => ev z g) (ball 0 1) := fun q hq =>
  (hasDerivAt_ev hg (mem_ball_zero_iff.1 hq)).differentiableAt.differentiableWithinAt

theorem iteratedDeriv_ev {g : PowerSeries ℂ} (hg : PB g) (j : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    iteratedDeriv j (fun z => ev z g) q = ev q ((PowerSeries.derivative ℂ)^[j] g) := by
  induction j generalizing g with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply, ← ih hg.deriv]
    refine Filter.EventuallyEq.iteratedDeriv_eq j ?_
    have : ∀ᶠ z in 𝓝 q, ‖z‖ < 1 := (continuous_norm.tendsto q).eventually (gt_mem_nhds hq)
    filter_upwards [this] with z hz
    exact (hasDerivAt_ev hg hz).deriv

/-- A `PB` series whose sum vanishes in the unit disc is zero. -/
theorem eq_zero_of_ev {g : PowerSeries ℂ} (hg : PB g) (h : ∀ q : ℂ, ‖q‖ < 1 → ev q g = 0) : g = 0 := by
  have key : ∀ (n : ℕ) (g : PowerSeries ℂ), PB g → (∀ q : ℂ, ‖q‖ < 1 → ev q g = 0) → coeff n g = 0 := by
    intro n
    induction n with
    | zero =>
      intro g _ h
      rw [← ev_zero_arg]
      exact h 0 (by simp)
    | succ n ih =>
      intro g hg h
      have hd : ∀ q : ℂ, ‖q‖ < 1 → ev q (PowerSeries.derivative ℂ g) = 0 := by
        intro q hq
        have h1 := hasDerivAt_ev hg hq
        have h2 : (fun z => ev z g) =ᶠ[𝓝 q] fun _ => (0 : ℂ) := by
          have : ∀ᶠ z in 𝓝 q, ‖z‖ < 1 := (continuous_norm.tendsto q).eventually (gt_mem_nhds hq)
          filter_upwards [this] with z hz
          exact h z hz
        exact (h1.congr_of_eventuallyEq h2.symm).unique (hasDerivAt_const q (0 : ℂ))
      have h3 := ih _ hg.deriv hd
      rw [coeff_derivative] at h3
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact h4
      · exact absurd h4 (Nat.cast_add_one_ne_zero n)
  ext n
  rw [key n g hg h, map_zero]

/-! ### Differential polynomials -/

theorem PB.evalD {f : PowerSeries ℂ} (hf : PB f) (P : MvPolynomial ℕ (Polynomial ℂ)) :
    PB (evalD f P) := by
  unfold HT.W.evalD
  induction P using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.eval₂_C]; exact PB.coe a
  | add p q hp hq => rw [MvPolynomial.eval₂_add]; exact hp.add hq
  | mul_X p n hp => rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]; exact hp.mul (hf.iterate n)

/-- The value of `P(f, f', …)` at `q` is `P` evaluated at `q` and the values of the derivatives. -/
theorem ev_evalD {f : PowerSeries ℂ} (hf : PB f) {q : ℂ} (hq : ‖q‖ < 1)
    (P : MvPolynomial ℕ (Polynomial ℂ)) :
    ev q (evalD f P) = MvPolynomial.eval₂ (Polynomial.evalRingHom q)
      (fun j => ev q ((PowerSeries.derivative ℂ)^[j] f)) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    unfold HT.W.evalD
    rw [MvPolynomial.eval₂_C, MvPolynomial.eval₂_C]
    exact ev_coe a q
  | add p q' hp hq' =>
    have e : evalD f (p + q') = evalD f p + evalD f q' := by
      unfold HT.W.evalD; rw [MvPolynomial.eval₂_add]
    rw [e, ev_add (hf.evalD p) (hf.evalD q') hq, hp, hq', MvPolynomial.eval₂_add]
  | mul_X p n hp =>
    have e : evalD f (p * MvPolynomial.X n) = evalD f p * (PowerSeries.derivative ℂ)^[n] f := by
      unfold HT.W.evalD; rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    rw [e, ev_mul (hf.evalD p) (hf.iterate n) hq, hp, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]

end

end HT.W

#print axioms HT.W.ev_evalD
#print axioms HT.W.eq_zero_of_ev
#print axioms HT.W.iteratedDeriv_ev
