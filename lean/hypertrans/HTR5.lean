import HTR3
import HTR4
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Liouville

/-!
# HTR5: Lemma 2 (propagation of a differential relation across a cusp)

Let `Om` be the open disc of radius `ρ ≤ 1/2` centred at `r + ρ` (`r` real), `Θ` holomorphic on `Om` with all
`qD`-iterates bounded by `C ‖(τ-r)⁻¹‖^K` on `Om` (also below the real axis), and `λ ∈ ℂ`.  If
`P[Θ + λ · cusp κ m r H 1] = 0` on `Om ∩ H`, then `P[Θ + λ · cusp κ m r H c] = 0` on `Om ∩ H` for every `‖c‖ ≤ 1`
(`propagate`).  Here `cusp κ m r H c (τ) = (τ-r)^{-κ} H(c e(-1/(m(τ-r))))`; `c = e(μ/m)` is the shift `z ↦ z + μ`
of the draft, and `c = 0` is allowed.

Proof (separated variables).  Replace `e(-1/(m(τ-r)))` by a free variable `Y` in the jet formula of `HTR4`.  This
gives `Φ(τ, Y)`, a finite sum of products `α(τ) β(Y)` with `α` holomorphic and polynomially bounded on `Om` and `β`
holomorphic on the unit disc (`Sep`).  Its Taylor coefficients in `Y` are holomorphic on all of `Om` and bounded
by `C 2^M ‖(τ-r)⁻¹‖^K` (`Sep.coeffs`).  Since `Φ(τ, e(-1/(m(τ-r)))) = 0` on `Om ∩ H`, all coefficients vanish
(`coeff_vanish`, by induction and `cusp_jensen`).  So `Φ = 0` on `Om × D`, and `Y = c · e(-1/(m(τ-r)))` is allowed.
-/

namespace HT.R

open Complex Filter Topology Metric HT.W Set Real

noncomputable section

/-- The disc `Om r ρ` of radius `ρ` centred at `r + ρ`; `r` lies on its boundary. -/
def Om (r ρ : ℝ) : Set ℂ := ball ((r : ℂ) + ρ) ρ

theorem norm_sub_lt_of_mem_Om {r ρ : ℝ} {τ : ℂ} (hτ : τ ∈ Om r ρ) : ‖τ - r‖ < 2 * ρ := by
  have h : ‖τ - (r + ρ)‖ < ρ := by rw [← dist_eq_norm]; exact hτ
  calc ‖τ - r‖ = ‖(τ - (r + ρ)) + (ρ : ℂ)‖ := by ring_nf
    _ ≤ ‖τ - (r + ρ)‖ + ‖(ρ : ℂ)‖ := norm_add_le _ _
    _ < ρ + ρ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by
          have := dist_nonneg (x := τ) (y := (r : ℂ) + ρ)
          unfold Om at hτ; rw [mem_ball] at hτ; linarith)]
        linarith
    _ = 2 * ρ := by ring

theorem ne_of_mem_Om {r ρ : ℝ} {τ : ℂ} (hτ : τ ∈ Om r ρ) : τ ≠ r := by
  intro h
  have : ‖τ - (r + ρ)‖ < ρ := by rw [← dist_eq_norm]; exact hτ
  rw [h] at this
  simp only [sub_add_cancel_left, norm_neg, Complex.norm_real, Real.norm_eq_abs] at this
  linarith [le_abs_self ρ]

theorem one_le_of_mem_Om {r ρ : ℝ} (hρ1 : ρ ≤ 1 / 2) {τ : ℂ} (hτ : τ ∈ Om r ρ) :
    1 ≤ ‖(τ - r)⁻¹‖ := by
  rw [norm_inv]
  have h1 := norm_sub_lt_of_mem_Om hτ
  have h2 : 0 < ‖τ - r‖ := norm_pos_iff.2 (sub_ne_zero.2 (ne_of_mem_Om hτ))
  rw [le_inv_comm₀ zero_lt_one h2, inv_one]
  linarith

theorem isOpen_Om (r ρ : ℝ) : IsOpen (Om r ρ) := isOpen_ball

/-! ### Separated functions -/

/-- Holomorphic on `Om`, polynomially bounded in `‖(τ-r)⁻¹‖`. -/
def GoodA (r ρ : ℝ) (α : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ α (Om r ρ) ∧ ∃ (C : ℝ) (K : ℕ), ∀ τ ∈ Om r ρ, ‖α τ‖ ≤ C * ‖(τ - r)⁻¹‖ ^ K

/-- Finite sums of products `α(τ) β(Y)`. -/
inductive Sep (r ρ : ℝ) : (ℂ → ℂ → ℂ) → Prop
  | tensor {α β : ℂ → ℂ} : GoodA r ρ α → DifferentiableOn ℂ β (ball 0 1) →
      Sep r ρ fun τ Y => α τ * β Y
  | add {Φ Ψ : ℂ → ℂ → ℂ} : Sep r ρ Φ → Sep r ρ Ψ → Sep r ρ fun τ Y => Φ τ Y + Ψ τ Y

theorem GoodA.mul {r ρ : ℝ} (hρ1 : ρ ≤ 1 / 2) {α α' : ℂ → ℂ} (h : GoodA r ρ α) (h' : GoodA r ρ α') :
    GoodA r ρ fun τ => α τ * α' τ := by
  obtain ⟨hd, C, K, hb⟩ := h
  obtain ⟨hd', C', K', hb'⟩ := h'
  refine ⟨hd.mul hd', max C 0 * max C' 0, K + K', fun τ hτ => ?_⟩
  rw [norm_mul, pow_add]
  have hu := one_le_of_mem_Om hρ1 hτ
  calc ‖α τ‖ * ‖α' τ‖ ≤ (max C 0 * ‖(τ - r)⁻¹‖ ^ K) * (max C' 0 * ‖(τ - r)⁻¹‖ ^ K') := by
        refine mul_le_mul ((hb τ hτ).trans ?_) ((hb' τ hτ).trans ?_) (norm_nonneg _) (by positivity)
        · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ = _ := by ring

theorem GoodA.const (r ρ : ℝ) (c : ℂ) : GoodA r ρ fun _ => c :=
  ⟨differentiableOn_const c, ‖c‖, 0, fun τ _ => by simp⟩

theorem GoodA.of_lau {r ρ : ℝ} (hρ1 : ρ ≤ 1 / 2) {α : ℂ → ℂ} (h : Lau (r : ℂ) α) : GoodA r ρ α := by
  refine ⟨h.diff.mono fun τ hτ => ne_of_mem_Om hτ, ?_⟩
  obtain ⟨C, K, _, hb⟩ := h.bound ((r : ℂ) + ρ) ρ
  exact ⟨C, K, fun τ hτ => hb τ (ball_subset_closedBall hτ) (ne_of_mem_Om hτ) (one_le_of_mem_Om hρ1 hτ)⟩

theorem GoodA.of_entire (r ρ : ℝ) {α : ℂ → ℂ} (h : Differentiable ℂ α) : GoodA r ρ α := by
  refine ⟨h.differentiableOn, ?_⟩
  obtain ⟨M, hM⟩ := (isCompact_closedBall ((r : ℂ) + ρ) ρ).exists_bound_of_continuousOn
    h.continuous.continuousOn
  exact ⟨M, 0, fun τ hτ => by rw [pow_zero, mul_one]; exact hM τ (ball_subset_closedBall hτ)⟩

theorem Sep.mul {r ρ : ℝ} (hρ1 : ρ ≤ 1 / 2) {Φ Ψ : ℂ → ℂ → ℂ} (hΦ : Sep r ρ Φ) (hΨ : Sep r ρ Ψ) :
    Sep r ρ fun τ Y => Φ τ Y * Ψ τ Y := by
  induction hΦ with
  | @tensor α β hα hβ =>
    induction hΨ with
    | @tensor α' β' hα' hβ' =>
      have := Sep.tensor (hα.mul hρ1 hα') (hβ.mul hβ')
      convert this using 2 with τ Y
      funext Y
      simp only [Pi.mul_apply]
      ring
    | add _ _ h1 h2 =>
      have := Sep.add h1 h2
      convert this using 2 with τ
      funext Y
      ring
  | add _ _ h1 h2 =>
    have := Sep.add h1 h2
    convert this using 2 with τ
    funext Y
    ring

theorem Sep.ofA {r ρ : ℝ} {α : ℂ → ℂ} (h : GoodA r ρ α) : Sep r ρ fun τ _ => α τ := by
  have := Sep.tensor h (differentiableOn_const (1 : ℂ))
  simpa using this

theorem Sep.zero (r ρ : ℝ) : Sep r ρ fun _ _ => 0 := by
  have := Sep.ofA (GoodA.const r ρ 0)
  simpa using this

theorem Sep.sum {r ρ : ℝ} {ι : Type*} (s : Finset ι) {Φ : ι → ℂ → ℂ → ℂ}
    (h : ∀ j ∈ s, Sep r ρ (Φ j)) : Sep r ρ fun τ Y => ∑ j ∈ s, Φ j τ Y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Sep.zero r ρ
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact Sep.add (h a (Finset.mem_insert_self a s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Sep.eval₂ {r ρ : ℝ} (hρ1 : ρ ≤ 1 / 2) (P : MvPolynomial ℕ (Polynomial ℂ)) {j : ℕ → ℂ → ℂ → ℂ}
    (hj : ∀ i, Sep r ρ (j i)) :
    Sep r ρ fun τ Y => MvPolynomial.eval₂ (Polynomial.evalRingHom (eT τ)) (fun i => j i τ Y) P := by
  induction P using MvPolynomial.induction_on with
  | C p =>
    simp only [MvPolynomial.eval₂_C, Polynomial.coe_evalRingHom]
    exact Sep.ofA (GoodA.of_entire r ρ (p.differentiable.comp differentiable_eT))
  | add p p' hp hp' =>
    simp only [MvPolynomial.eval₂_add]
    exact Sep.add hp hp'
  | mul_X p n hp =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    exact Sep.mul hρ1 hp (hj n)

/-- Taylor coefficients in `Y` of a separated function. -/
theorem Sep.coeffs {r ρ : ℝ} (hρ1 : ρ ≤ 1 / 2) {Φ : ℂ → ℂ → ℂ} (h : Sep r ρ Φ) :
    ∃ A : ℕ → ℂ → ℂ, (∀ M, DifferentiableOn ℂ (A M) (Om r ρ)) ∧
      (∃ (C : ℝ) (K : ℕ), 0 ≤ C ∧ ∀ M, ∀ τ ∈ Om r ρ, ‖A M τ‖ ≤ C * 2 ^ M * ‖(τ - r)⁻¹‖ ^ K) ∧
      ∀ τ ∈ Om r ρ, ∀ Y ∈ ball (0 : ℂ) 1, HasSum (fun M => A M τ * Y ^ M) (Φ τ Y) := by
  induction h with
  | @tensor α β hα hβ =>
    obtain ⟨hαd, Cα, Kα, hαb⟩ := hα
    have hsph : sphere (0 : ℂ) (1 / 2) ⊆ ball 0 1 :=
      sphere_subset_closedBall.trans (closedBall_subset_ball (by norm_num))
    obtain ⟨Cβ, hCβ⟩ := (isCompact_sphere (0 : ℂ) (1 / 2)).exists_bound_of_continuousOn
      (hβ.continuousOn.mono hsph)
    have hcl : DiffContOnCl ℂ β (ball (0 : ℂ) (1 / 2)) :=
      hβ.diffContOnCl_ball (closedBall_subset_ball (by norm_num))
    refine ⟨fun M τ => α τ * ((M.factorial : ℂ)⁻¹ * iteratedDeriv M β 0),
      fun M => hαd.mul (differentiableOn_const _), ⟨max Cα 0 * max Cβ 0, Kα, by positivity,
        fun M τ hτ => ?_⟩, fun τ _ Y hY => ?_⟩
    · have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le M (by norm_num : (0 : ℝ) < 1 / 2)
        hcl fun z hz => hCβ z hz
      have hf : (0 : ℝ) < M.factorial := Nat.cast_pos.2 (Nat.factorial_pos M)
      have h2 : ‖(M.factorial : ℂ)⁻¹ * iteratedDeriv M β 0‖ ≤ max Cβ 0 * 2 ^ M := by
        rw [norm_mul, norm_inv, Complex.norm_natCast]
        calc (M.factorial : ℝ)⁻¹ * ‖iteratedDeriv M β 0‖
            ≤ (M.factorial : ℝ)⁻¹ * (M.factorial * Cβ / (1 / 2) ^ M) :=
              mul_le_mul_of_nonneg_left hc (by positivity)
          _ = Cβ * 2 ^ M := by field_simp; rw [mul_assoc, ← mul_pow]; norm_num
          _ ≤ max Cβ 0 * 2 ^ M := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      rw [norm_mul]
      calc ‖α τ‖ * ‖(M.factorial : ℂ)⁻¹ * iteratedDeriv M β 0‖
          ≤ (max Cα 0 * ‖(τ - r)⁻¹‖ ^ Kα) * (max Cβ 0 * 2 ^ M) :=
            mul_le_mul ((hαb τ hτ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
              h2 (norm_nonneg _) (by positivity)
        _ = _ := by ring
    · have ht := (Complex.hasSum_taylorSeries_on_ball hβ hY).mul_left (α τ)
      convert ht using 1
      funext M
      simp only [sub_zero, smul_eq_mul]
      ring
  | add _ _ h1 h2 =>
    obtain ⟨A1, hd1, ⟨C1, K1, hC1, hb1⟩, hs1⟩ := h1
    obtain ⟨A2, hd2, ⟨C2, K2, hC2, hb2⟩, hs2⟩ := h2
    refine ⟨fun M τ => A1 M τ + A2 M τ, fun M => (hd1 M).add (hd2 M),
      ⟨C1 + C2, K1 + K2, by positivity, fun M τ hτ => ?_⟩,
      fun τ hτ Y hY => ?_⟩
    · have hu := one_le_of_mem_Om hρ1 hτ
      have e1 : ‖(τ - r)⁻¹‖ ^ K1 ≤ ‖(τ - r)⁻¹‖ ^ (K1 + K2) := pow_le_pow_right₀ hu (by omega)
      have e2 : ‖(τ - r)⁻¹‖ ^ K2 ≤ ‖(τ - r)⁻¹‖ ^ (K1 + K2) := pow_le_pow_right₀ hu (by omega)
      calc _ ≤ _ := norm_add_le _ _
        _ ≤ C1 * 2 ^ M * ‖(τ - r)⁻¹‖ ^ K1 + C2 * 2 ^ M * ‖(τ - r)⁻¹‖ ^ K2 :=
            add_le_add (hb1 M τ hτ) (hb2 M τ hτ)
        _ ≤ C1 * 2 ^ M * ‖(τ - r)⁻¹‖ ^ (K1 + K2) + C2 * 2 ^ M * ‖(τ - r)⁻¹‖ ^ (K1 + K2) := by
            gcongr
        _ = _ := by ring
    · have := (hs1 τ hτ Y hY).add (hs2 τ hτ Y hY)
      convert this using 1
      funext M
      ring

/-! ### Vanishing of the coefficients -/

theorem coeff_vanish {m : ℕ} (hm : m ≠ 0) {r ρ : ℝ} (hρ : 0 < ρ) {A : ℕ → ℂ → ℂ}
    (hd : ∀ M, DifferentiableOn ℂ (A M) (Om r ρ)) {C : ℝ} {K : ℕ} (hC : 0 ≤ C)
    (hb : ∀ M, ∀ τ ∈ Om r ρ, ‖A M τ‖ ≤ C * 2 ^ M * ‖(τ - r)⁻¹‖ ^ K)
    (hs : ∀ τ ∈ Om r ρ, 0 < τ.im → HasSum (fun M => A M τ * cE m r τ ^ M) 0) :
    ∀ M, ∀ τ ∈ Om r ρ, A M τ = 0 := by
  have hmr : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm)
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
  -- a bound on the upper part of `Om`
  have hup : ∀ τ ∈ Om r ρ, 0 < τ.im → ‖cE m r τ‖ ≤ 1 / 4 →
      ‖A M τ‖ ≤ C * 2 ^ (M + 2) * ‖(τ - r)⁻¹‖ ^ K * ‖cE m r τ‖ := by
    intro τ hτ hτi hE
    set E := cE m r τ with hEdef
    have hE0 : E ≠ 0 := eT_ne_zero _
    have h1 := hs τ hτ hτi
    have h2 : HasSum (fun l => A (l + M) τ * E ^ (l + M)) 0 := by
      have := (hasSum_nat_add_iff' M).2 h1
      rwa [Finset.sum_eq_zero fun i hi => by rw [ih i (Finset.mem_range.1 hi) τ hτ, zero_mul],
        sub_zero] at this
    have h3 : HasSum (fun l => A (l + M) τ * E ^ l) 0 := by
      have := h2.div_const (E ^ M)
      rw [zero_div] at this
      convert this using 1
      funext l
      rw [pow_add]
      field_simp
    have h4 : HasSum (fun l => A (l + 1 + M) τ * E ^ (l + 1)) (-(A M τ)) := by
      have := (hasSum_nat_add_iff' 1).2 h3
      simpa using this
    have hEn : 0 ≤ ‖E‖ := norm_nonneg _
    have hg : HasSum (fun l : ℕ => C * 2 ^ (M + 1) * ‖(τ - r)⁻¹‖ ^ K * ‖E‖ * (2 * ‖E‖) ^ l)
        (C * 2 ^ (M + 1) * ‖(τ - r)⁻¹‖ ^ K * ‖E‖ * (1 - 2 * ‖E‖)⁻¹) :=
      (hasSum_geometric_of_lt_one (by positivity) (by linarith)).mul_left _
    have h5 := h4.norm_le_of_bounded hg fun l => by
      rw [norm_mul, norm_pow]
      calc ‖A (l + 1 + M) τ‖ * ‖E‖ ^ (l + 1)
          ≤ C * 2 ^ (l + 1 + M) * ‖(τ - r)⁻¹‖ ^ K * ‖E‖ ^ (l + 1) :=
            mul_le_mul_of_nonneg_right (hb _ τ hτ) (by positivity)
        _ = C * 2 ^ (M + 1) * ‖(τ - r)⁻¹‖ ^ K * ‖E‖ * (2 * ‖E‖) ^ l := by ring
    rw [norm_neg] at h5
    have h6 : (1 - 2 * ‖E‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    calc ‖A M τ‖ ≤ C * 2 ^ (M + 1) * ‖(τ - r)⁻¹‖ ^ K * ‖E‖ * (1 - 2 * ‖E‖)⁻¹ := h5
      _ ≤ C * 2 ^ (M + 1) * ‖(τ - r)⁻¹‖ ^ K * ‖E‖ * 2 := by gcongr
      _ = C * 2 ^ (M + 2) * ‖(τ - r)⁻¹‖ ^ K * ‖E‖ := by ring
  -- the auxiliary function
  set B : ℂ → ℂ := fun τ => A M τ * cexp (π * I * (τ - r)⁻¹ / m) with hB
  have hBd : DifferentiableOn ℂ B (Om r ρ) := by
    refine (hd M).mul (DifferentiableOn.cexp ?_)
    refine ((DifferentiableOn.inv ((differentiable_id.sub_const _).differentiableOn)
      fun τ hτ => sub_ne_zero.2 (ne_of_mem_Om hτ)).const_mul (π * I)).div_const _
  have hBb : ∀ τ ∈ Om r ρ, ‖B τ‖ ≤ (4 * C * 2 ^ M) * ‖(τ - r)⁻¹‖ ^ K *
      Real.exp (-(π / m * |((τ - r)⁻¹).im|)) := by
    intro τ hτ
    set v := ((τ - r)⁻¹).im with hv
    set a := π / m * v with ha
    have hF : ‖cexp (π * I * (τ - r)⁻¹ / m)‖ = Real.exp (-a) := by
      rw [Complex.norm_exp]
      congr 1
      have : π * I * (τ - r)⁻¹ / m = ((π / m : ℝ) : ℂ) * (I * (τ - r)⁻¹) := by
        push_cast; ring
      rw [this, Complex.re_ofReal_mul, Complex.mul_re, Complex.I_re, Complex.I_im, ha, hv]
      ring
    have hEn : ‖cE m r τ‖ = Real.exp (2 * a) := by
      unfold cE
      rw [norm_eT]
      congr 1
      have hσr : (τ : ℂ) - r ≠ 0 := sub_ne_zero.2 (ne_of_mem_Om hτ)
      have : -1 / ((m : ℂ) * (τ - r)) = ((-(1 / (m : ℝ))) : ℝ) * (τ - r)⁻¹ := by
        have hmc : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm
        push_cast
        field_simp
      rw [this, Complex.im_ofReal_mul, ha, hv]
      field_simp
    have hπm : 0 < π / m := div_pos Real.pi_pos hmr
    have habs : π / m * |v| = |a| := by rw [ha, abs_mul, abs_of_pos hπm]
    rw [habs]
    have hAb := hb M τ hτ
    have hX : 0 ≤ C * 2 ^ M * ‖(τ - r)⁻¹‖ ^ K := by positivity
    rw [hB, norm_mul, hF]
    rcases le_or_gt 0 a with ha0 | ha0
    · rw [abs_of_nonneg ha0]
      calc ‖A M τ‖ * Real.exp (-a) ≤ C * 2 ^ M * ‖(τ - r)⁻¹‖ ^ K * Real.exp (-a) :=
            mul_le_mul_of_nonneg_right hAb (Real.exp_pos _).le
        _ ≤ 4 * C * 2 ^ M * ‖(τ - r)⁻¹‖ ^ K * Real.exp (-a) := by
            have := Real.exp_pos (-a); nlinarith
    · rw [abs_of_neg ha0, neg_neg]
      have hτi : 0 < τ.im := by
        have hns : 0 < Complex.normSq (τ - r) :=
          Complex.normSq_pos.2 (sub_ne_zero.2 (ne_of_mem_Om hτ))
        have hv' : v = -τ.im / Complex.normSq (τ - r) := by
          rw [hv, Complex.inv_im]; simp
        have : v < 0 := by
          by_contra h; push Not at h
          have : 0 ≤ a := mul_nonneg hπm.le h
          linarith
        rw [hv'] at this
        by_contra h; push Not at h
        have : 0 ≤ -τ.im / Complex.normSq (τ - r) := div_nonneg (by linarith) hns.le
        linarith
      have hexp : Real.exp (-a) * Real.exp a = 1 := by rw [← Real.exp_add]; simp
      rcases le_or_gt (‖cE m r τ‖) (1 / 4) with hE | hE
      · have h1 := hup τ hτ hτi hE
        rw [hEn] at h1
        have e2 : Real.exp (2 * a) * Real.exp (-a) = Real.exp a := by
          rw [← Real.exp_add]; ring_nf
        calc ‖A M τ‖ * Real.exp (-a)
            ≤ C * 2 ^ (M + 2) * ‖(τ - r)⁻¹‖ ^ K * Real.exp (2 * a) * Real.exp (-a) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ = 4 * C * 2 ^ M * ‖(τ - r)⁻¹‖ ^ K * Real.exp a := by
              rw [mul_assoc _ (Real.exp (2 * a)), e2]; ring
      · rw [hEn] at hE
        have h1 : Real.exp (-a) < 2 := by
          have : Real.exp (-a) ^ 2 < 4 := by
            rw [← Real.exp_nat_mul]
            have : Real.exp (2 * a) * Real.exp ((2 : ℕ) * -a) = 1 := by
              rw [← Real.exp_add]; push_cast; ring_nf; exact Real.exp_zero
            nlinarith [Real.exp_pos ((2 : ℕ) * -a)]
          nlinarith [Real.exp_pos (-a)]
        have h2 : 1 / 2 < Real.exp a := by
          by_contra h; push Not at h
          nlinarith [Real.exp_pos a, Real.exp_pos (-a)]
        calc ‖A M τ‖ * Real.exp (-a) ≤ C * 2 ^ M * ‖(τ - r)⁻¹‖ ^ K * 2 :=
              mul_le_mul hAb h1.le (Real.exp_pos _).le hX
          _ ≤ 4 * C * 2 ^ M * ‖(τ - r)⁻¹‖ ^ K * Real.exp a := by nlinarith
  have hB0 := cusp_jensen hρ (div_pos Real.pi_pos hmr) hBd hBb
  intro τ hτ
  have := hB0 τ hτ
  simp only [hB] at this
  exact (mul_eq_zero.1 this).resolve_right (Complex.exp_ne_zero _)

/-! ### Lemma 2 -/

/-- The separated function `Φ(τ, Y)`. -/
def sepPhi (κ m : ℕ) (r : ℝ) (H : ℂ → ℂ) (P : MvPolynomial ℕ (Polynomial ℂ)) (Θ : ℂ → ℂ) (lam : ℂ) :
    ℂ → ℂ → ℂ := fun τ Y => MvPolynomial.eval₂ (Polynomial.evalRingHom (eT τ))
  (fun i => qD^[i] Θ τ + lam * ∑ l ∈ Finset.range (i + 1), cco κ m r i l τ * Hθ H l Y) P

theorem evalJet_eq_sepPhi {κ m : ℕ} (hm : m ≠ 0) {r ρ : ℝ} {H : ℂ → ℂ}
    (hH : DifferentiableOn ℂ H (ball 0 1)) (P : MvPolynomial ℕ (Polynomial ℂ)) {Θ : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ (Om r ρ)) (lam c : ℂ) {τ : ℂ} (hτ : τ ∈ Om r ρ ∩ Uc m r c) :
    evalJet P (fun σ => Θ σ + lam * cusp κ m r H c σ) τ = sepPhi κ m r H P Θ lam τ (c * cE m r τ) := by
  have hW : IsOpen (Om r ρ ∩ Uc m r c) := (isOpen_Om r ρ).inter (isOpen_Uc hm r c)
  unfold evalJet sepPhi
  congr 1
  funext i
  rw [iter_add hW (hΘ.mono inter_subset_left)
    ((cusp_diff hm r hH c).const_mul lam |>.mono inter_subset_right) i hτ]
  simp only [iter_const_mul]
  rw [cusp_jet hm r hH c i hτ.2]

/-- **Lemma 2.** -/
theorem propagate {κ m : ℕ} (hm : m ≠ 0) {r ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) {H : ℂ → ℂ}
    (hH : DifferentiableOn ℂ H (ball 0 1)) (P : MvPolynomial ℕ (Polynomial ℂ)) {Θ : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ (Om r ρ))
    (hΘb : ∀ i, ∃ (C : ℝ) (K : ℕ), ∀ τ ∈ Om r ρ, ‖qD^[i] Θ τ‖ ≤ C * ‖(τ - r)⁻¹‖ ^ K) (lam : ℂ)
    (h1 : ∀ τ ∈ Om r ρ, 0 < τ.im → evalJet P (fun σ => Θ σ + lam * cusp κ m r H 1 σ) τ = 0)
    {c : ℂ} (hc : ‖c‖ ≤ 1) :
    ∀ τ ∈ Om r ρ, 0 < τ.im → evalJet P (fun σ => Θ σ + lam * cusp κ m r H c σ) τ = 0 := by
  have hsep : Sep r ρ (sepPhi κ m r H P Θ lam) := by
    refine Sep.eval₂ hρ1 P fun i => Sep.add (Sep.ofA ⟨differentiableOn_iter (isOpen_Om r ρ) hΘ i,
      hΘb i⟩) ?_
    have : Sep r ρ fun τ Y => ∑ l ∈ Finset.range (i + 1), (lam * cco κ m r i l τ) * Hθ H l Y :=
      Sep.sum _ fun l _ => Sep.tensor ((GoodA.const r ρ lam).mul hρ1
        (GoodA.of_lau hρ1 (cco_lau κ m r i l))) (Hθ_diff hH l)
    convert this using 2 with τ
    funext Y
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  obtain ⟨A, hAd, ⟨C, K, hC, hAb⟩, hAs⟩ := hsep.coeffs hρ1
  have hzero : ∀ M, ∀ τ ∈ Om r ρ, A M τ = 0 := by
    refine coeff_vanish hm hρ hAd hC hAb fun τ hτ hτi => ?_
    have hU : τ ∈ Uc m r 1 := UHP_subset_Uc hm r (by simp) hτi
    have h2 := hAs τ hτ (cE m r τ) (by rw [mem_ball_zero_iff]; exact norm_cE_lt_one hm hτi)
    have h3 := evalJet_eq_sepPhi (κ := κ) hm hH P hΘ lam 1 ⟨hτ, hU⟩
    rw [one_mul] at h3
    rw [← h3, h1 τ hτ hτi] at h2
    exact h2
  intro τ hτ hτi
  have hU : τ ∈ Uc m r c := UHP_subset_Uc hm r hc hτi
  rw [evalJet_eq_sepPhi hm hH P hΘ lam c ⟨hτ, hU⟩]
  have h2 := hAs τ hτ (c * cE m r τ) (by rw [mem_ball_zero_iff]; exact hU.2)
  simp only [hzero _ τ hτ, zero_mul] at h2
  exact h2.unique hasSum_zero

end

end HT.R

#print axioms HT.R.propagate
#print axioms HT.R.coeff_vanish
#print axioms HT.R.Sep.coeffs
