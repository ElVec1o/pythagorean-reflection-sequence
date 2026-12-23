import Mathlib.NumberTheory.Transcendental.Liouville.Measure
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.Trigonometric

/-!
# HTW8: Diophantine points of the unit circle (hand write-up Lemmas 3.1, 3.2 on the circle, 4.1, Dirichlet)

`Good w`: `‖w‖ = 1`, `‖1 - w^k‖ ≥ c k^-2` for all `k ≥ 1`, and `w` is approximated within `8 N^-2` by `N`-th roots
of unity `ζ`, for arbitrarily large `N`, with `‖1 - ζ^k‖ ≥ 4/N` whenever `N ∤ k`.
`ae_good`: `exp(iθ)` is `Good` for almost every real `θ`.
Also `norm_one_sub_le`: `‖1 - w‖ ≤ 2 ‖1 - R w‖` for `‖w‖ = 1`, `0 ≤ R ≤ 1`.
-/

namespace HT.W

open Filter Topology MeasureTheory

noncomputable section

/-- `e(t) = exp(2πit)`. -/
def eC (t : ℝ) : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ))

theorem norm_eC (t : ℝ) : ‖eC t‖ = 1 := Complex.norm_exp_I_mul_ofReal _

theorem eC_add (s t : ℝ) : eC (s + t) = eC s * eC t := by
  unfold eC
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem eC_int (m : ℤ) : eC m = 1 := by
  unfold eC
  have : Complex.I * ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) = m * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

theorem eC_zero : eC 0 = 1 := by simpa using eC_int 0

theorem eC_pow (t : ℝ) (k : ℕ) : eC t ^ k = eC (k * t) := by
  unfold eC
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem eC_eq_one {t : ℝ} (h : eC t = 1) : ∃ n : ℤ, t = n := by
  unfold eC at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
  refine ⟨n, ?_⟩
  have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h3 : ((t : ℝ) : ℂ) = (n : ℂ) := by
    apply mul_right_cancel₀ h2
    rw [← hn]
    push_cast
    ring
  exact_mod_cast h3

theorem norm_eC_sub (s t : ℝ) : ‖eC s - eC t‖ ≤ 2 * Real.pi * |s - t| := by
  have h1 : eC s - eC t = eC t * (eC (s - t) - 1) := by
    rw [mul_sub, ← eC_add, mul_one]
    congr 2
    ring
  rw [h1, norm_mul, norm_eC, one_mul]
  have h2 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * (s - t))
  refine h2.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]

/-- `‖1 - e(t)‖ ≥ 4|t|` for `|t| ≤ 1/2`. -/
theorem four_abs_le_norm_one_sub_eC {t : ℝ} (ht : |t| ≤ 1 / 2) : 4 * |t| ≤ ‖1 - eC t‖ := by
  rw [norm_sub_rev]
  unfold eC
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two]
  have e : 2 * Real.pi * t / 2 = Real.pi * t := by ring
  rw [e]
  have key : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 2 → 2 * u ≤ Real.sin (Real.pi * u) := by
    intro u h0 h1
    have h := Real.mul_le_sin (x := Real.pi * u) (by positivity)
      (by nlinarith [Real.pi_pos])
    have e2 : 2 / Real.pi * (Real.pi * u) = 2 * u := by field_simp
    linarith
  rcases le_total 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at ht ⊢
    have := key t h0 ht
    have h2 : 0 ≤ Real.sin (Real.pi * t) := by linarith
    rw [abs_of_nonneg h2]
    linarith
  · rw [abs_of_nonpos h0] at ht ⊢
    have := key (-t) (by linarith) ht
    have e3 : Real.sin (Real.pi * -t) = -Real.sin (Real.pi * t) := by
      rw [mul_neg, Real.sin_neg]
    rw [e3] at this
    have h2 : Real.sin (Real.pi * t) ≤ 0 := by linarith
    rw [abs_of_nonpos h2]
    linarith

/-- Distinct `N`-th roots of unity are at distance at least `4/N`. -/
theorem four_div_le_of_pow_eq_one {z : ℂ} {N : ℕ} (hN : 1 ≤ N) (hz : z ^ N = 1) (hz1 : z ≠ 1) :
    4 / (N : ℝ) ≤ ‖1 - z‖ := by
  have hnorm : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hz (by omega)
  set t : ℝ := Complex.arg z / (2 * Real.pi) with ht
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hzt : z = eC t := by
    have h := Complex.norm_mul_exp_arg_mul_I z
    rw [hnorm, Complex.ofReal_one, one_mul] at h
    rw [← h]
    unfold eC
    congr 1
    rw [ht]
    push_cast
    field_simp
  have htabs : |t| ≤ 1 / 2 := by
    rw [ht, abs_div, abs_of_pos hpi, div_le_iff₀ hpi, abs_le]
    constructor
    · linarith [Complex.neg_pi_lt_arg z]
    · linarith [Complex.arg_le_pi z]
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [hzt, eC_pow] at hz
  obtain ⟨n, hn⟩ := eC_eq_one hz
  have hn0 : n ≠ 0 := by
    rintro rfl
    have : t = 0 := by
      have : (N : ℝ) * t = 0 := by simpa using hn
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hN0.ne'
      · exact h
    exact hz1 (by rw [hzt, this, eC_zero])
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn0
    exact_mod_cast this
  have h2 : 1 / (N : ℝ) ≤ |t| := by
    have : |(N : ℝ) * t| = |(n : ℝ)| := by rw [hn]
    rw [abs_mul, abs_of_pos hN0] at this
    rw [div_le_iff₀ hN0]
    nlinarith
  have h3 := four_abs_le_norm_one_sub_eC htabs
  rw [hzt]
  have : 4 / (N : ℝ) = 4 * (1 / N) := by ring
  rw [this]
  linarith

theorem norm_one_sub_le {w : ℂ} (hw : ‖w‖ = 1) {R : ℝ} (h0 : 0 ≤ R) (h1 : R ≤ 1) :
    ‖1 - w‖ ≤ 2 * ‖1 - (R : ℂ) * w‖ := by
  have e : 1 - w = (1 - (R : ℂ) * w) + ((R : ℂ) - 1) * w := by ring
  have h2 : ‖((R : ℂ) - 1) * w‖ = 1 - R := by
    rw [norm_mul, hw, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    ring
  have h3 : 1 - R ≤ ‖1 - (R : ℂ) * w‖ := by
    have := norm_sub_norm_le (1 : ℂ) ((R : ℂ) * w)
    rw [norm_one, norm_mul, hw, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0] at this
    exact this
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [h2]
  linarith

/-- The Diophantine condition of the hand write-up (Lemma 3.1), for the point `w` of the unit circle. -/
def Good (w : ℂ) : Prop :=
  ‖w‖ = 1 ∧ ∃ c : ℝ, 0 < c ∧ (∀ k : ℕ, 1 ≤ k → c / (k : ℝ) ^ 2 ≤ ‖1 - w ^ k‖) ∧
    ∀ N0 : ℕ, ∃ N : ℕ, N0 ≤ N ∧ 1 ≤ N ∧ ∃ ζ : ℂ, ζ ^ N = 1 ∧
      (∀ k : ℕ, ¬ N ∣ k → 4 / (N : ℝ) ≤ ‖1 - ζ ^ k‖) ∧ ‖w - ζ‖ ≤ 8 / (N : ℝ) ^ 2

theorem dioph_of_not_liouville {α : ℝ} (hirr : Irrational α) (hl : ¬ LiouvilleWith 3 α) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 1 ≤ k → ∀ m : ℤ, c / (k : ℝ) ^ 2 ≤ |k * α - m| := by
  have h1 : ∀ᶠ n : ℕ in atTop, ∀ m : ℤ, 1 / (n : ℝ) ^ (3 : ℝ) ≤ |α - m / n| := by
    unfold LiouvilleWith at hl
    push Not at hl
    filter_upwards [hl 1] with n hn m
    exact hn m (hirr.ne_rational m n)
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 h1
  have hpos : ∀ k : ℕ, 1 ≤ k → ∀ m : ℤ, 0 < |k * α - m| := by
    intro k hk m
    exact abs_pos.2 (sub_ne_zero.2 ((hirr.natCast_mul (by omega : k ≠ 0)).ne_int m))
  have hsmall : ∀ n1 : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 1 ≤ k → k < n1 → ∀ m : ℤ,
      c / (k : ℝ) ^ 2 ≤ |k * α - m| := by
    intro n1
    induction n1 with
    | zero => exact ⟨1, one_pos, fun k _ hk => absurd hk (Nat.not_lt_zero k)⟩
    | succ n1 ih =>
      obtain ⟨c, hc, h⟩ := ih
      by_cases hn1 : 1 ≤ n1
      · set δ := |(n1 : ℝ) * α - round ((n1 : ℝ) * α)| with hδ
        have hδ0 : 0 < δ := hpos n1 hn1 _
        refine ⟨min c δ, lt_min hc hδ0, fun k hk1 hk2 m => ?_⟩
        have hk0 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
          nlinarith
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk2 with h3 | h3
        · refine le_trans ?_ (h k hk1 h3 m)
          gcongr
          exact min_le_left _ _
        · subst h3
          have h4 : min c δ / (k : ℝ) ^ 2 ≤ δ :=
            (div_le_self (le_min hc.le hδ0.le) hk0).trans (min_le_right _ _)
          exact h4.trans (round_le _ m)
      · refine ⟨c, hc, fun k hk1 hk2 m => ?_⟩
        omega
  obtain ⟨c, hc, h⟩ := hsmall n0
  refine ⟨min c 1, lt_min hc one_pos, fun k hk m => ?_⟩
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  by_cases hkn : k < n0
  · refine le_trans ?_ (h k hk hkn m)
    gcongr
    exact min_le_left _ _
  · have h5 := hn0 k (by omega) m
    have e3 : (k : ℝ) ^ (3 : ℝ) = (k : ℝ) ^ 3 := by
      exact_mod_cast Real.rpow_natCast (k : ℝ) 3
    rw [e3] at h5
    have e4 : |(k : ℝ) * α - m| = k * |α - m / k| := by
      rw [← abs_of_pos hkpos, ← abs_mul, abs_of_pos hkpos]
      congr 1
      field_simp
    rw [e4]
    have h6 : (k : ℝ) * (1 / (k : ℝ) ^ 3) ≤ k * |α - m / k| :=
      mul_le_mul_of_nonneg_left h5 hkpos.le
    have e5 : (k : ℝ) * (1 / (k : ℝ) ^ 3) = 1 / (k : ℝ) ^ 2 := by field_simp
    rw [e5] at h6
    refine le_trans ?_ h6
    gcongr
    exact min_le_right _ _

theorem good_eC {α : ℝ} (hirr : Irrational α) (hl : ¬ LiouvilleWith 3 α) : Good (eC α) := by
  obtain ⟨c, hc, hd⟩ := dioph_of_not_liouville hirr hl
  refine ⟨norm_eC α, 4 * c, by positivity, fun k hk => ?_, fun N0 => ?_⟩
  · rw [eC_pow]
    set m := round ((k : ℝ) * α) with hm
    have h1 : eC (k * α) = eC (k * α - m) := by
      have := eC_add ((k : ℝ) * α - m) m
      rw [sub_add_cancel, eC_int, mul_one] at this
      exact this
    rw [h1]
    have h2 := four_abs_le_norm_one_sub_eC (abs_sub_round ((k : ℝ) * α))
    have h3 := hd k hk m
    have : 4 * c / (k : ℝ) ^ 2 = 4 * (c / (k : ℝ) ^ 2) := by ring
    rw [this]
    linarith
  · obtain ⟨n, hn⟩ := exists_nat_gt ((N0 : ℝ) ^ 2 / c)
    obtain ⟨q, hq1, hq2⟩ := Real.exists_rat_abs_sub_le_and_den_le α (Nat.succ_pos n)
    set N := q.den with hNdef
    have hN1 : 1 ≤ N := q.den_pos
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    have hqN : (q : ℝ) * N = q.num := by exact_mod_cast Rat.mul_den_eq_num q
    have hNn : (N : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hq2
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 + 1 := by positivity
    push_cast at hq1
    -- the denominator is large
    have h1 : |(N : ℝ) * α - q.num| ≤ 1 / ((n : ℝ) + 1 + 1) := by
      have e : (N : ℝ) * α - q.num = N * (α - q) := by rw [← hqN]; ring
      rw [e, abs_mul, abs_of_pos hNpos]
      calc (N : ℝ) * |α - q| ≤ N * (1 / (((n : ℝ) + 1 + 1) * N)) :=
            mul_le_mul_of_nonneg_left hq1 hNpos.le
        _ = 1 / ((n : ℝ) + 1 + 1) := by field_simp
    have h2 := (hd N hN1 q.num).trans h1
    have h3 : (N0 : ℝ) ^ 2 < (N : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) hn1, one_mul] at h2
      rw [div_lt_iff₀ hc] at hn
      nlinarith
    have hN0 : N0 ≤ N := by
      have := lt_of_pow_lt_pow_left₀ 2 hNpos.le h3
      exact_mod_cast this.le
    refine ⟨N, hN0, hN1, eC q, ?_, fun k hk => ?_, ?_⟩
    · rw [eC_pow, mul_comm, hqN, eC_int]
    · refine four_div_le_of_pow_eq_one hN1 ?_ ?_
      · rw [← pow_mul, mul_comm, pow_mul, eC_pow, mul_comm, hqN, eC_int, one_pow]
      · intro h
        rw [eC_pow] at h
        obtain ⟨z, hz⟩ := eC_eq_one h
        apply hk
        have h4 : (k : ℝ) * q.num = z * N := by
          rw [← hqN, ← hz]; ring
        have h5 : (k : ℤ) * q.num = z * N := by exact_mod_cast h4
        have h6 : (N : ℤ) ∣ (k : ℤ) * q.num := ⟨z, by rw [h5]; ring⟩
        have hcop : IsCoprime (N : ℤ) q.num := by
          have := q.reduced
          rw [Nat.Coprime, Nat.gcd_comm] at this
          exact Int.isCoprime_iff_gcd_eq_one.2 (by simpa [Int.gcd] using this)
        exact Int.natCast_dvd_natCast.1 (hcop.dvd_of_dvd_mul_right h6)
    · refine (norm_eC_sub α q).trans ?_
      have h7 : |α - q| ≤ 1 / (N : ℝ) ^ 2 := by
        refine hq1.trans ?_
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hpi := Real.pi_le_four
      calc 2 * Real.pi * |α - q| ≤ 8 * (1 / (N : ℝ) ^ 2) :=
            mul_le_mul (by linarith) h7 (abs_nonneg _) (by norm_num)
        _ = 8 / (N : ℝ) ^ 2 := by ring

/-- Almost every point of the unit circle is `Good`. -/
theorem ae_good : ∀ᵐ θ : ℝ, Good (Complex.exp (θ * Complex.I)) := by
  have h1 : ∀ᵐ α : ℝ, Good (eC α) := by
    filter_upwards [ae_not_liouvilleWith, (Set.countable_range ((↑) : ℚ → ℝ)).ae_notMem volume]
      with α h1 h2
    exact good_eC h2 (h1 3 (by norm_num))
  have hne : (2 * Real.pi)⁻¹ ≠ 0 := by positivity
  have h2 : ∀ᵐ y ∂(Measure.map (fun x : ℝ => (2 * Real.pi)⁻¹ * x) volume), Good (eC y) := by
    rw [Real.map_volume_mul_left hne]
    exact Measure.ae_smul_measure h1 _
  have h3 := ae_of_ae_map (measurable_const_mul _).aemeasurable h2
  filter_upwards [h3] with θ hθ
  have e : eC ((2 * Real.pi)⁻¹ * θ) = Complex.exp (θ * Complex.I) := by
    unfold eC
    congr 1
    have : (2 * Real.pi * ((2 * Real.pi)⁻¹ * θ) : ℝ) = θ := by field_simp
    rw [this]
    ring
  rwa [e] at hθ

end

end HT.W

#print axioms HT.W.ae_good
#print axioms HT.W.norm_one_sub_le
