import HTW7
import HTW8
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# HTW9: boundary functions and limits by dominated convergence (hand write-up Lemma 3.3)

`phi κ a j w = ∑ₖ aᵏ · (d/dq)^j [qᵏ/(1-qᵏ)^(κ+1)] (w)` for `w` on the unit circle.
`tendsto_terms`: if `q i → w` inside the closed disc and `‖1 - (q i)^k‖ ≥ c k^-3` for the indices `k` allowed at `i`,
and every `k` is eventually allowed, then the sum over the allowed `k` tends to `phi κ a j w`.
`radial_tendsto`: the radial limit of the `j`-th derivative of `serW κ a` at a `Good` point `w` is `phi κ a j w`.
-/

namespace HT.W

open PowerSeries Filter Topology

noncomputable section

theorem Gd_zero (κ j : ℕ) (z : ℂ) : Gd κ j 0 z = 0 := by
  have : G κ 0 = fun _ => (0 : ℂ) := by
    funext w
    simp [G]
  rw [Gd, this]
  cases j with
  | zero => simp
  | succ j => simp

theorem ev_iterate_tser' (κ j k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    ev q ((PowerSeries.derivative ℂ)^[j] (tser κ k)) = Gd κ j k q := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Gd_zero]
    have h0 : tser κ 0 = 0 := by
      ext n
      rw [coeff_tser, if_neg, map_zero]
      rintro ⟨h1, h2⟩
      exact h2 (Nat.eq_zero_of_zero_dvd h1)
    have h1 : (PowerSeries.derivative ℂ)^[j] (0 : PowerSeries ℂ) = 0 := by
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', ih, map_zero]
    rw [h0, h1]
    simp [ev]
  · exact ev_iterate_tser κ j hk hq

/-- The boundary function of the `j`-th derivative. -/
def phi (κ : ℕ) (a : ℂ) (j : ℕ) (w : ℂ) : ℂ := ∑' k, a ^ k * Gd κ j k w

theorem tendsto_terms (κ j : ℕ) {a : ℂ} (ha : ‖a‖ < 1) {w : ℂ} (hw : ∀ k : ℕ, 1 ≤ k → w ^ k ≠ 1)
    {ι : Type*} {l : Filter ι} {q : ι → ℂ} {A : ι → ℕ → Prop} [∀ i k, Decidable (A i k)] {c : ℝ}
    (hc : 0 < c) (hq : Tendsto q l (𝓝 w))
    (hb : ∀ᶠ i in l, ‖q i‖ ≤ 1 ∧ ∀ k : ℕ, 1 ≤ k → A i k → c / (k : ℝ) ^ 3 ≤ ‖1 - q i ^ k‖)
    (hA : ∀ k : ℕ, ∀ᶠ i in l, A i k) :
    Tendsto (fun i => ∑' k, if A i k then a ^ k * Gd κ j k (q i) else 0) l (𝓝 (phi κ a j w)) := by
  set P := κ + 1 + j with hP
  set Cj : ℝ := (j.factorial * 2 ^ (κ + 2) * 4 ^ j : ℝ) with hCj
  have hsum : Summable fun k : ℕ => Cj / c ^ P * ((k : ℝ) ^ (j + 3 * P) * ‖a‖ ^ k) :=
    (summable_pow_mul_geometric_of_norm_lt_one (j + 3 * P)
      (r := ‖a‖) (by rwa [norm_norm])).mul_left _
  refine tendsto_tsum_of_dominated_convergence hsum (fun k => ?_) ?_
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [Gd_zero, mul_zero, ite_self]
      exact tendsto_const_nhds
    · have h1 : Tendsto (fun i => a ^ k * Gd κ j k (q i)) l (𝓝 (a ^ k * Gd κ j k w)) :=
        ((continuousAt_Gd κ j k (hw k hk)).tendsto.comp hq).const_mul _
      refine h1.congr' ?_
      filter_upwards [hA k] with i hi
      rw [if_pos hi]
  · filter_upwards [hb] with i hi k
    by_cases hAk : A i k
    swap
    · rw [if_neg hAk, norm_zero]; positivity
    rw [if_pos hAk]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [Gd_zero, mul_zero, norm_zero]; positivity
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have hD := hi.2 k hk hAk
    have hD0 : 0 < c / (k : ℝ) ^ 3 := by positivity
    have hne : q i ^ k ≠ 1 := by
      intro h
      rw [h, sub_self, norm_zero] at hD
      linarith
    have h1 := norm_Gd_le κ j hk hi.1 hne
    have h2 : (c / (k : ℝ) ^ 3) ^ P ≤ ‖1 - q i ^ k‖ ^ P := pow_le_pow_left₀ hD0.le hD P
    have h3 : Cj * (k : ℝ) ^ j / ‖1 - q i ^ k‖ ^ (κ + 1 + j) ≤ Cj * (k : ℝ) ^ j / (c / (k : ℝ) ^ 3) ^ P :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) h2
    have h4 : Cj * (k : ℝ) ^ j / (c / (k : ℝ) ^ 3) ^ P = Cj / c ^ P * (k : ℝ) ^ (j + 3 * P) := by
      rw [div_pow, ← pow_mul, pow_add]
      field_simp
      ring
    rw [norm_mul, norm_pow]
    calc ‖a‖ ^ k * ‖Gd κ j k (q i)‖ ≤ ‖a‖ ^ k * (Cj / c ^ P * (k : ℝ) ^ (j + 3 * P)) :=
          mul_le_mul_of_nonneg_left (h1.trans (h3.trans h4.le)) (by positivity)
      _ = Cj / c ^ P * ((k : ℝ) ^ (j + 3 * P) * ‖a‖ ^ k) := by ring

theorem Good.pow_ne_one {w : ℂ} (hw : Good w) (k : ℕ) (hk : 1 ≤ k) : w ^ k ≠ 1 := by
  obtain ⟨_, c, hc, h, _⟩ := hw
  intro h1
  have := h k hk
  rw [h1, sub_self, norm_zero] at this
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have : 0 < c / (k : ℝ) ^ 2 := by positivity
  linarith

/-- **Lemma 3.3 (radial case).** -/
theorem radial_tendsto (κ j : ℕ) {a : ℂ} (ha : ‖a‖ < 1) {w : ℂ} (hw : Good w) :
    Tendsto (fun x : ℝ => ev ((x : ℂ) * w) ((PowerSeries.derivative ℂ)^[j] (serW κ a))) (𝓝[<] 1)
      (𝓝 (phi κ a j w)) := by
  obtain ⟨hw1, c, hc, hdio, _⟩ := id hw
  have hq : Tendsto (fun x : ℝ => (x : ℂ) * w) (𝓝[<] 1) (𝓝 w) := by
    have : Tendsto (fun x : ℝ => (x : ℂ) * w) (𝓝 1) (𝓝 (((1 : ℝ) : ℂ) * w)) :=
      ((Complex.continuous_ofReal.tendsto 1).mul_const w)
    rw [Complex.ofReal_one, one_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hIoo : ∀ᶠ x : ℝ in 𝓝[<] 1, x ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  have hnorm : ∀ x : ℝ, x ∈ Set.Ioo (0 : ℝ) 1 → ‖(x : ℂ) * w‖ = x := by
    intro x hx
    rw [norm_mul, hw1, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx.1]
  have hb : ∀ᶠ x : ℝ in 𝓝[<] 1, ‖(x : ℂ) * w‖ ≤ 1 ∧ ∀ k : ℕ, 1 ≤ k → True →
      (c / 2) / (k : ℝ) ^ 3 ≤ ‖1 - ((x : ℂ) * w) ^ k‖ := by
    filter_upwards [hIoo] with x hx
    refine ⟨by rw [hnorm x hx]; exact hx.2.le, fun k hk _ => ?_⟩
    have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h1 : ‖w ^ k‖ = 1 := by rw [norm_pow, hw1, one_pow]
    have h2 := norm_one_sub_le h1 (R := x ^ k) (pow_nonneg hx.1.le k) (pow_le_one₀ hx.1.le hx.2.le)
    have e : ((x ^ k : ℝ) : ℂ) * w ^ k = ((x : ℂ) * w) ^ k := by push_cast; ring
    rw [e] at h2
    have h3 := hdio k hk
    have h4 : c / 2 / (k : ℝ) ^ 3 ≤ c / (k : ℝ) ^ 2 / 2 := by
      rw [div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : (k : ℝ) ^ 2 * 2 ≤ 2 * (k : ℝ) ^ 3 := by nlinarith [sq_nonneg (k : ℝ)]
      nlinarith
    linarith
  have key := tendsto_terms κ j ha hw.pow_ne_one (A := fun _ _ => True) (half_pos hc) hq hb
    (fun _ => Eventually.of_forall fun _ => trivial)
  refine key.congr' ?_
  filter_upwards [hIoo] with x hx
  have hx1 : ‖(x : ℂ) * w‖ < 1 := by rw [hnorm x hx]; exact hx.2
  rw [((serW_family κ j ha.le).2 _ hx1).2]
  exact tsum_congr fun k => by rw [if_pos trivial, ev_iterate_tser' κ j k hx1]

end

end HT.W

#print axioms HT.W.radial_tendsto
#print axioms HT.W.tendsto_terms
