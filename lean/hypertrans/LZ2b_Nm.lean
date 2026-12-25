import LZ1_Primitive
import ZP8f

/-!
# LZ2b: `N_m τ = ∑_{e d = m} μ(e) d Nexp (d τ)` is holomorphic with polynomial derivative bounds

`Nexp_sector` extends the sector bound of ZP8f to a disc of any radius by compactness, so that `Nexp (d τ)` is
controlled for `d ≤ m`; `bounds_of_sector` is the Cauchy estimate of ZP8f for a general function.
-/

namespace HT.R.LZ

open Complex Filter Topology Metric HT.R.ZP8 Set

noncomputable section

/-! ### The function `N_m` -/

/-- `N_m τ = ∑_{e d = m} μ(e) d Nexp (d τ)`. -/
def Nm (m : ℕ) : ℂ → ℂ := fun τ =>
  ∑ x ∈ m.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℂ) * (x.2 : ℂ) * Nexp ((x.2 : ℂ) * τ)

theorem natMul_slit {d : ℕ} (hd : 0 < d) {τ : ℂ} (h : τ ∈ slitPlane) : (d : ℂ) * τ ∈ slitPlane := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [Complex.mem_slitPlane_iff] at h ⊢
  rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  rcases h with h | h
  · exact Or.inl (mul_pos hd' h)
  · exact Or.inr (mul_ne_zero hd'.ne' h)

theorem Nm_diff (m : ℕ) : DifferentiableOn ℂ (Nm m) slitPlane := by
  unfold Nm
  refine DifferentiableOn.fun_sum fun x hx => ?_
  refine DifferentiableOn.const_mul ?_ _
  exact Nexp_differentiableOn.comp (differentiable_id.const_mul (x.2 : ℂ)).differentiableOn
    fun τ hτ => natMul_slit (snd_pos hx) hτ

/-- The sector bound of ZP8f on a disc of any radius: compactness for `1 ≤ ‖w‖ ≤ M`. -/
theorem Nexp_sector (M : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, w ≠ 0 → -‖w‖ / 2 ≤ w.re → ‖w‖ ≤ M →
    ‖Nexp w‖ ≤ C / ‖w‖ ^ 2 := by
  obtain ⟨C₀, hC₀, h0⟩ := norm_Nexp_sector_le
  let S : Set ℂ := closedBall 0 M ∩ ({w | 1 ≤ ‖w‖} ∩ {w | -‖w‖ / 2 ≤ w.re})
  have hS : IsCompact S := (isCompact_closedBall (0 : ℂ) M).inter_right
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le (continuous_norm.neg.div_const 2) Complex.continuous_re))
  have hsub : S ⊆ slitPlane := by
    rintro w ⟨-, h1, h2⟩
    have hw0 : w ≠ 0 := by
      rintro rfl
      simp only [mem_setOf_eq, norm_zero] at h1
      linarith
    exact sector_mem hw0 h2
  obtain ⟨C₁, h1⟩ := hS.exists_bound_of_continuousOn (Nexp_differentiableOn.continuousOn.mono hsub)
  refine ⟨C₀ + |C₁| * M ^ 2, by positivity, fun w hw0 hs hM => ?_⟩
  have hw : 0 < ‖w‖ := norm_pos_iff.2 hw0
  rcases le_total ‖w‖ 2 with h2 | h2
  · refine (h0 w hw0 hs h2).trans ?_
    gcongr
    have : 0 ≤ |C₁| * M ^ 2 := by positivity
    linarith
  · have h3 : ‖Nexp w‖ ≤ |C₁| :=
      (h1 w ⟨mem_closedBall_zero_iff.2 hM, show 1 ≤ ‖w‖ by linarith, hs⟩).trans (le_abs_self _)
    rw [le_div_iff₀ (by positivity)]
    have h4 : ‖w‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hw.le hM 2
    calc ‖Nexp w‖ * ‖w‖ ^ 2 ≤ |C₁| * M ^ 2 := by gcongr
      _ ≤ C₀ + |C₁| * M ^ 2 := by linarith

theorem Nm_sector (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, w ≠ 0 → -‖w‖ / 2 ≤ w.re → ‖w‖ ≤ 2 →
    ‖Nm m w‖ ≤ C / ‖w‖ ^ 2 := by
  obtain ⟨C, hC, h⟩ := Nexp_sector (m * 2)
  refine ⟨(∑ x ∈ m.divisorsAntidiagonal, ‖(ArithmeticFunction.moebius x.1 : ℂ) * (x.2 : ℂ)‖) * C,
    by positivity, fun w hw0 hs h2 => ?_⟩
  have hw : 0 < ‖w‖ := norm_pos_iff.2 hw0
  unfold Nm
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_le_sum fun x hx => ?_
  have hx2 : (1 : ℝ) ≤ x.2 := by exact_mod_cast snd_pos hx
  have hxm : (x.2 : ℝ) ≤ m := by
    have hh := Nat.mem_divisors.1 (Nat.snd_mem_divisors_of_mem_antidiagonal hx)
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hh.2) hh.1
  have hn : ‖(x.2 : ℂ) * w‖ = x.2 * ‖w‖ := by rw [norm_mul, Complex.norm_natCast]
  have hre : ((x.2 : ℂ) * w).re = x.2 * w.re := by
    rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]
  have hb := h ((x.2 : ℂ) * w) (mul_ne_zero (by exact_mod_cast (snd_pos hx).ne') hw0)
    (by rw [hn, hre]; nlinarith) (by rw [hn]; gcongr)
  rw [norm_mul, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left (hb.trans ?_) (norm_nonneg _)
  refine div_le_div_of_nonneg_left hC (by positivity) (pow_le_pow_left₀ hw.le ?_ 2)
  rw [hn]
  nlinarith

/-- Cauchy estimate: the last step of `N_holo_bounds` (ZP8f), for any function with a sector bound. -/
theorem bounds_of_sector {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F slitPlane) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hN : ∀ w : ℂ, w ≠ 0 → -‖w‖ / 2 ≤ w.re → ‖w‖ ≤ 2 → ‖F w‖ ≤ C₀ / ‖w‖ ^ 2) (i : ℕ) :
    ∃ C K : ℝ, ∀ τ : ℂ, τ ≠ 0 → ‖τ‖ ≤ 1 → 0 ≤ τ.re → ‖iteratedDeriv i F τ‖ ≤ C * ‖τ‖ ^ (-K) := by
  refine ⟨(i.factorial : ℝ) * (16 * C₀ / 9) * 4 ^ i, ((i + 2 : ℕ) : ℝ), fun τ hτ0 hτ1 hre => ?_⟩
  have ht : 0 < ‖τ‖ := norm_pos_iff.2 hτ0
  set R := ‖τ‖ / 4
  have hR : 0 < R := by positivity
  have hRdef : R = ‖τ‖ / 4 := rfl
  have hcl : ∀ w ∈ closedBall τ R, w ≠ 0 ∧ -‖w‖ / 2 ≤ w.re ∧ ‖w‖ ≤ 2 ∧ 3 * ‖τ‖ / 4 ≤ ‖w‖ := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm, hRdef] at hw
    have h1 : ‖τ‖ - ‖w - τ‖ ≤ ‖w‖ := by
      have := norm_sub_norm_le τ (τ - w); rw [sub_sub_cancel] at this
      rw [← norm_neg (w - τ), neg_sub]; linarith
    have h2 : ‖w‖ ≤ ‖τ‖ + ‖w - τ‖ := by
      have := norm_add_le τ (w - τ); rwa [add_sub_cancel] at this
    have h3 : |(w - τ).re| ≤ ‖w - τ‖ := Complex.abs_re_le_norm _
    rw [Complex.sub_re] at h3
    have h4 := (abs_le.1 h3).1
    have hw' : 3 * ‖τ‖ / 4 ≤ ‖w‖ := by linarith
    refine ⟨fun h => by rw [h, norm_zero] at hw'; linarith, by linarith, by linarith, hw'⟩
  have hdc : DiffContOnCl ℂ F (ball τ R) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball τ hR.ne']
    exact hF.mono fun x hx => by
      obtain ⟨a, b, -, -⟩ := hcl x hx; exact sector_mem a b
  have hsph : ∀ w ∈ sphere τ R, ‖F w‖ ≤ C₀ / (3 * ‖τ‖ / 4) ^ 2 := by
    intro w hw
    obtain ⟨a, b, c, d⟩ := hcl w (sphere_subset_closedBall hw)
    refine le_trans (hN w a b c) ?_
    apply div_le_div_of_nonneg_left hC₀ (by positivity)
    exact pow_le_pow_left₀ (by positivity) d 2
  have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le i hR hdc hsph
  refine le_trans hc (le_of_eq ?_)
  rw [Real.rpow_neg ht.le, Real.rpow_natCast]
  simp only [R, div_pow]
  field_simp
  ring

end

end HT.R.LZ

#print axioms HT.R.LZ.Nm_sector
#print axioms HT.R.LZ.bounds_of_sector
