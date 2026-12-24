import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# ZP2: `completedRiemannZeta₀` is bounded on vertical strips

* `StrongFEPair.norm_Λ_le_of_re_mem`: for a strong FE pair `P`, `P.Λ = mellin P.f` is bounded on
  `a ≤ Re s ≤ b`, by `‖mellin f s‖ ≤ ∫ t^(σ-1) ‖f t‖ ≤ ∫ (t^(a-1) + t^(b-1)) ‖f t‖`.
* `completedRiemannZeta₀_bounded`: hence `Λ₀(s) = completedRiemannZeta₀ s` is bounded on every
  closed vertical strip.
-/

namespace HT.R.ZP

open Complex Set MeasureTheory

noncomputable section

theorem StrongFEPair.norm_Λ_le_of_re_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : StrongFEPair E) (a b : ℝ) :
    ∃ M : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖P.Λ s‖ ≤ M := by
  have ha := (P.hasMellin (a : ℂ)).1
  have hb := (P.hasMellin (b : ℂ)).1
  set g : ℝ → ℝ := fun t => ‖(t : ℂ) ^ ((a : ℂ) - 1) • P.f t‖ + ‖(t : ℂ) ^ ((b : ℂ) - 1) • P.f t‖
  have hg : IntegrableOn g (Ioi 0) := ha.norm.add hb.norm
  refine ⟨∫ t in Ioi 0, g t, fun s h1 h2 => ?_⟩
  rw [P.Λ_eq, mellin]
  refine norm_integral_le_of_norm_le hg ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
  have ht' : (0 : ℝ) < t := ht
  simp only [g, norm_smul, norm_cpow_eq_rpow_re_of_pos ht']
  simp only [sub_re, ofReal_re, one_re]
  have hn := norm_nonneg (P.f t)
  rcases le_total t 1 with h | h
  · have : t ^ (s.re - 1) ≤ t ^ (a - 1) :=
      Real.rpow_le_rpow_of_exponent_ge ht' h (by linarith)
    nlinarith [Real.rpow_nonneg ht'.le (b - 1)]
  · have : t ^ (s.re - 1) ≤ t ^ (b - 1) :=
      Real.rpow_le_rpow_of_exponent_le h (by linarith)
    nlinarith [Real.rpow_nonneg ht'.le (a - 1)]

theorem completedRiemannZeta₀_bounded (a b : ℝ) :
    ∃ M : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖completedRiemannZeta₀ s‖ ≤ M := by
  obtain ⟨M, hM⟩ :=
    StrongFEPair.norm_Λ_le_of_re_mem (HurwitzZeta.hurwitzEvenFEPair 0).toStrongFEPair (a / 2) (b / 2)
  refine ⟨M / 2, fun s h1 h2 => ?_⟩
  have hre : (s / 2).re = s.re / 2 := by simp
  have := hM (s / 2) (by rw [hre]; linarith) (by rw [hre]; linarith)
  rw [completedRiemannZeta₀, HurwitzZeta.completedHurwitzZetaEven₀, norm_div, Complex.norm_ofNat]
  exact div_le_div_of_nonneg_right this (by norm_num)

end

end HT.R.ZP

#print axioms HT.R.ZP.StrongFEPair.norm_Λ_le_of_re_mem
#print axioms HT.R.ZP.completedRiemannZeta₀_bounded
