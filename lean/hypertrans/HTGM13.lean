import HTGM11c
import HTGM12c
import HTWreath

/-!
# HTGM13: Theorem C(ii) (`main:wreath`(ii))

Let `F` be a finite group with at least two elements and `W = (ℤ × F) ≀ ℤ` (`HTGM12.W F = LL.Wr (Multiplicative ℤ × F)`).
The growth series of `W` with respect to

  `X_F = {f b z f' b, f b, z f b}^{±1} ∪ {f, b⁻¹ f b : f ≠ 1}`    (`HTGM12.XF F`)

satisfies no algebraic differential equation (`main_wreath_ii`).  The word length is `HTGM12.IsLen`: `w` is a product
of `n` elements of `X_F` and of no fewer.  `X_F` generates `W` (`HTGM12.XF_generates`) and the spheres are finite
(`sphere_finite`).  Also: the growth series of `P_F` for `S_lab` is hypertranscendental (`PF_hypertranscendental`).

Chain: `HTGM6.label_metric` (Prop. 6.2) → `HTGMc.growth_eq_UUcl` (growth of `P_F` = closed form of Thm. 6.4)
→ `HTGM12.card_sphere` (Lemma 6.9) → `HT.wreath_even_hypertranscendental` (Thm. 6.6 for the even part).
-/

namespace HTGM13

open PowerSeries HTGM6 HTGM12 HT

noncomputable section

variable (F : Type) [Group F] [Fintype F]

/-- growth series of `W = (ℤ × F) ≀ ℤ` with respect to `X_F`, coefficients in `ℂ` -/
def growthW : PowerSeries ℂ := PowerSeries.mk fun n => (Nat.card {w : W F // IsLen (XF F) w n} : ℂ)

/-- growth series of `P_F` with respect to `S_lab`, coefficients in `ℂ` -/
def growthP : PowerSeries ℂ := PowerSeries.mk fun n => (Nat.card {p : PL F // ellL p = n} : ℂ)

/-- the spheres of `W` for `X_F` are finite -/
theorem sphere_finite (n : ℕ) : Finite {w : W F // IsLen (XF F) w n} := by
  have hfin : Finite {p : PL F // ellL p = 2 * n} :=
    ((ball_finite (F := F) (2 * n)).subset (fun p (hp : ellL p = 2 * n) => le_of_eq hp)).to_subtype
  exact Finite.of_surjective
    (fun p : {p : PL F // ellL p = 2 * n} =>
      (⟨Φ p.1, len_even p.1 n p.2⟩ : {w : W F // IsLen (XF F) w n}))
    (fun ⟨w, hw⟩ => by
      obtain ⟨p, hp, hl⟩ := len_exists w n hw
      exact ⟨⟨p, hl⟩, Subtype.ext hp⟩)

theorem growthP_eq : growthP F = UUcl (Fintype.card F : ℂ) := HTGMc.growth_eq_UUcl (F := F) (A := ℂ)

/-- the growth series of `W` for `X_F` is the even part of the closed form -/
theorem growthW_eq : growthW F = evenPart (UUcl (Fintype.card F : ℂ)) := by
  rw [← growthP_eq]
  ext n
  simp only [growthW, growthP, evenPart, coeff_mk]
  rw [card_sphere]

/-- **Theorem C(ii) (`main:wreath`(ii)).**  For a finite group `F` with `|F| ≥ 2`, the growth series of
`W = (ℤ × F) ≀ ℤ` with respect to `X_F` satisfies no algebraic differential equation. -/
theorem main_wreath_ii (hF : 2 ≤ Fintype.card F) : Hypertranscendental (growthW F) := by
  have h := wreath_even_hypertranscendental (((Fintype.card F : ℕ) : ℤ) : ℂ)
    (goodParam_int _ (by omega) (by omega) (by omega))
  rw [Int.cast_natCast] at h
  rw [growthW_eq]
  exact h

/-- the growth series of `P_F` for `S_lab` satisfies no algebraic differential equation -/
theorem PF_hypertranscendental (hF : 2 ≤ Fintype.card F) : Hypertranscendental (growthP F) := by
  rw [growthP_eq]
  exact wreath_nat _ hF

end

end HTGM13

#print axioms HTGM13.sphere_finite
#print axioms HTGM13.growthW_eq
#print axioms HTGM13.main_wreath_ii
#print axioms HTGM13.PF_hypertranscendental
