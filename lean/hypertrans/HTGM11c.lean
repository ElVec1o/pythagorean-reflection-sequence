import HTGM9c
import HTGM11b

/-!
# HTGM11c: the growth series of `P_F` for `S_lab` is `UUcl |F|`

`growth_eq_UUcl`: for every finite group `F` and every commutative ring `A`,
`∑_n #{p ∈ P_F : |p|_{S_lab} = n} x^n = UUcl |F|`, the closed form of Theorem 6.4 (`thm:closed`).
This is the conclusion of `prop:assembly` + `thm:closed` (growth series of `P_F` = `X(r, o; κ, x)` at `κ = |F|`),
proved directly: (S) from `HTGM9c.growth_sum`, (E1), (E2) from `HTGM9`, `HTGM9b`, closed form from `HTGM.closed_sum`.
The word length is `HTGM6.ellL`, which is the word length for `S_lab` by `HTGM6.label_metric`.
-/

namespace HTGMc

open PowerSeries HTGM HTGM6 HT

noncomputable section

variable {A : Type*} [CommRing A]

/-- a sum over `ℤ` of terms divisible by `x^{|a|}`, as an `x`-adic sum over `ℕ` -/
theorem psum_int_qsum {t : ℤ → A⟦X⟧} (ht : ∀ a, X ^ a.natAbs ∣ t a) :
    psum t = t 0 + qsum (fun n : ℕ => t ((n : ℤ) + 1) + t (-((n : ℤ) + 1))) := by
  have hdiv : ∀ k : ℕ, (X : A⟦X⟧) ^ k ∣ t ((k : ℤ) + 1) + t (-((k : ℤ) + 1)) := fun k =>
    dvd_add ((pow_dvd_pow X (by omega : k ≤ ((k : ℤ) + 1).natAbs)).trans (ht _))
      ((pow_dvd_pow X (by omega : k ≤ (-((k : ℤ) + 1)).natAbs)).trans (ht _))
  ext n
  rw [coeff_psum_int ht, map_add, coeff_qsum hdiv (Nat.lt_succ_self n)]
  simp only [map_add]

variable (F : Type) [Group F] [Fintype F] (A)

theorem Pv_eq (a : ℤ) : HTGM9.Pv F A a = HTGM.Pv (Fintype.card F : A) (HTGM9.Gs F A) a := by
  unfold HTGM9.Pv HTGM.Pv
  rw [map_natCast]
  rfl

/-- growth series of `P_F`, as a locally finite sum over the elements -/
theorem growth_psum : psum (fun p : PL F => (X : A⟦X⟧) ^ ellL p) = UUcl (Fintype.card F : A) := by
  have hc : (C (Fintype.card F : A) : A⟦X⟧) = (Fintype.card F : A⟦X⟧) := map_natCast C _
  have hG : ∀ p : ℤ, X * (HTGM9.Gs F A (p + 1) + HTGM9.Gs F A (p - 1)) =
      (1 + X ^ 2 - (1 - X ^ 2) * C (Fintype.card F : A) * X ^ dBz p) * HTGM9.Gs F A p -
        (1 - X ^ 2) ^ 2 * (if p = 0 then 1 else 0) := fun p => by
    have h := HTGM9.E1 F A p
    rw [Pv_eq] at h
    unfold HTGM.Pv at h
    linear_combination h
  have hU : ∀ p : ℤ, X * (HTGM9.Us F A (p + 1) + HTGM9.Us F A (p - 1)) =
      (1 + X ^ 2 - (1 - X ^ 2) * C (Fintype.card F : A) * X ^ (2 * p - 1).natAbs) * HTGM9.Us F A p -
        (1 - X ^ 2) * (HTGM.Pv (Fintype.card F : A) (HTGM9.Gs F A) p +
          HTGM.Pv (Fintype.card F : A) (HTGM9.Gs F A) (p - 1)) := fun p => by
    have h := HTGM9.E2 F A p
    rw [Pv_eq, Pv_eq] at h
    rw [hc]
    exact h
  have hS := closed_sum (Fintype.card F : A) (HTGM9.Gs F A) (HTGM9.Us F A) hG hU
  have hdvd : ∀ a : ℤ, (X : A⟦X⟧) ^ a.natAbs ∣
      tS (Fintype.card F : A) (HTGM9.Gs F A) (HTGM9.Us F A) a := fun a => by
    by_cases ha : a = 0
    · subst ha
      exact one_dvd _
    · unfold tS HTGM.Pv
      rw [if_neg ha, mul_zero, add_zero]
      refine Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (pow_dvd_pow X ?_) _) _) _
      unfold dBz
      rw [if_neg ha]
      omega
  rw [HTGM9.growth_sum F A, ← hS, ← psum_int_qsum hdvd]
  exact psum_congr fun a => by
    rw [Pv_eq]
    rfl

/-- **Growth series of `P_F` for `S_lab` (conclusion of Prop. 6.3 + Thm. 6.4).** -/
theorem growth_eq_UUcl :
    PowerSeries.mk (fun n => (Nat.card {p : PL F // ellL p = n} : A)) = UUcl (Fintype.card F : A) := by
  rw [← growth_psum (F := F) (A := A)]
  ext n
  rw [coeff_mk, coeff_psum_pow (fun n => ball_finite n)]

end

end HTGMc

#print axioms HTGMc.growth_psum
#print axioms HTGMc.growth_eq_UUcl
