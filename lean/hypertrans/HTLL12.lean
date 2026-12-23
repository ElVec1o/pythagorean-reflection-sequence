import HTLL11
import HTLL7

/-!
# HTLL12: `sg (Bs m) = Psi m`, and `rescale`
-/

namespace LL

open PowerSeries Finset

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

theorem sgB_eq (m : ℚ) (hm : m ≠ 0) : sg (Bs m) = Psi m := by
  have hAcc : ∀ K, Acc m K = ∑ e ∈ Finset.range (K + 1), (C m⁻¹) ^ e * sg (Ch e) := by
    intro K
    unfold Acc
    refine Finset.sum_congr rfl fun e _ => ?_
    congr 1
    rcases Nat.eq_zero_or_pos e with rfl | he
    · rw [Ch_zero, map_one]; simp [Chat]
    · exact (Chat_eq e he).symm
  have hdiff : ∀ K, (X : ℚ⟦X⟧) ^ (K + 1) ∣ sg (Bs m) - Psi m := by
    intro K
    have h1 := Bs_dvd m K
    have h2 := Psi_dvd m hm K
    rw [← hAcc] at h1
    have : sg (Bs m) - Psi m = (sg (Bs m) - Acc m K) - (Psi m - Acc m K) := by ring
    rw [this]
    exact dvd_sub h1 h2
  ext n
  have := (PowerSeries.X_pow_dvd_iff.1 (hdiff n)) n (Nat.lt_succ_self n)
  rw [map_sub] at this
  exact sub_eq_zero.1 this

theorem rescale_Bs (m : ℚ) (hm : m ≠ 0) :
    PowerSeries.subst (C m⁻¹ * Ys) (PowerSeries.rescale m (Bs m)) = sg (Bs m) := by
  have hr : constantCoeff (C m⁻¹ * Ys) = 0 := by simp [Ys]
  have hS : HasSubst (C m⁻¹ * Ys) := HasSubst.of_constantCoeff_zero' hr
  have hX : HasSubst (m • (X : ℚ⟦X⟧)) := HasSubst.of_constantCoeff_zero' (by simp)
  rw [PowerSeries.rescale_eq_subst, PowerSeries.subst_comp_subst_apply hX hS]
  have : PowerSeries.subst (C m⁻¹ * Ys) (m • (X : ℚ⟦X⟧)) = Ys := by
    have h1 : ⇑(PowerSeries.substAlgHom (R := ℚ) hS) = PowerSeries.subst (C m⁻¹ * Ys) := PowerSeries.coe_substAlgHom hS
    have h2 : (PowerSeries.substAlgHom (R := ℚ) hS) (m • (X : ℚ⟦X⟧)) = m • (PowerSeries.substAlgHom (R := ℚ) hS) X :=
      map_smul (PowerSeries.substAlgHom (R := ℚ) hS) m X
    rw [← h1, h2, PowerSeries.substAlgHom_X hS, PowerSeries.smul_eq_C_mul, ← mul_assoc, ← map_mul,
      mul_inv_cancel₀ hm, map_one, one_mul]
  rw [this]
  exact (congrFun (PowerSeries.coe_substAlgHom hasSubst_Ys) _).symm

end

end LL
