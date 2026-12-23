import HTLL10

/-!
# HTLL11: the series `sg (mk bN)` equals `Psi m`
-/

namespace LL

open PowerSeries Finset

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

lemma edgs_ne (n : ℕ) (hn : 1 ≤ n) (γ : Fin n → Bool) : (edgs n γ).Nonempty := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [edgs]
  exact Finset.insert_nonempty _ _

lemma Ch_zero : Ch 0 = 1 := by
  ext n
  simp only [Ch, coeff_mk, cN, coeff_one]
  by_cases hn : n = 0
  · subst hn; simp [PS_zero]
  · rw [if_neg hn]
    unfold PS
    refine Finset.sum_eq_zero fun γ _ => ?_
    split_ifs with h
    · have := edgs_ne n (by omega) γ
      show (if (edgs n γ).card = 0 then (1 : ℚ) else 0) = 0
      rw [if_neg (Finset.card_pos.2 this).ne']
    · rfl

/-- the walk series `∑ b_n x^n`, `b_n = ∑_{closed walks} ρ^{|E|}` -/
def bN (m : ℚ) (n : ℕ) : ℚ := PS n 0 (fun E => (m⁻¹) ^ E.card)

def Bs (m : ℚ) : ℚ⟦X⟧ := PowerSeries.mk (bN m)

lemma Ys_dvd : (X : ℚ⟦X⟧) ∣ Ys := ⟨(1 + X ^ 2)⁻¹, rfl⟩

lemma bN_trunc (m : ℚ) (K n : ℕ) (hn : n ≤ K) :
    bN m n = ∑ e ∈ Finset.range (K + 1), (m⁻¹) ^ e * cN n e := by
  unfold bN cN
  have : ∑ e ∈ Finset.range (K + 1), (m⁻¹) ^ e * PS n 0 (fun E => if E.card = e then 1 else 0)
      = PS n 0 (fun E => ∑ e ∈ Finset.range (K + 1), (m⁻¹) ^ e * (if E.card = e then 1 else 0)) := by
    rw [← PS_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [PS_smul]
  rw [this]
  refine PS_congr_g n fun γ _ => ?_
  have hc := card_edgs_le n γ
  have : (edgs n γ).card ∈ Finset.range (K + 1) := Finset.mem_range.2 (by omega)
  simp [Finset.sum_ite_eq, this]

theorem Bs_dvd (m : ℚ) (K : ℕ) :
    (X : ℚ⟦X⟧) ^ (K + 1) ∣ sg (Bs m) - ∑ e ∈ Finset.range (K + 1), (C m⁻¹) ^ e * sg (Ch e) := by
  have h1 : (X : ℚ⟦X⟧) ^ (K + 1) ∣ Bs m - ∑ e ∈ Finset.range (K + 1), (C m⁻¹) ^ e * Ch e := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro n hn
    have hx : ∀ x, coeff n ((C m⁻¹) ^ x * Ch x) = m⁻¹ ^ x * cN n x := by
      intro x; rw [← map_pow, coeff_C_mul]; simp [Ch]
    simp only [map_sub, map_sum, hx]
    simp only [Bs, coeff_mk]
    rw [bN_trunc m K n (by omega), sub_self]
  obtain ⟨W, hW⟩ := h1
  have : sg (Bs m) - ∑ e ∈ Finset.range (K + 1), (C m⁻¹) ^ e * sg (Ch e) = sg (Bs m - ∑ e ∈ Finset.range (K + 1), (C m⁻¹) ^ e * Ch e) := by
    have hC : ∀ c : ℚ, sg (C c) = C c := fun c => sg.commutes c
    simp only [map_sub, map_sum, map_mul, map_pow, hC]
  rw [this, hW, map_mul, map_pow, sg_X]
  exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd Ys_dvd _) _

end

end LL
