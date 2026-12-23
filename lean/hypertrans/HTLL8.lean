import HTLL5

/-!
# HTLL8: closed walks, exact edge count, and the series `sg (Ch e)`

`cN n e = ` number (weighted by `PS`) of closed walks of length `n` using exactly `e` edges.
`sg (Ch e) = Chat e` for `e ≥ 1`, and `Ch 0 = 1`.
-/

namespace LL

open PowerSeries Finset

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- the edge set `Ico (1-a) (b-1)` -/
def Iab (a b : ℕ) : Finset ℤ := Finset.Ico (1 - (a : ℤ)) ((b : ℤ) - 1)

def cN (n e : ℕ) : ℚ := PS n 0 (fun E => if E.card = e then 1 else 0)

def Ch (e : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun n => cN n e

lemma PS_add (n : ℕ) (K : ℤ) (Φ Ψ : Finset ℤ → ℚ) :
    PS n K (fun E => Φ E + Ψ E) = PS n K Φ + PS n K Ψ := by
  unfold PS
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun γ _ => ?_
  split_ifs <;> simp

lemma PS_neg (n : ℕ) (K : ℤ) (Φ : Finset ℤ → ℚ) :
    PS n K (fun E => - Φ E) = - PS n K Φ := by
  unfold PS
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun γ _ => ?_
  split_ifs <;> simp

lemma PS_sub (n : ℕ) (K : ℤ) (Φ Ψ : Finset ℤ → ℚ) :
    PS n K (fun E => Φ E - Ψ E) = PS n K Φ - PS n K Ψ := by
  simp only [sub_eq_add_neg]
  rw [PS_add, PS_neg]

lemma PS_congr_g (n : ℕ) {Φ Ψ : Finset ℤ → ℚ}
    (h : ∀ γ : Fin n → Bool, endp n γ = 0 → Φ (edgs n γ) = Ψ (edgs n γ)) : PS n 0 Φ = PS n 0 Ψ := by
  unfold PS
  refine Finset.sum_congr rfl fun γ _ => ?_
  split_ifs with hγ
  · exact h γ hγ
  · rfl

/-- exact-range indicator identity -/
lemma ind_id (e : ℕ) (he : 1 ≤ e) (lo hi : ℤ) (hlo : lo ≤ 0) (hhi : 0 ≤ hi) :
    ∑ x ∈ Finset.antidiagonal e,
      ((if Finset.Ico lo hi ⊆ Iab (x.1 + 1) (x.2 + 1) then (1 : ℚ) else 0)
        - (if Finset.Ico lo hi ⊆ Iab x.1 (x.2 + 1) then 1 else 0)
        - (if Finset.Ico lo hi ⊆ Iab (x.1 + 1) x.2 then 1 else 0)
        + (if Finset.Ico lo hi ⊆ Iab x.1 x.2 then 1 else 0))
    = if (Finset.Ico lo hi).card = e then 1 else 0 := by
  by_cases hne : lo < hi
  · have key : ∀ x ∈ Finset.antidiagonal e,
        ((if Finset.Ico lo hi ⊆ Iab (x.1 + 1) (x.2 + 1) then (1 : ℚ) else 0)
        - (if Finset.Ico lo hi ⊆ Iab x.1 (x.2 + 1) then 1 else 0)
        - (if Finset.Ico lo hi ⊆ Iab (x.1 + 1) x.2 then 1 else 0)
        + (if Finset.Ico lo hi ⊆ Iab x.1 x.2 then 1 else 0))
        = if (x.1 : ℤ) = -lo ∧ (x.2 : ℤ) = hi then 1 else 0 := by
      intro x _
      simp only [Iab, Finset.Ico_subset_Ico_iff hne]
      push_cast
      split_ifs <;> first | (exfalso; omega) | norm_num
    rw [Finset.sum_congr rfl key, Int.card_Ico]
    have hc : (hi - lo).toNat = e ↔ hi - lo = e := by omega
    by_cases hQ : hi - lo = (e : ℤ)
    · rw [if_pos (hc.2 hQ)]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have : ∀ p ∈ Finset.range (e + 1),
          (if ((p, e - p).1 : ℤ) = -lo ∧ (((p, e - p).2 : ℕ) : ℤ) = hi then (1 : ℚ) else 0)
            = if p = (-lo).toNat then 1 else 0 := by
        intro p hp
        have := Finset.mem_range.1 hp
        simp only
        split_ifs <;> first | rfl | (exfalso; omega)
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
      rw [if_pos]
      simp only [Finset.mem_range]
      omega
    · rw [if_neg (fun h => hQ (hc.1 h))]
      refine Finset.sum_eq_zero fun x hx => ?_
      have := Finset.mem_antidiagonal.1 hx
      rw [if_neg]
      omega
  · have hemp : Finset.Ico lo hi = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    rw [hemp]
    simp only [Finset.empty_subset, if_true, Finset.card_empty]
    rw [if_neg (by omega)]
    simp

end

end LL
