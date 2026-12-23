import HTLL8
import HTLL3

/-!
# HTLL9: `sg (Ch e) = Chat e`
-/

namespace LL

open PowerSeries Finset

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

lemma Ch_eq (e : ℕ) (he : 1 ≤ e) :
    Ch e = ∑ x ∈ Finset.antidiagonal e,
      (Vs (Iab (x.1 + 1) (x.2 + 1)) 0 - Vs (Iab x.1 (x.2 + 1)) 0 - Vs (Iab (x.1 + 1) x.2) 0
        + Vs (Iab x.1 x.2) 0) := by
  ext n
  simp only [Ch, Vs, map_sum, map_add, map_sub, coeff_mk, vI, cN]
  have comb : ∑ x ∈ Finset.antidiagonal e,
      (PS n 0 (fun E => if E ⊆ Iab (x.1 + 1) (x.2 + 1) then (1 : ℚ) else 0)
        - PS n 0 (fun E => if E ⊆ Iab x.1 (x.2 + 1) then (1 : ℚ) else 0)
        - PS n 0 (fun E => if E ⊆ Iab (x.1 + 1) x.2 then (1 : ℚ) else 0)
        + PS n 0 (fun E => if E ⊆ Iab x.1 x.2 then (1 : ℚ) else 0))
      = PS n 0 (fun E => ∑ x ∈ Finset.antidiagonal e,
        ((if E ⊆ Iab (x.1 + 1) (x.2 + 1) then (1 : ℚ) else 0)
          - (if E ⊆ Iab x.1 (x.2 + 1) then 1 else 0)
          - (if E ⊆ Iab (x.1 + 1) x.2 then 1 else 0)
          + (if E ⊆ Iab x.1 x.2 then 1 else 0))) := by
    rw [← PS_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [PS_add, PS_sub, PS_sub]
  rw [comb]
  refine PS_congr_g n fun γ hγ => ?_
  obtain ⟨lo, hi, hE, hlo, hhi⟩ := edgs_interval n γ
  rw [hE]
  rw [hγ] at hlo hhi
  simp only [min_self, max_self] at hlo hhi
  rw [ind_id e he lo hi hlo hhi]

/-- the values of the strip series on `Iab` -/
lemma Hs_zero_left (b : ℕ) : sg (Vs (Iab 0 b) 0) = 1 := by
  refine triv_zero _ ?_ ?_ <;> simp [Iab]

lemma Hs_zero_right (a : ℕ) : sg (Vs (Iab a 0) 0) = 1 := by
  refine triv_zero _ ?_ ?_ <;> simp [Iab]

lemma Hs_pos (a b : ℕ) : sg (Vs (Iab (a + 1) (b + 1)) 0) = gg a b := by
  have : Iab (a + 1) (b + 1) = Finset.Ico (-(a : ℤ)) b := by
    simp only [Iab]; push_cast; congr 1 <;> ring
  rw [this]; exact strip_zero a b

/-- `T k = ∑_{a+b=k} H a b` -/
def Hs (a b : ℕ) : ℚ⟦X⟧ := sg (Vs (Iab a b) 0)

def Tk (k : ℕ) : ℚ⟦X⟧ := ∑ x ∈ Finset.antidiagonal k, Hs x.1 x.2

lemma Tk_succ (k : ℕ) : Tk (k + 1) = 2 + Sd k := by
  unfold Tk
  rw [Finset.Nat.sum_antidiagonal_succ]
  simp only [Hs]
  rw [Hs_zero_left]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ]
  have h1 : ∀ i ∈ Finset.range k, sg (Vs (Iab (i + 1) (k - i)) 0) = gg i (k - 1 - i) := by
    intro i hi
    have := Finset.mem_range.1 hi
    have e : k - i = (k - 1 - i) + 1 := by omega
    rw [e]; exact Hs_pos _ _
  simp only
  rw [Finset.sum_congr rfl h1, Nat.sub_self, Hs_zero_right]
  unfold Sd
  ring

end

end LL
