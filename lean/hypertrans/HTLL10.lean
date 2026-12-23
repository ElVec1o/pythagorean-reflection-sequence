import HTLL9
import HTLL6

/-!
# HTLL10: the walk series equals the Lambert closed form
-/

namespace LL

open PowerSeries Finset

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

lemma Chat_eq (e : ℕ) (he : 1 ≤ e) : sg (Ch e) = Chat e := by
  obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
  rw [Ch_eq _ he]
  simp only [map_sum, map_add, map_sub]
  have h0l : ∀ b, sg (Vs (Iab 0 b) 0) = 1 := Hs_zero_left
  have h0r : ∀ a, sg (Vs (Iab a 0) 0) = 1 := Hs_zero_right
  have A1 : ∑ x ∈ Finset.antidiagonal (f + 1), sg (Vs (Iab (x.1 + 1) (x.2 + 1)) 0) = Tk (f + 3) - 2 := by
    have h1 : Tk (f + 3) = Hs (f + 3) 0 + ∑ x ∈ Finset.antidiagonal (f + 2), Hs x.1 (x.2 + 1) := by
      unfold Tk; exact Finset.Nat.sum_antidiagonal_succ' (f := fun p => Hs p.1 p.2)
    have h2 : ∑ x ∈ Finset.antidiagonal (f + 2), Hs x.1 (x.2 + 1) =
        Hs 0 (f + 3) + ∑ x ∈ Finset.antidiagonal (f + 1), Hs (x.1 + 1) (x.2 + 1) :=
      Finset.Nat.sum_antidiagonal_succ (f := fun p => Hs p.1 (p.2 + 1))
    simp only [Hs] at h1 h2 ⊢
    rw [h0r] at h1; rw [h0l] at h2
    linear_combination -h1 - h2
  have A2 : ∑ x ∈ Finset.antidiagonal (f + 1), sg (Vs (Iab x.1 (x.2 + 1)) 0) = Tk (f + 2) - 1 := by
    have h1 : Tk (f + 2) = Hs (f + 2) 0 + ∑ x ∈ Finset.antidiagonal (f + 1), Hs x.1 (x.2 + 1) := by
      unfold Tk; exact Finset.Nat.sum_antidiagonal_succ' (f := fun p => Hs p.1 p.2)
    simp only [Hs] at h1 ⊢
    rw [h0r] at h1
    linear_combination -h1
  have A3 : ∑ x ∈ Finset.antidiagonal (f + 1), sg (Vs (Iab (x.1 + 1) x.2) 0) = Tk (f + 2) - 1 := by
    have h1 : Tk (f + 2) = Hs 0 (f + 2) + ∑ x ∈ Finset.antidiagonal (f + 1), Hs (x.1 + 1) x.2 := by
      unfold Tk; exact Finset.Nat.sum_antidiagonal_succ (f := fun p => Hs p.1 p.2)
    simp only [Hs] at h1 ⊢
    rw [h0l] at h1
    linear_combination -h1
  have A4 : ∑ x ∈ Finset.antidiagonal (f + 1), sg (Vs (Iab x.1 x.2) 0) = Tk (f + 1) := rfl
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, A1, A2, A3, A4,
    Tk_succ, Tk_succ, Tk_succ]
  rw [Sd_formula (f + 2), Sd_formula (f + 1), Sd_formula f]
  unfold Chat
  rw [if_neg (by omega)]
  push_cast
  ring_nf

end

end LL
