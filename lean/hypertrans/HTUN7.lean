import HTUN6

/-!
# HTUN7: `∏(1 - a q^n) ∏(1 - a⁻¹ q^n)`, `∏(1 ∓ q^n)` and `L_a - L_{1/a}` are differentially algebraic

(Theorem `thm:Pa` (i) of the paper, and the input of the duality `a ↔ 1/a`.)
-/

namespace HT.UN

open PowerSeries Finset

noncomputable section

theorem const_prodS {R : Type*} [CommRing R] (a : R) : constantCoeff (HT.prodS a) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [HT.prodS]

section Field

variable {K : Type} [Field K] [CharZero K] (a : K)

local notation "𝔸" => PowerSeries K

theorem Cl.neg {s : Set 𝔸} {f : 𝔸} (h : HT.Cl s f) : HT.Cl s (-f) := by
  have := (Cl.C s (0 : K)).sub h
  simpa using this

theorem DA.neg {f : 𝔸} (hf : DA f) : DA (-f) := by
  obtain ⟨s, hs, hd, h⟩ := hf.exists_closed
  exact DA.of_closed hs hd h.neg

theorem prod_pair (h0 : a ≠ 0) (h1 : a ≠ 1) : Dq (HT.prodS a * HT.prodS a⁻¹)
    = -Xs (pK a h0 h1) * (HT.prodS a * HT.prodS a⁻¹) := by
  have hX : Xs (pK a h0 h1) = (dsum fun k n => (n : K) * a ^ k)
      + dsum fun k n => (n : K) * a⁻¹ ^ k := by
    rw [← dsum_add]
    unfold Xs
    congr 1
    funext k n
    simp only [Par.e, pK_a, pK_b]
    ring
  rw [Dq_mul, Dq_prodS, Dq_prodS, hX]
  ring

theorem prod_one : Dq (HT.prodS (1 : K)) = -Gs K * HT.prodS 1 := by
  rw [Dq_prodS, Gs_eq]
  simp only [one_pow, mul_one]
  ring

theorem DA_Gs : DA (Gs K) := by
  have h0' : (2 : K) ≠ 0 := two_ne_zero
  have h1' : (2 : K) ≠ 1 := by norm_num
  exact DA.of_S5 2 h0' h1' (HT.Cl.of_mem (by simp [S5]))

theorem DA_prodS_pair (h0 : a ≠ 0) (h1 : a ≠ 1) : DA (HT.prodS a * HT.prodS a⁻¹) := by
  refine DA.of_logDeriv ?_ (DA.neg (DA_Xs a h0 h1)) ?_
  · intro h
    have := congrArg constantCoeff h
    rw [map_mul, const_prodS, const_prodS] at this
    simp at this
  · exact prod_pair a h0 h1

theorem DA_prodS_one : DA (HT.prodS (1 : K)) := by
  refine DA.of_logDeriv ?_ (DA.neg DA_Gs) ?_
  · intro h
    have := congrArg constantCoeff h
    rw [const_prodS] at this
    simp at this
  · exact prod_one

theorem DA_prodS_neg_one : DA (HT.prodS (-1 : K)) := by
  have h0' : (-1 : K) ≠ 0 := by norm_num
  have h1' : (-1 : K) ≠ 1 := by norm_num
  have := DA_prodS_pair (-1 : K) h0' h1'
  rw [inv_neg, inv_one, ← pow_two] at this
  exact DA.of_sq this

theorem lambert_sub_eq (h0 : a ≠ 0) (h1 : a ≠ 1) : HT.lambert a - HT.lambert a⁻¹
    = Ss (pK a h0 h1) - PowerSeries.C (pK a h0 h1).c0 := by
  ext N
  simp only [Ss, HT.lambert, map_sub, coeff_mk, add_sub_cancel_left, dsum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Par.o, pK_a, pK_b]

theorem DA_lambert_sub (h0 : a ≠ 0) (h1 : a ≠ 1) : DA (HT.lambert a - HT.lambert a⁻¹) := by
  rw [lambert_sub_eq a h0 h1]
  have hS : HT.Cl (S5 a h0 h1) (Ss (pK a h0 h1)) := HT.Cl.of_mem (by simp [S5])
  exact DA.of_S5 a h0 h1 (hS.sub (Cl.C _ (pK a h0 h1).c0))

end Field

end

end HT.UN
