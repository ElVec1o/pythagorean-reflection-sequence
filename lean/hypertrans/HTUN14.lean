import HTUN13
import HTUN8
import HTIndepApp

/-!
# HTUN14: `DiffIndep.mul_DA` (blueprint L24) and the class-number families (L25)

`mul_DA`: if `f` is differentially independent and `m ≠ 0` is differentially algebraic, `m * f i` is
differentially independent.  `class_products_indep`: for a prime `p`, `r ≥ 0` and
`m ∈ {1, ∏(1 - q^n), ∏(1 + q^n)}`, the series `m / ∏(1 - p^(i+1) q^n)`, `i < r`, are differentially
independent over `K[q]`.
-/

namespace HT.UN

open Polynomial

noncomputable section

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [CharZero K]

local notation "𝔸" => PowerSeries K

/-- Leibniz up to the lower derivatives of `F`. -/
theorem iter_mul_split {s : Set 𝔸} (hd : ∀ x ∈ s, HT.Cl s (HT.dq x)) {m : 𝔸} (hms : HT.Cl s m)
    (F : 𝔸) (n : ℕ) : ∃ w, HT.Cl (s ∪ {y | ∃ k < n, y = HT.dq^[k] F}) w ∧
      HT.dq^[n] (m * F) = m * HT.dq^[n] F + w := by
  induction n with
  | zero =>
    refine ⟨0, ?_, by simp⟩
    simpa using HT.Cl.poly _ (0 : K[X])
  | succ n ih =>
    obtain ⟨w, hw, hw'⟩ := ih
    refine ⟨HT.dq m * HT.dq^[n] F + HT.dq w, ?_, ?_⟩
    · refine HT.Cl.add ?_ ?_
      · refine HT.Cl.mul (HT.Cl.mono Set.subset_union_left (HT.Cl.dq hd hms))
          (HT.Cl.of_mem (Or.inr ⟨n, Nat.lt_succ_self n, rfl⟩))
      · refine Cl.dq2 ?_ ?_ hw
        · rintro y (hy | ⟨k, hk, rfl⟩)
          · exact Or.inl hy
          · exact Or.inr ⟨k, by omega, rfl⟩
        · rintro y (hy | ⟨k, hk, rfl⟩)
          · exact HT.Cl.mono Set.subset_union_left (hd y hy)
          · refine HT.Cl.of_mem (Or.inr ⟨k + 1, by omega, ?_⟩)
            exact (Function.iterate_succ_apply' _ _ _).symm
    · rw [Function.iterate_succ_apply', hw', Function.iterate_succ_apply']
      have : HT.dq (m * HT.dq^[n] F + w) = HT.dq m * HT.dq^[n] F + m * HT.dq (HT.dq^[n] F)
          + HT.dq w := by
        simp only [HT.dq, map_add, Derivation.leibniz, smul_eq_mul]
        ring
      rw [this]; ring

/-- Division by `m`: the derivatives of `F` are algebraic over `s` and the derivatives of `m F`. -/
theorem iter_div {s : Set 𝔸} (hd : ∀ x ∈ s, HT.Cl s (HT.dq x)) {m : 𝔸} (hms : HT.Cl s m)
    (h0 : m ≠ 0) (F : 𝔸) (n : ℕ) :
    HT.Cl (s ∪ {y | ∃ k ≤ n, y = HT.dq^[k] (m * F)}) (HT.dq^[n] F) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨w, hw, hw'⟩ := iter_mul_split hd hms F n
    have hw2 : HT.Cl (s ∪ {y | ∃ k ≤ n, y = HT.dq^[k] (m * F)}) w := by
      refine Cl.trans ?_ hw
      rintro y (hy | ⟨k, hk, rfl⟩)
      · exact HT.Cl.of_mem (Or.inl hy)
      · refine HT.Cl.mono ?_ (ih k hk)
        rintro z (hz | ⟨k', hk', rfl⟩)
        · exact Or.inl hz
        · exact Or.inr ⟨k', by omega, rfl⟩
    have h1 : HT.Cl (s ∪ {y | ∃ k ≤ n, y = HT.dq^[k] (m * F)}) (m * HT.dq^[n] F) := by
      have : m * HT.dq^[n] F = HT.dq^[n] (m * F) - w := by rw [hw']; ring
      rw [this]
      exact Cl.sub (HT.Cl.of_mem (Or.inr ⟨n, le_rfl, rfl⟩)) hw2
    exact IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero h0)
      (HT.Cl.mono Set.subset_union_left hms) h1

theorem DiffIndep.mul_DA {r : ℕ} {f : Fin r → 𝔸} (h : HT.DiffIndep f) {m : 𝔸} (hm : DA m)
    (h0 : m ≠ 0) : HT.DiffIndep fun i => m * f i := by
  obtain ⟨s, hs, hd, hms⟩ := hm.exists_closed
  by_contra hg
  obtain ⟨i₀, M, hP⟩ := prolong hg
  rw [diffIndep_iff] at h
  refine final_count f (fun i => m * f i) h i₀ M s hs ?_
  intro N i n hi hi0
  have hB := iter_div hd hms h0 (f i) n
  refine Cl.trans ?_ hB
  rintro y (hy | ⟨k, hk, rfl⟩)
  · exact HT.Cl.of_mem (Or.inl hy)
  · by_cases hii : i = i₀
    · subst hii
      have hkN : k ≤ N := le_trans hk (hi0 rfl)
      by_cases hkM : k < M
      · exact HT.Cl.of_mem (Or.inr (Or.inr ⟨k, hkM, rfl⟩))
      · exact HT.Cl.mono Set.subset_union_right
          (HT.Cl.mono (Tset_mono _ _ _ hkN) (hP k))
    · exact HT.Cl.of_mem (Or.inr (Or.inl ⟨i, k, hii, le_trans hk (hi hii), rfl⟩))

end

section Class

variable {L : Type} [Field L] [CharZero L]

/-- Corollary `cor:classes` (ii): for a prime `p` and `m ∈ {1, ∏(1-q^n), ∏(1+q^n)}`, the series
`m / ∏_n (1 - p^(i+1) q^n)`, `i < r`, are differentially independent over `L[q]`. -/
theorem class_products_indep (p : ℕ) (hp : p.Prime) (r : ℕ) (m : PowerSeries L)
    (hm : m = 1 ∨ m = HT.prodS 1 ∨ m = HT.prodS (-1)) :
    HT.DiffIndep fun i : Fin r => m * (HT.prodS ((p : L) ^ ((i : ℕ) + 1)))⁻¹ := by
  have hp2 : 2 ≤ (p : ℤ) := by exact_mod_cast hp.two_le
  have hg : HT.GoodParam ((p : ℤ) : L) :=
    HT.goodParam_int (p : ℤ) (by omega) (by omega) (by omega)
  have hind := HT.prodS_inv_pow_indep ((p : ℤ) : L) hg (fun i : Fin r => (i : ℕ) + 1)
    (fun i => by simp) (fun i j hij => by simpa using hij)
  simp only [Int.cast_natCast] at hind
  rcases hm with rfl | rfl | rfl
  · simpa using hind
  · exact DiffIndep.mul_DA hind (DA_prodS_one) (prodS_ne_zero _)
  · exact DiffIndep.mul_DA hind (DA_prodS_neg_one) (prodS_ne_zero _)

end Class

end HT.UN

#print axioms HT.UN.DiffIndep.mul_DA
#print axioms HT.UN.class_products_indep
