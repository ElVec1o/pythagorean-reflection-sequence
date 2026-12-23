import HTW1

/-!
# HTW2: reduction of hypertranscendence to a "separant" statement

`ht_of_sep`: let `f` be a power series over a domain of characteristic zero.  Suppose that whenever a differential
polynomial `P` in the variables `Y_0, …, Y_n` vanishes at `f`, so does `∂P/∂Y_n`.  Then `f` satisfies no algebraic
differential equation.  (Take a nonzero annihilator of least total degree and its highest variable.)
This replaces Lemmas 2.2/2.3 of the hand write-up: no minimal order is needed.
-/

namespace HT.W

open Polynomial

/-! The next three lemmas are copies of `HT.coeff_pderiv'`, `HT.pderiv_ne_zero`, `HT.totalDegree_pderiv_lt`
(`HTCriterion.lean`), see the remark on imports in `HTW1`. -/

lemma coeff_pderiv' {R : Type*} [CommRing R] (N : ℕ) (P : MvPolynomial ℕ R) (s : ℕ →₀ ℕ) :
    (MvPolynomial.pderiv N P).coeff s =
      P.coeff (s + Finsupp.single N 1) * ((s N + 1 : ℕ) : R) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, MvPolynomial.coeff_add, hp, hq, MvPolynomial.coeff_add]; ring
  | monomial u a =>
    rw [MvPolynomial.pderiv_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases h : u = s + Finsupp.single N 1
    · subst h
      rw [if_pos rfl, if_pos (by simp)]
      simp
    · rw [if_neg h, zero_mul]
      split_ifs with h2
      · have : u N = 0 := by
          by_contra h0
          apply h
          rw [← h2]
          exact (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h0))).symm
        rw [this]; simp
      · rfl

lemma pderiv_ne_zero {R : Type*} [CommRing R] [IsDomain R] [CharZero R] {N : ℕ}
    {P : MvPolynomial ℕ R} (hN : N ∈ P.vars) : MvPolynomial.pderiv N P ≠ 0 := by
  classical
  obtain ⟨d, hd, hdN⟩ := (MvPolynomial.mem_vars_iff_mem_support N).1 hN
  intro h
  have h1 := coeff_pderiv' N P (d - Finsupp.single N 1)
  have hle : Finsupp.single N 1 ≤ d :=
    Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hdN))
  rw [h, MvPolynomial.coeff_zero, tsub_add_cancel_of_le hle] at h1
  rcases mul_eq_zero.1 h1.symm with h2 | h2
  · exact MvPolynomial.mem_support_iff.1 hd h2
  · exact Nat.succ_ne_zero _ (Nat.cast_eq_zero.1 h2)

lemma totalDegree_pderiv_lt {R : Type*} [CommRing R] [IsDomain R] [CharZero R] {N : ℕ}
    {P : MvPolynomial ℕ R} (hN : N ∈ P.vars) :
    (MvPolynomial.pderiv N P).totalDegree < P.totalDegree := by
  classical
  obtain ⟨s, hs, hs2⟩ : ∃ s ∈ (MvPolynomial.pderiv N P).support,
      (MvPolynomial.pderiv N P).totalDegree = s.sum fun _ e => e := by
    have hne : (MvPolynomial.pderiv N P).support.Nonempty :=
      MvPolynomial.support_nonempty.2 (pderiv_ne_zero hN)
    exact Finset.exists_mem_eq_sup _ hne _
  rw [hs2]
  have h1 : s + Finsupp.single N 1 ∈ P.support := by
    rw [MvPolynomial.mem_support_iff] at hs ⊢
    rw [coeff_pderiv'] at hs
    exact left_ne_zero_of_mul hs
  have h2 := MvPolynomial.le_totalDegree h1
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at h2
  omega

theorem ht_of_sep {O : Type*} [CommRing O] [IsDomain O] [CharZero O] (f : PowerSeries O)
    (h : ∀ (n : ℕ) (P : MvPolynomial ℕ O[X]), (∀ j ∈ P.vars, j ≤ n) → evalD f P = 0 →
      evalD f (MvPolynomial.pderiv n P) = 0) :
    HyperT f := by
  classical
  by_contra hcon
  unfold HyperT at hcon
  push Not at hcon
  have hex : ∃ d, ∃ P : MvPolynomial ℕ O[X], P ≠ 0 ∧ evalD f P = 0 ∧ P.totalDegree = d := by
    obtain ⟨P, h0, h1⟩ := hcon
    exact ⟨_, P, h0, h1, rfl⟩
  obtain ⟨P, hP0, hPf, hPd⟩ := Nat.find_spec hex
  have hmin : ∀ S : MvPolynomial ℕ O[X], S ≠ 0 → S.totalDegree < P.totalDegree →
      evalD f S ≠ 0 := by
    intro S hS0 hSd hSf
    rw [hPd] at hSd
    exact Nat.find_min hex hSd ⟨S, hS0, hSf, rfl⟩
  have hvars : P.vars.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    obtain ⟨p, rfl⟩ : ∃ p, P = MvPolynomial.C p := by
      have := MvPolynomial.vars_eq_empty_iff_eq_C.1 h
      exact ⟨_, this⟩
    simp only [evalD, MvPolynomial.eval₂_C] at hPf
    have : p = 0 := Polynomial.coe_injective O (by simpa using hPf)
    exact hP0 (by rw [this, map_zero])
  have hNmem : P.vars.max' hvars ∈ P.vars := P.vars.max'_mem hvars
  exact hmin _ (pderiv_ne_zero hNmem) (totalDegree_pderiv_lt hNmem)
    (h _ P (fun j hj => P.vars.le_max' j hj) hPf)

end HT.W

#print axioms HT.W.ht_of_sep
