import HTPL3
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# HTPL6: a `p`-adic embedding in which a non-integral algebraic number has norm `> 1`

If `b` is algebraic over `ℚ` and not integral over `ℤ`, there are a prime `p` and a `ℚ`-algebra map
`τ : ℚ⟮b⟯ → PadicAlgCl p` with `‖τ b‖ > 1`.
-/

namespace HT.PL

open Polynomial
open scoped IntermediateField

noncomputable section

theorem exists_prime_norm_gt_one {c : ℚ} (hc : c.den ≠ 1) :
    ∃ p : ℕ, ∃ _ : Fact p.Prime, 1 < ‖(c : ℚ_[p])‖ := by
  have hp : (c.den.minFac).Prime := Nat.minFac_prime hc
  haveI : Fact (c.den.minFac).Prime := ⟨hp⟩
  refine ⟨c.den.minFac, inferInstance, ?_⟩
  by_contra h
  push Not at h
  rw [Padic.norm_rat_le_one_iff_padicValuation_le_one, Rat.padicValuation_le_one_iff] at h
  exact h (Nat.minFac_dvd _)

/-- Coefficients of a product of monic linear factors with roots of norm `≤ 1` have norm `≤ 1`. -/
theorem coeff_prod_norm_le_one {E : Type*} [NormedField E] [IsUltrametricDist E] (s : Multiset E)
    (hs : ∀ a ∈ s, ‖a‖ ≤ 1) (n : ℕ) : ‖(s.map fun a => X - C a).prod.coeff n‖ ≤ 1 := by
  induction s using Multiset.induction generalizing n with
  | empty => simp [coeff_one]; split_ifs <;> simp
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ x ∈ s, ‖x‖ ≤ 1 := fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.map_cons, Multiset.prod_cons, sub_mul, coeff_sub]
    have h1 : ‖((X : E[X]) * (s.map fun a => X - C a).prod).coeff n‖ ≤ 1 := by
      cases n with
      | zero => simp
      | succ n => rw [coeff_X_mul]; exact ih hs' n
    have h2 : ‖((C a : E[X]) * (s.map fun a => X - C a).prod).coeff n‖ ≤ 1 := by
      rw [coeff_C_mul, norm_mul]
      exact mul_le_one₀ ha (norm_nonneg _) (ih hs' n)
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 ?_)
    rwa [norm_neg]

theorem exists_root_norm_gt_one (p : ℕ) [Fact p.Prime] {f : ℚ_[p][X]} (hf : f.Monic) {n : ℕ}
    (hn : 1 < ‖f.coeff n‖) : ∃ β : PadicAlgCl p, aeval β f = 0 ∧ 1 < ‖β‖ := by
  by_contra hcon
  push Not at hcon
  set g : (PadicAlgCl p)[X] := f.map (algebraMap ℚ_[p] (PadicAlgCl p)) with hgdef
  have hg : g.Monic := hf.map _
  have hsp := (IsAlgClosed.splits g).eq_prod_roots_of_monic hg
  have hroots : ∀ a ∈ g.roots, ‖a‖ ≤ 1 := fun a ha => by
    have h1 : g.IsRoot a := (mem_roots hg.ne_zero).1 ha
    have h2 : aeval a f = 0 := by
      rw [← aeval_map_algebraMap (PadicAlgCl p) a f, coe_aeval_eq_eval]; exact h1
    exact hcon a h2
  have := coeff_prod_norm_le_one g.roots hroots n
  rw [← hsp, hgdef, coeff_map, PadicAlgCl.norm_extends] at this
  linarith

theorem isIntegral_of_den_one {K : Type*} [Field K] [CharZero K] {b : K} (hb : IsAlgebraic ℚ b)
    (h : ∀ n, ((minpoly ℚ b).coeff n).den = 1) : IsIntegral ℤ b := by
  have hl : minpoly ℚ b ∈ Polynomial.lifts (algebraMap ℤ ℚ) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    exact ⟨((minpoly ℚ b).coeff n).num, by simpa using Rat.coe_int_num_of_den_eq_one (h n)⟩
  obtain ⟨g, hg, -, hm⟩ := lifts_and_degree_eq_and_monic hl (minpoly.monic hb.isIntegral)
  refine ⟨g, hm, ?_⟩
  rw [← aeval_def, ← aeval_map_algebraMap ℚ b g, hg, minpoly.aeval]

theorem exists_padic_embedding {K : Type*} [Field K] [CharZero K] {b : K} (hb : IsAlgebraic ℚ b)
    (hint : ¬ IsIntegral ℤ b) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (τ : ℚ⟮b⟯ →ₐ[ℚ] PadicAlgCl p),
      1 < ‖τ (IntermediateField.AdjoinSimple.gen ℚ b)‖ := by
  have hn : ∃ n, ((minpoly ℚ b).coeff n).den ≠ 1 := by
    by_contra hc
    push Not at hc
    exact hint (isIntegral_of_den_one hb hc)
  obtain ⟨n, hn⟩ := hn
  obtain ⟨p, hpF, hp1⟩ := exists_prime_norm_gt_one hn
  have hmon : ((minpoly ℚ b).map (algebraMap ℚ ℚ_[p])).Monic := (minpoly.monic hb.isIntegral).map _
  have hcoeff : 1 < ‖((minpoly ℚ b).map (algebraMap ℚ ℚ_[p])).coeff n‖ := by
    rwa [coeff_map, eq_ratCast]
  obtain ⟨β, hβ, hβ1⟩ := exists_root_norm_gt_one p hmon hcoeff
  rw [aeval_map_algebraMap] at hβ
  have hmem : β ∈ (minpoly ℚ b).aroots (PadicAlgCl p) :=
    mem_aroots.2 ⟨minpoly.ne_zero hb.isIntegral, hβ⟩
  refine ⟨p, hpF, (IntermediateField.algHomAdjoinIntegralEquiv ℚ hb.isIntegral).symm ⟨β, hmem⟩, ?_⟩
  have h := IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hb.isIntegral
    (K := PadicAlgCl p) ⟨β, hmem⟩
  exact lt_of_lt_of_eq hβ1 (congrArg norm h.symm)

end

end HT.PL

#print axioms HT.PL.exists_padic_embedding
