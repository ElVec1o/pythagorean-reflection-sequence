import HTCriterion
import HTIndepCore

/-!
# Theorem 2.10 (`thm:D`): differential independence
-/

namespace HT

open Polynomial LaurentSeries Filter

noncomputable section

/-- The series `f l` are differentially independent: no nonzero polynomial in the `f l` and their derivatives,
with coefficients in `R[q]`, vanishes. -/
def DiffIndep {ι R : Type*} [CommRing R] (f : ι → PowerSeries R) : Prop :=
  ∀ P : MvPolynomial (ι × ℕ) R[X], P ≠ 0 → evalADEs f P ≠ 0

lemma coeff_pderiv_gen {σ R : Type*} [CommRing R] (N : σ) (P : MvPolynomial σ R) (s : σ →₀ ℕ) :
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

lemma pderiv_ne_zero_gen {σ R : Type*} [CommRing R] [IsDomain R] [CharZero R] {N : σ}
    {P : MvPolynomial σ R} (hN : N ∈ P.vars) : MvPolynomial.pderiv N P ≠ 0 := by
  classical
  obtain ⟨d, hd, hdN⟩ := (MvPolynomial.mem_vars_iff_mem_support N).1 hN
  intro h
  have h1 := coeff_pderiv_gen N P (d - Finsupp.single N 1)
  have hle : Finsupp.single N 1 ≤ d :=
    Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hdN))
  rw [h, MvPolynomial.coeff_zero, tsub_add_cancel_of_le hle] at h1
  rcases mul_eq_zero.1 h1.symm with h2 | h2
  · exact MvPolynomial.mem_support_iff.1 hd h2
  · exact Nat.succ_ne_zero _ (Nat.cast_eq_zero.1 h2)

lemma totalDegree_pderiv_lt_gen {σ R : Type*} [CommRing R] [IsDomain R] [CharZero R] {N : σ}
    {P : MvPolynomial σ R} (hN : N ∈ P.vars) :
    (MvPolynomial.pderiv N P).totalDegree < P.totalDegree := by
  classical
  obtain ⟨s, hs, hs2⟩ : ∃ s ∈ (MvPolynomial.pderiv N P).support,
      (MvPolynomial.pderiv N P).totalDegree = s.sum fun _ e => e := by
    have hne : (MvPolynomial.pderiv N P).support.Nonempty :=
      MvPolynomial.support_nonempty.2 (pderiv_ne_zero_gen hN)
    exact Finset.exists_mem_eq_sup _ hne _
  rw [hs2]
  have h1 : s + Finsupp.single N 1 ∈ P.support := by
    rw [MvPolynomial.mem_support_iff] at hs ⊢
    rw [coeff_pderiv_gen] at hs
    exact left_ne_zero_of_mul hs
  have h2 := MvPolynomial.le_totalDegree h1
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at h2
  omega


variable {O V : Type*} [CommRing O] [CommRing V] [Algebra O V]

lemma exists_num_den_gen {ι : Type*} {ρ : ι → PowerSeries O} {P₁ Q₁ : ι → O[X]}
    (hQ : ∀ l, IsUnit ((Q₁ l).coeff 0)) (h : ∀ l, (Q₁ l : PowerSeries O) * ρ l = P₁ l)
    (S : MvPolynomial (ι × ℕ) O[X]) :
    ∃ d n : O[X], IsUnit (d.coeff 0) ∧ (d : PowerSeries O) * evalADEs ρ S = n := by
  have hsub : ∀ x y : (PUnit : Type)⸨X⸩, x = y := fun x y => by ext
  let ψ : O →+* (PUnit : Type) :=
    { toFun := fun _ => PUnit.unit, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hrel : ∀ l, Rel ψ 0 (ρ l) 0 := fun l => ⟨Q₁ l, P₁ l, hQ l, h l, hsub _ _⟩
  obtain ⟨d, n, hd, h1, -⟩ := Rel.evalADEs hrel S
  exact ⟨d, n, hd, h1⟩

/-- **Theorem 2.10, general form.**  Setting as in `criterion_general`.  For each index `i` there are, at the
point `c t`: a precision `μ i t` to which the expansions of all `f l`, `l ≥ i`, are known; the polar
coefficients of `f i` have valuation at least `n i t ≥ μ i t / 2`, and at least `μ i t` beyond place `m i t`;
those of `f l`, `l > i`, have valuation at least `μ i t`. -/
theorem indep_general [IsDomain O] [CharZero O] (π : O)
    (hsep : ∀ x : O, (∀ n : ℕ, π ^ n ∣ x) → x = 0)
    (v : AddValuation V (WithTop ℝ)) (hv : ∀ x, 0 ≤ v x) (hunit : ∀ x, v x = 0 → IsUnit x)
    (hπ : v (algebraMap O V π) = 1) (hred : ∀ x : O, 0 < v (algebraMap O V x) → π ∣ x)
    {ι : Type*} [LinearOrder ι]
    (f : ι → PowerSeries O) (c : ℕ → V) (hc : ∀ i j, i ≠ j → v (c i - c j) = 0)
    (a : ι → ℕ → ℤ → V) (m : ι → ℕ → ℕ) (μ n : ι → ℕ → ℝ)
    (hexp : ∀ i l, i ≤ l → ∀ t, ExpandsMod π v hv (f l) (c t) (a l t) (μ i t))
    (hm : ∀ i t, 1 ≤ m i t)
    (hn : ∀ i t, ∀ j : ℕ, 1 ≤ j → (n i t : WithTop ℝ) ≤ v (a i t (-(j : ℤ))))
    (hμn : ∀ i t, μ i t ≤ 2 * n i t)
    (hM : ∀ i t, ∀ j : ℕ, m i t < j → (μ i t : WithTop ℝ) ≤ v (a i t (-(j : ℤ))))
    (hreg : ∀ i l, i < l → ∀ t, ∀ j : ℕ, 1 ≤ j → (μ i t : WithTop ℝ) ≤ v (a l t (-(j : ℤ))))
    (hlim : ∀ i, ∀ N α : ℕ, ∀ᶠ t in atTop,
      v (((m i t).ascFactorial N : ℕ) : V) + v (a i t (-(m i t : ℤ))) + ((α : ℝ) : WithTop ℝ) <
        ((μ i t : ℝ) : WithTop ℝ)) :
    DiffIndep f := by
  classical
  by_contra hcon
  unfold DiffIndep at hcon
  push Not at hcon
  -- a nonzero annihilator of least total degree
  have hex : ∃ d, ∃ P : MvPolynomial (ι × ℕ) O[X], P ≠ 0 ∧ evalADEs f P = 0 ∧ P.totalDegree = d := by
    obtain ⟨P, h0, h1⟩ := hcon
    exact ⟨_, P, h0, h1, rfl⟩
  obtain ⟨P, hP0, hPf, hPd⟩ := Nat.find_spec hex
  have hmin : ∀ S : MvPolynomial (ι × ℕ) O[X], S ≠ 0 → S.totalDegree < P.totalDegree →
      evalADEs f S ≠ 0 := by
    intro S hS0 hSd hSf
    rw [hPd] at hSd
    exact Nat.find_min hex hSd ⟨S, hS0, hSf, rfl⟩
  have hvars : P.vars.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    obtain ⟨p, rfl⟩ : ∃ p, P = MvPolynomial.C p := by
      have := MvPolynomial.vars_eq_empty_iff_eq_C.1 h
      exact ⟨_, this⟩
    simp only [evalADEs, MvPolynomial.eval₂_C] at hPf
    have : p = 0 := Polynomial.coe_injective O (by simpa using hPf)
    exact hP0 (by rw [this, map_zero])
  -- the smallest index that occurs, and the highest order of its derivatives
  have hI : (P.vars.image Prod.fst).Nonempty := hvars.image _
  set i₀ := (P.vars.image Prod.fst).min' hI with hi₀
  have hi₀le : ∀ p ∈ P.vars, i₀ ≤ p.1 := fun p hp =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ hp)
  have hO : ((P.vars.filter fun p => p.1 = i₀).image Prod.snd).Nonempty := by
    obtain ⟨p, hp, hp2⟩ := Finset.mem_image.1 ((P.vars.image Prod.fst).min'_mem hI)
    exact ⟨p.2, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hp, hp2⟩)⟩
  set N := ((P.vars.filter fun p => p.1 = i₀).image Prod.snd).max' hO with hNdef
  have hNmem : (i₀, N) ∈ P.vars := by
    obtain ⟨p, hp, hp2⟩ := Finset.mem_image.1 (Finset.max'_mem _ hO)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    have : p = (i₀, N) := Prod.ext h2 hp2
    exact this ▸ h1
  have hN : ∀ p ∈ P.vars, p.1 = i₀ → p.2 ≤ N := fun p hp h =>
    Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hp, h⟩))
  set S := MvPolynomial.pderiv (i₀, N) P with hSdef
  have hSf : evalADEs f S ≠ 0 := hmin S (pderiv_ne_zero_gen hNmem) (totalDegree_pderiv_lt_gen hNmem)
  -- the series with smaller index do not occur; replace them by `0`
  have hSvars : ∀ p ∈ S.vars, i₀ ≤ p.1 := by
    intro p hp
    obtain ⟨d, hd, hdp⟩ := (MvPolynomial.mem_vars_iff_mem_support p).1 hp
    refine hi₀le p ((MvPolynomial.mem_vars_iff_mem_support p).2 ⟨d + Finsupp.single (i₀, N) 1, ?_, ?_⟩)
    · rw [MvPolynomial.mem_support_iff] at hd ⊢
      rw [hSdef, coeff_pderiv_gen] at hd
      exact left_ne_zero_of_mul hd
    · rw [Finsupp.mem_support_iff] at hdp ⊢
      rw [Finsupp.add_apply]; omega
  have hrep : ∀ R : MvPolynomial (ι × ℕ) O[X], (∀ p ∈ R.vars, i₀ ≤ p.1) →
      evalADEs (fun l => if i₀ ≤ l then f l else 0) R = evalADEs f R := by
    intro R hR
    refine MvPolynomial.eval₂_congr _ _ _ ?_
    intro i t hi ht
    beta_reduce
    rw [if_pos (hR i ((MvPolynomial.mem_vars_iff_mem_support i).2 ⟨t, MvPolynomial.mem_support_iff.2 ht, hi⟩))]
  rw [← hrep P hi₀le] at hPf
  rw [← hrep S hSvars] at hSf
  set f' : ι → PowerSeries O := fun l => if i₀ ≤ l then f l else 0 with hf'
  have hexp' : ∀ i l, ExpandsMod π v hv (f' l) (c i) (if i₀ ≤ l then a l i else 0) (μ i₀ i) := by
    intro i l
    simp only [hf']
    split_ifs with h
    · exact hexp i₀ l h i
    · refine ⟨⌈μ i₀ i⌉₊, Nat.le_ceil _, 0, 1, 0, by simp, by simp, fun j => by simp, by simp⟩
  clear hmin
  obtain ⟨α, w, hw, hwπ⟩ := exists_content hsep hSf
  have hπ0 : π ≠ 0 := by
    rintro rfl
    rw [map_zero, v.map_zero] at hπ
    exact absurd hπ (by simp)
  -- the polar size exceeds `α`
  have hsize : ∀ᶠ i in atTop, (α : ℝ) + 1 ≤ n i₀ i ∧ (α : ℝ) + 1 ≤ μ i₀ i := by
    filter_upwards [hlim i₀ 0 (α + 1)] with i hi
    rw [Nat.ascFactorial_zero, Nat.cast_one, v.map_one, zero_add] at hi
    have h1 : ((n i₀ i + ((α + 1 : ℕ) : ℝ) : ℝ) : WithTop ℝ) < ((μ i₀ i : ℝ) : WithTop ℝ) := by
      refine lt_of_le_of_lt ?_ hi
      rw [WithTop.coe_add]
      exact add_le_add_left (hn i₀ i (m i₀ i) (hm i₀ i)) _
    have h2 : n i₀ i + ((α + 1 : ℕ) : ℝ) < μ i₀ i := by exact_mod_cast h1
    have h3 := h2.trans_le (hμn i₀ i)
    push_cast at h2 h3
    have h4 : (0 : ℝ) ≤ α := Nat.cast_nonneg α
    constructor <;> linarith
  -- one good approximation, to fix the generic value
  obtain ⟨d₁, n₁, hS, hn₁⟩ : ∃ d₁ n₁ : O[X],
      PowerSeries.C (π ^ (α + 1)) ∣ (d₁ : PowerSeries O) * evalADEs f' S -
        PowerSeries.C (π ^ α) * (n₁ : PowerSeries O) ∧ ¬ Polynomial.C π ∣ n₁ := by
    obtain ⟨i, -, hi⟩ := hsize.exists
    have hρ' : ∀ l, ∃ ρ : PowerSeries O, PowerSeries.C (π ^ (α + 1)) ∣ ρ - f' l ∧
        ∃ P₁ Q₁ : O[X], IsUnit (Q₁.coeff 0) ∧ (Q₁ : PowerSeries O) * ρ = P₁ := by
      intro l
      obtain ⟨k, hk, P₁, Q₁, -, hQ, hdiv, -⟩ := hexp' i l
      have hkα : α + 1 ≤ k := by
        have : ((α + 1 : ℕ) : ℝ) ≤ k := by push_cast; linarith
        exact_mod_cast this
      obtain ⟨ρ, h1, h2⟩ := exists_quotient hQ hdiv
      refine ⟨ρ, (map_dvd PowerSeries.C (pow_dvd_pow π hkα)).trans ?_, P₁, Q₁, hQ, h1⟩
      rw [← neg_sub]; exact (dvd_neg).2 h2
    choose ρ hρf P₁ Q₁ hQ hρ using hρ'
    obtain ⟨d, n', hd, hdn⟩ := exists_num_den_gen hQ hρ S
    obtain ⟨e, he⟩ := evalADEs_congr hρf S
    have hn' : (n' : PowerSeries O) =
        PowerSeries.C (π ^ α) * ((d : PowerSeries O) * w + PowerSeries.C π * (d * e)) := by
      rw [← hdn, show evalADEs ρ S = evalADEs f' S + PowerSeries.C (π ^ (α + 1)) * e by rw [← he]; ring,
        hw, pow_succ, map_mul]
      ring
    have hdvd : Polynomial.C (π ^ α) ∣ n' := by
      rw [Polynomial.C_dvd_iff_dvd_coeff]
      intro l
      rw [← Polynomial.coeff_coe, hn', PowerSeries.coeff_C_mul]
      exact dvd_mul_right _ _
    obtain ⟨n₁, rfl⟩ := hdvd
    rw [Polynomial.coe_mul, Polynomial.coe_C] at hn'
    have hC0 : (PowerSeries.C (π ^ α) : PowerSeries O) ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ PowerSeries.C_injective]
      exact pow_ne_zero _ hπ0
    have hn₁ := mul_left_cancel₀ hC0 hn'
    refine ⟨d, n₁, ?_, ?_⟩
    · refine ⟨-(d * e), ?_⟩
      rw [hn₁, hw, pow_succ, map_mul]
      ring
    · rintro ⟨n₂, rfl⟩
      apply hwπ
      have hdu : IsUnit (d : PowerSeries O) := by
        rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe]; exact hd
      refine (hdu.dvd_mul_left).1 ⟨(n₂ : PowerSeries O) - d * e, ?_⟩
      rw [Polynomial.coe_mul, Polynomial.coe_C] at hn₁
      rw [mul_sub, hn₁]; ring
  -- a point where everything holds
  obtain ⟨i, hi1, hi2, hi3⟩ :=
    ((eventually_unit_value π v hv hred hn₁ hc).and (hsize.and (hlim i₀ N α))).exists
  have := point_bound' π v hv hunit hπ i₀ hN hPf hS hi1 (hexp' i) (hm i₀ i) (n := n i₀ i)
    (by simpa using hn i₀ i) (hμn i₀ i) (by simpa using hM i₀ i) (fun l hl j hj => by
      split_ifs with h
      · exact hreg i₀ l (lt_of_le_of_ne h (Ne.symm hl)) i j hj
      · simp) hi2.1 hi2.2
  rw [if_pos le_rfl] at this
  exact absurd hi3 (not_lt.2 this)

/-- **Theorem 2.10** (`thm:D`).  At the point `c t` the series `f i` has the data `m i t`, `κ i t`, `M i t` of
Theorem A and polar size at least `n i t`; `μ i t` is any number at most `M i t`, `2 n i t`, and `n l t` for all
`l > i` (the paper takes the minimum), and `μ_i - κ_i - ℓ(m_i) → ∞` for every `i`. -/
theorem theoremD [IsDomain O] [CharZero O] (π : O)
    (hsep : ∀ x : O, (∀ n : ℕ, π ^ n ∣ x) → x = 0) (p : ℕ) [CharP (O ⧸ Ideal.span {π}) p]
    (v : AddValuation V (WithTop ℝ)) (hv : ∀ x, 0 ≤ v x) (hunit : ∀ x, v x = 0 → IsUnit x)
    (hπ : v (algebraMap O V π) = 1) (hred : ∀ x : O, 0 < v (algebraMap O V x) → π ∣ x)
    {ι : Type*} [LinearOrder ι]
    (f : ι → PowerSeries O) (c : ℕ → V) (hc : ∀ i j, i ≠ j → v (c i - c j) = 0)
    (a : ι → ℕ → ℤ → V) (m : ι → ℕ → ℕ) (κ M n μ : ι → ℕ → ℝ)
    (hexp : ∀ i l, i ≤ l → ∀ t, ExpandsMod π v hv (f l) (c t) (a l t) (μ i t))
    (hm : ∀ i t, 1 ≤ m i t)
    (hκ : ∀ i t, v (a i t (-(m i t : ℤ))) = κ i t)
    (hM : ∀ i t, ∀ j : ℕ, m i t < j → (M i t : WithTop ℝ) ≤ v (a i t (-(j : ℤ))))
    (hn : ∀ i t, ∀ j : ℕ, 1 ≤ j → (n i t : WithTop ℝ) ≤ v (a i t (-(j : ℤ))))
    (hμM : ∀ i t, μ i t ≤ M i t) (hμn : ∀ i t, μ i t ≤ 2 * n i t)
    (hμl : ∀ i l, i < l → ∀ t, μ i t ≤ n l t)
    (hlim : ∀ i, Tendsto (fun t => μ i t - κ i t - ell v p (m i t)) atTop atTop) :
    DiffIndep f := by
  refine indep_general π hsep v hv hunit hπ hred f c hc a m μ n hexp hm hn hμn
    (fun i t j hj => le_trans (by exact_mod_cast hμM i t) (hM i t j hj))
    (fun i l hl t j hj => le_trans (by exact_mod_cast hμl i l hl t) (hn l t j hj)) ?_
  intro i N α
  obtain ⟨C, hC⟩ := v_asc_le π v hv hsep hπ hred p N
  filter_upwards [(hlim i).eventually_gt_atTop (C + α)] with t ht
  rw [hκ i t]
  calc _ ≤ ((C + ell v p (m i t) : ℝ) : WithTop ℝ) + κ i t + ((α : ℝ) : WithTop ℝ) := by
        gcongr
        exact hC _ (hm i t)
    _ = ((C + ell v p (m i t) + κ i t + α : ℝ) : WithTop ℝ) := by push_cast; rfl
    _ < _ := by
        rw [WithTop.coe_lt_coe]
        linarith

end

end HT
#print axioms HT.theoremD
