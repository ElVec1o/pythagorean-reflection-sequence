import HTCore
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Order.Filter.AtTopBot.Field

/-!
# The general differential-transcendence criterion (Theorems A and A')
-/

namespace HT

open Polynomial LaurentSeries Filter

noncomputable section

/-- `f` satisfies no algebraic differential equation: no nonzero polynomial in `f, f', f'', …` with
coefficients in `R[q]` vanishes.  Order `0` is included, so `f` is in particular transcendental over
`R[q]`.  (See `HTTransfer.lean` for coefficients in the fraction field.) -/
def Hypertranscendental {R : Type*} [CommRing R] (f : PowerSeries R) : Prop :=
  ∀ P : MvPolynomial ℕ R[X], P ≠ 0 → evalADE f P ≠ 0

/-! ### Partial derivatives and degrees -/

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

/-! ### The generic value (Lemma 3) -/

variable {O V : Type*} [CommRing O] [CommRing V] [Algebra O V]

/-- A nonzero power series is `π^α w` with `π ∤ w`, when `⋂ π^n O = 0`. -/
lemma exists_content [IsDomain O] {π : O} (hsep : ∀ x : O, (∀ n : ℕ, π ^ n ∣ x) → x = 0)
    {g : PowerSeries O} (hg : g ≠ 0) :
    ∃ (α : ℕ) (w : PowerSeries O), g = PowerSeries.C (π ^ α) * w ∧ ¬ PowerSeries.C π ∣ w := by
  classical
  have hex : ∃ n : ℕ, ¬ PowerSeries.C (π ^ n) ∣ g := by
    by_contra hcon
    push Not at hcon
    apply hg
    ext i
    rw [map_zero]
    refine hsep _ fun n => ?_
    obtain ⟨w, hw⟩ := hcon n
    rw [hw, PowerSeries.coeff_C_mul]
    exact dvd_mul_right _ _
  have h0 : Nat.find hex ≠ 0 := by
    intro h
    have := Nat.find_spec hex
    rw [h] at this
    simp at this
  obtain ⟨α, hα⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have h1 : PowerSeries.C (π ^ α) ∣ g := by
    by_contra h
    have := Nat.find_min' hex h
    omega
  obtain ⟨w, hw⟩ := h1
  refine ⟨α, w, hw, ?_⟩
  rintro ⟨w', rfl⟩
  apply Nat.find_spec hex
  rw [hα]
  exact ⟨w', by rw [hw, pow_succ, map_mul]; ring⟩

/-- The maximal ideal `{v > 0}`. -/
def maxId (v : AddValuation V (WithTop ℝ)) (hv : ∀ x, 0 ≤ v x) : Ideal V where
  carrier := {x | 0 < v x}
  zero_mem' := by simp
  add_mem' := fun hx hy => v.map_lt_add hx hy
  smul_mem' := fun z x hx => by
    simp only [Set.mem_setOf_eq, smul_eq_mul, v.map_mul] at hx ⊢
    exact lt_of_lt_of_le hx (le_add_of_nonneg_left (hv z))

lemma maxId_prime (v : AddValuation V (WithTop ℝ)) (hv : ∀ x, 0 ≤ v x) : (maxId v hv).IsPrime := by
  refine ⟨fun h => ?_, fun {x y} hxy => ?_⟩
  · have h1 : (1 : V) ∈ maxId v hv := h ▸ Submodule.mem_top
    have h2 : 0 < v (1 : V) := h1
    rw [v.map_one] at h2
    exact lt_irrefl _ h2
  · by_contra hcon
    push Not at hcon
    have hx : v x = 0 := le_antisymm (not_lt.1 hcon.1) (hv x)
    have hy : v y = 0 := le_antisymm (not_lt.1 hcon.2) (hv y)
    have h2 : 0 < v (x * y) := hxy
    rw [v.map_mul, hx, hy, add_zero] at h2
    exact lt_irrefl _ h2

/-- A polynomial not divisible by `π` takes values of valuation `0` at all but finitely many of a
sequence of points with pairwise distinct reductions. -/
lemma eventually_unit_value (π : O) (v : AddValuation V (WithTop ℝ)) (hv : ∀ x, 0 ≤ v x)
    (hred : ∀ x : O, 0 < v (algebraMap O V x) → π ∣ x)
    {n₁ : O[X]} (hn₁ : ¬ Polynomial.C π ∣ n₁)
    {c : ℕ → V} (hc : ∀ i j, i ≠ j → v (c i - c j) = 0) :
    ∀ᶠ i in atTop, v (n₁.eval₂ (algebraMap O V) (c i)) = 0 := by
  classical
  have := maxId_prime v hv
  set φ : O →+* V ⧸ maxId v hv := (Ideal.Quotient.mk _).comp (algebraMap O V) with hφ
  have hq : n₁.map φ ≠ 0 := by
    intro h
    apply hn₁
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    apply hred
    have h1 := congrArg (fun p => Polynomial.coeff p i) h
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, hφ, RingHom.comp_apply] at h1
    exact Ideal.Quotient.eq_zero_iff_mem.1 h1
  have hinj : Function.Injective fun i => Ideal.Quotient.mk (maxId v hv) (c i) := by
    intro i j hij
    by_contra hne
    have h1 : 0 < v (c i - c j) := Ideal.Quotient.eq.1 hij
    rw [hc i j hne] at h1
    exact lt_irrefl _ h1
  have hfin : {i | ¬ v (n₁.eval₂ (algebraMap O V) (c i)) = 0}.Finite := by
    refine Set.Finite.subset (((n₁.map φ).roots.toFinset.finite_toSet).preimage hinj.injOn) ?_
    intro i hi
    have hi' : 0 < v (n₁.eval₂ (algebraMap O V) (c i)) :=
      lt_of_le_of_ne (hv _) (fun h => hi h.symm)
    simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset]
    rw [Polynomial.mem_roots hq, Polynomial.IsRoot, Polynomial.eval_map, hφ,
      ← Polynomial.hom_eval₂]
    exact Ideal.Quotient.eq_zero_iff_mem.2 hi'
  have := hfin.compl_mem_cofinite
  rw [Nat.cofinite_eq_atTop] at this
  filter_upwards [this] with i hi
  simpa using hi

/-- Rational functions are stable under differential polynomials (integral form). -/
lemma exists_num_den {ρ : PowerSeries O} {P₁ Q₁ : O[X]} (hQ : IsUnit (Q₁.coeff 0))
    (h : (Q₁ : PowerSeries O) * ρ = P₁) (S : MvPolynomial ℕ O[X]) :
    ∃ d n : O[X], IsUnit (d.coeff 0) ∧ (d : PowerSeries O) * evalADE ρ S = n := by
  have hsub : ∀ x y : (PUnit : Type)⸨X⸩, x = y := fun x y => by ext
  let ψ : O →+* (PUnit : Type) :=
    { toFun := fun _ => PUnit.unit, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hrel : Rel ψ 0 ρ 0 := ⟨Q₁, P₁, hQ, h, hsub _ _⟩
  obtain ⟨d, n, hd, h1, -⟩ := hrel.evalADE S
  exact ⟨d, n, hd, h1⟩

/-! ### The criterion, general form -/

/-- **Criterion, general form.**  `O` is a domain of characteristic zero, `π ∈ O` with `⋂ π^n O = 0`;
`V ⊇ O` carries a valuation as in `HTCore`, with `{x ∈ O : v x > 0} = π O`.  The points `c i ∈ V` have
pairwise distinct reductions.  At `c i` the expansion of `f` is known modulo `π^μ`,
`μ = min(M, 2n)`; its polar coefficients have valuation at least `n`, those beyond place `m` at least `M`;
and `μ - v(a_{-m}) - v(m(m+1)⋯(m+N-1)) → ∞` for each `N`.  Then `f` satisfies no ADE. -/
theorem criterion_general [IsDomain O] [CharZero O] (π : O)
    (hsep : ∀ x : O, (∀ n : ℕ, π ^ n ∣ x) → x = 0)
    (v : AddValuation V (WithTop ℝ)) (hv : ∀ x, 0 ≤ v x) (hunit : ∀ x, v x = 0 → IsUnit x)
    (hπ : v (algebraMap O V π) = 1) (hred : ∀ x : O, 0 < v (algebraMap O V x) → π ∣ x)
    (f : PowerSeries O) (c : ℕ → V) (hc : ∀ i j, i ≠ j → v (c i - c j) = 0)
    (a : ℕ → ℤ → V) (m : ℕ → ℕ) (M n : ℕ → ℝ)
    (hexp : ∀ i, ExpandsMod π v hv f (c i) (a i) (min (M i) (2 * n i)))
    (hm : ∀ i, 1 ≤ m i)
    (hn : ∀ i, ∀ j : ℕ, 1 ≤ j → (n i : WithTop ℝ) ≤ v (a i (-(j : ℤ))))
    (hM : ∀ i, ∀ j : ℕ, m i < j → (M i : WithTop ℝ) ≤ v (a i (-(j : ℤ))))
    (hlim : ∀ N α : ℕ, ∀ᶠ i in atTop,
      v (((m i).ascFactorial N : ℕ) : V) + v (a i (-(m i : ℤ))) + ((α : ℝ) : WithTop ℝ) <
        ((min (M i) (2 * n i) : ℝ) : WithTop ℝ)) :
    Hypertranscendental f := by
  classical
  by_contra hcon
  unfold Hypertranscendental at hcon
  push Not at hcon
  -- a nonzero annihilator of least total degree
  have hex : ∃ d, ∃ P : MvPolynomial ℕ O[X], P ≠ 0 ∧ evalADE f P = 0 ∧ P.totalDegree = d := by
    obtain ⟨P, h0, h1⟩ := hcon
    exact ⟨_, P, h0, h1, rfl⟩
  obtain ⟨P, hP0, hPf, hPd⟩ := Nat.find_spec hex
  have hmin : ∀ S : MvPolynomial ℕ O[X], S ≠ 0 → S.totalDegree < P.totalDegree →
      evalADE f S ≠ 0 := by
    intro S hS0 hSd hSf
    rw [hPd] at hSd
    exact Nat.find_min hex hSd ⟨S, hS0, hSf, rfl⟩
  have hvars : P.vars.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    obtain ⟨p, rfl⟩ : ∃ p, P = MvPolynomial.C p := by
      have := MvPolynomial.vars_eq_empty_iff_eq_C.1 h
      exact ⟨_, this⟩
    simp only [evalADE, MvPolynomial.eval₂_C] at hPf
    have : p = 0 := Polynomial.coe_injective O (by simpa using hPf)
    exact hP0 (by rw [this, map_zero])
  set N := P.vars.max' hvars with hNdef
  have hNmem : N ∈ P.vars := P.vars.max'_mem hvars
  have hN : ∀ j ∈ P.vars, j ≤ N := fun j hj => P.vars.le_max' j hj
  set S := MvPolynomial.pderiv N P with hSdef
  have hSf : evalADE f S ≠ 0 := hmin S (pderiv_ne_zero hNmem) (totalDegree_pderiv_lt hNmem)
  obtain ⟨α, w, hw, hwπ⟩ := exists_content hsep hSf
  have hπ0 : π ≠ 0 := by
    rintro rfl
    rw [map_zero, v.map_zero] at hπ
    exact absurd hπ (by simp)
  -- the polar size exceeds `α`
  have hsize : ∀ᶠ i in atTop, (α : ℝ) + 1 ≤ n i ∧ (α : ℝ) + 1 ≤ min (M i) (2 * n i) := by
    filter_upwards [hlim 0 (α + 1)] with i hi
    rw [Nat.ascFactorial_zero, Nat.cast_one, v.map_one, zero_add] at hi
    have h1 : ((n i + ((α + 1 : ℕ) : ℝ) : ℝ) : WithTop ℝ) <
        ((min (M i) (2 * n i) : ℝ) : WithTop ℝ) := by
      refine lt_of_le_of_lt ?_ hi
      rw [WithTop.coe_add]
      exact add_le_add_left (hn i (m i) (hm i)) _
    have h2 : n i + ((α + 1 : ℕ) : ℝ) < min (M i) (2 * n i) := by exact_mod_cast h1
    have h3 := h2.trans_le (min_le_right _ _)
    push_cast at h2 h3
    have h4 : (0 : ℝ) ≤ α := Nat.cast_nonneg α
    constructor <;> linarith
  -- one good approximation, to fix the generic value
  obtain ⟨d₁, n₁, hS, hn₁⟩ : ∃ d₁ n₁ : O[X],
      PowerSeries.C (π ^ (α + 1)) ∣ (d₁ : PowerSeries O) * evalADE f S -
        PowerSeries.C (π ^ α) * (n₁ : PowerSeries O) ∧ ¬ Polynomial.C π ∣ n₁ := by
    obtain ⟨i, -, hi⟩ := hsize.exists
    obtain ⟨k, hk, P₁, Q₁, -, hQ, hdiv, -⟩ := hexp i
    have hkα : α + 1 ≤ k := by
      have : ((α + 1 : ℕ) : ℝ) ≤ k := by push_cast; linarith
      exact_mod_cast this
    have hQu : IsUnit (Q₁ : PowerSeries O) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe]; exact hQ
    obtain ⟨ρ, hρ⟩ : ∃ ρ : PowerSeries O, (Q₁ : PowerSeries O) * ρ = P₁ := by
      obtain ⟨u, hu⟩ := hQu
      exact ⟨↑u⁻¹ * P₁, by rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]⟩
    have hρf : PowerSeries.C (π ^ (α + 1)) ∣ ρ - f := by
      have h1 : PowerSeries.C (π ^ k) ∣ (Q₁ : PowerSeries O) * (ρ - f) := by
        have := (dvd_neg).2 hdiv
        convert this using 1
        rw [mul_sub, hρ]; ring
      exact (map_dvd (PowerSeries.C) (pow_dvd_pow π hkα)).trans ((hQu.dvd_mul_left).1 h1)
    obtain ⟨d, n', hd, hdn⟩ := exists_num_den hQ hρ S
    obtain ⟨e, he⟩ := evalADE_congr hρf S
    have hn' : (n' : PowerSeries O) =
        PowerSeries.C (π ^ α) * ((d : PowerSeries O) * w + PowerSeries.C π * (d * e)) := by
      rw [← hdn, show evalADE ρ S = evalADE f S + PowerSeries.C (π ^ (α + 1)) * e by rw [← he]; ring,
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
    ((eventually_unit_value π v hv hred hn₁ hc).and (hsize.and (hlim N α))).exists
  have := point_bound π v hv hunit hπ hN hPf hS hi1 (hexp i) (hm i) (hn i) (min_le_right _ _)
    (fun j hj => le_trans (by exact_mod_cast min_le_left _ _) (hM i j hj)) hi2.1 hi2.2
  exact absurd hi3 (not_lt.2 this)

/-! ### Valuations of integers -/

section Ell

variable (π : O) (v : AddValuation V (WithTop ℝ)) (hv : ∀ x, 0 ≤ v x)

/-- `ℓ(m) = v(p) ⌊log_p(m+1)⌋` for residue characteristic `p > 0`, and `0` for `p = 0`.  The paper has
`log_p` without the floor; the two differ by at most `v(p)`, which does not matter for limits. -/
def ell (v : AddValuation V (WithTop ℝ)) (p m : ℕ) : ℝ :=
  if p = 0 then 0 else (v (p : V)).untopD 0 * (Nat.log p (m + 1) : ℝ)

include hv in
lemma v_nat_of_not_dvd (hred : ∀ x : O, 0 < v (algebraMap O V x) → π ∣ x) {p : ℕ}
    [CharP (O ⧸ Ideal.span {π}) p] {n : ℕ} (hn : ¬ p ∣ n) : v (n : V) = 0 := by
  by_contra h
  apply hn
  rw [← CharP.cast_eq_zero_iff (O ⧸ Ideal.span {π}) p n]
  have h1 : 0 < v (algebraMap O V (n : O)) := by
    rw [map_natCast]; exact lt_of_le_of_ne (hv _) (Ne.symm h)
  have := hred _ h1
  rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {π})), Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton]
  exact this

include hv in
/-- (2.3): `v(m(m+1)⋯(m+N-1)) ≤ const(N) + ℓ(m)`. -/
lemma v_asc_le [IsDomain O] [CharZero O] (hsep : ∀ x : O, (∀ n : ℕ, π ^ n ∣ x) → x = 0)
    (hπ : v (algebraMap O V π) = 1)
    (hred : ∀ x : O, 0 < v (algebraMap O V x) → π ∣ x) (p : ℕ)
    [CharP (O ⧸ Ideal.span {π}) p] (N : ℕ) :
    ∃ C : ℝ, ∀ m : ℕ, 1 ≤ m → v ((m.ascFactorial N : ℕ) : V) ≤ ((C + ell v p m : ℝ) : WithTop ℝ) := by
  -- every nonzero integer has finite valuation
  have hfinO : ∀ x : O, x ≠ 0 → v (algebraMap O V x) ≠ ⊤ := by
    intro x hx
    have hπ0 : ∃ b : ℕ, ∃ u, x = π ^ b * u ∧ ¬ π ∣ u := by
      have hg : (PowerSeries.C x : PowerSeries O) ≠ 0 := by
        rwa [Ne, map_eq_zero_iff _ PowerSeries.C_injective]
      obtain ⟨b, w, h1, h2⟩ := exists_content hsep hg
      refine ⟨b, PowerSeries.coeff 0 w, ?_, ?_⟩
      · have := congrArg (PowerSeries.coeff 0) h1
        rwa [PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_C] at this
      · rintro ⟨u, hu⟩
        have hπ1 : π ≠ 0 := by
          rintro rfl
          rw [map_zero, v.map_zero] at hπ
          exact absurd hπ (by simp)
        apply h2
        refine ⟨PowerSeries.C u, ?_⟩
        ext i
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · rw [hu, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_C]
        · have h3 := congrArg (PowerSeries.coeff i) h1
          rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C, if_neg (by omega)] at h3
          have h4 := (mul_eq_zero.1 h3.symm).resolve_left (pow_ne_zero _ hπ1)
          rw [h4, PowerSeries.coeff_C_mul, PowerSeries.coeff_C, if_neg (by omega), mul_zero]
    obtain ⟨b, u, rfl, hu⟩ := hπ0
    have hu0 : v (algebraMap O V u) = 0 := by
      by_contra h
      exact hu (hred u (lt_of_le_of_ne (hv _) (Ne.symm h)))
    rw [map_mul, v.map_mul, v_natPow π v hπ, hu0, add_zero]
    exact WithTop.coe_ne_top
  have hfin : ∀ x : ℕ, x ≠ 0 → v (x : V) ≠ ⊤ := by
    intro x hx
    rw [← map_natCast (algebraMap O V)]
    exact hfinO _ (Nat.cast_ne_zero.2 hx)
  obtain ⟨F, hF⟩ := WithTop.ne_top_iff_exists.1 (hfin _ (Nat.factorial_ne_zero N))
  have hasc : ∀ m, 1 ≤ m → v ((m.ascFactorial N : ℕ) : V) =
      F + v (((m + N - 1).choose N : ℕ) : V) := by
    intro m hm
    rw [Nat.ascFactorial_eq_factorial_mul_choose', Nat.cast_mul, v.map_mul, hF]
  have hchoose : ∀ m, 1 ≤ m → (m + N - 1).choose N ≠ 0 := fun m hm =>
    (Nat.choose_pos (by omega)).ne'
  by_cases hp0 : p = 0
  · subst hp0
    refine ⟨F, fun m hm => ?_⟩
    have h1 : ¬ 0 ∣ (m + N - 1).choose N := fun h => hchoose m hm (Nat.zero_dvd.1 h)
    rw [hasc m hm, v_nat_of_not_dvd π v hv hred h1]
    simp [ell]
  · -- `p` is prime
    have hprime : p.Prime := by
      have hsp : (Ideal.span {π}).IsPrime := by
        have h1 := maxId_prime v hv
        have h2 : Ideal.span {π} = (maxId v hv).comap (algebraMap O V) := by
          ext x
          rw [Ideal.mem_span_singleton, Ideal.mem_comap]
          constructor
          · rintro ⟨y, rfl⟩
            rw [map_mul]
            refine Ideal.mul_mem_right _ _ ?_
            change 0 < v (algebraMap O V π)
            rw [hπ]; exact zero_lt_one
          · exact fun h => hred x h
        rw [h2]; exact Ideal.comap_isPrime _ _
      exact (CharP.char_is_prime_or_zero (O ⧸ Ideal.span {π}) p).resolve_right hp0
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (hfin p hp0)
    have hr0 : 0 ≤ r := by
      have := hv (p : V)
      rw [← hr] at this
      exact_mod_cast this
    refine ⟨F + r * (Nat.log p (N + 1) + 1 : ℝ), fun m hm => ?_⟩
    rw [hasc m hm]
    set B := (m + N - 1).choose N with hB
    have hfac : v (B : V) = ((B.factorization p * r : ℝ) : WithTop ℝ) := by
      conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self B p]
      rw [Nat.cast_mul, v.map_mul,
        v_nat_of_not_dvd π v hv hred (Nat.not_dvd_ordCompl hprime (hchoose m hm)), add_zero,
        Nat.cast_pow, v.map_pow, ← hr]
      norm_cast
      simp
    have hlog : B.factorization p ≤ Nat.log p (m + 1) + (Nat.log p (N + 1) + 1) := by
      refine Nat.factorization_choose_le_log.trans ?_
      have h2 := Nat.lt_pow_succ_log_self hprime.one_lt (m + 1)
      have h3 := Nat.lt_pow_succ_log_self hprime.one_lt (N + 1)
      have h4 : m + N - 1 < p ^ (Nat.log p (m + 1) + (Nat.log p (N + 1) + 1) + 1) := by
        calc m + N - 1 < (m + 1) * (N + 1) := by
              have : (m + 1) * (N + 1) = m * N + m + N + 1 := by ring
              omega
          _ ≤ p ^ (Nat.log p (m + 1) + 1) * p ^ (Nat.log p (N + 1) + 1) :=
              Nat.mul_le_mul h2.le h3.le
          _ = _ := by rw [← pow_add]; congr 1; ring
      exact Nat.lt_succ_iff.1 (Nat.log_lt_of_lt_pow' (by omega) h4)
    rw [hfac, ← WithTop.coe_add, WithTop.coe_le_coe]
    have h5 : ell v p m = r * (Nat.log p (m + 1) : ℝ) := by
      rw [ell, if_neg hp0, ← hr]; rfl
    rw [h5]
    have h6 : (B.factorization p : ℝ) ≤ Nat.log p (m + 1) + (Nat.log p (N + 1) + 1) := by
      exact_mod_cast hlog
    nlinarith [mul_le_mul_of_nonneg_right h6 hr0]

end Ell

/-! ### Theorem A -/

/-- **Theorem A**, for a pair `(O, π)` with `⋂ π^n O = 0` and `πO = {v > 0} ∩ O` (for a discrete
valuation ring both hold: `theoremA`).  `p` is the characteristic of `O/π`. -/
theorem theoremA_general [IsDomain O] [CharZero O] (π : O)
    (hsep : ∀ x : O, (∀ n : ℕ, π ^ n ∣ x) → x = 0) (p : ℕ) [CharP (O ⧸ Ideal.span {π}) p]
    (v : AddValuation V (WithTop ℝ)) (hv : ∀ x, 0 ≤ v x) (hunit : ∀ x, v x = 0 → IsUnit x)
    (hπ : v (algebraMap O V π) = 1) (hred : ∀ x : O, 0 < v (algebraMap O V x) → π ∣ x)
    (f : PowerSeries O) (c : ℕ → V) (hc : ∀ i j, i ≠ j → v (c i - c j) = 0)
    (a : ℕ → ℤ → V) (m : ℕ → ℕ) (κ M n : ℕ → ℝ)
    (hexp : ∀ i, ExpandsMod π v hv f (c i) (a i) (min (M i) (2 * n i)))
    (hm : ∀ i, 1 ≤ m i)
    (hκ : ∀ i, v (a i (-(m i : ℤ))) = κ i)
    (hM : ∀ i, ∀ j : ℕ, m i < j → (M i : WithTop ℝ) ≤ v (a i (-(j : ℤ))))
    (hn : ∀ i, ∀ j : ℕ, 1 ≤ j → (n i : WithTop ℝ) ≤ v (a i (-(j : ℤ))))
    (hlim : Tendsto (fun i => min (M i) (2 * n i) - κ i - ell v p (m i)) atTop atTop) :
    Hypertranscendental f := by
  refine criterion_general π hsep v hv hunit hπ hred f c hc a m M n hexp hm hn hM ?_
  intro N α
  obtain ⟨C, hC⟩ := v_asc_le π v hv hsep hπ hred p N
  filter_upwards [hlim.eventually_gt_atTop (C + α)] with i hi
  rw [hκ i]
  calc _ ≤ ((C + ell v p (m i) : ℝ) : WithTop ℝ) + κ i + ((α : ℝ) : WithTop ℝ) := by
        gcongr
        exact hC _ (hm i)
    _ = ((C + ell v p (m i) + κ i + α : ℝ) : WithTop ℝ) := by push_cast; rfl
    _ < _ := by
        rw [WithTop.coe_lt_coe]
        linarith

lemma dvr_sep [IsDomain O] [IsDiscreteValuationRing O] {π : O} (hirr : Irreducible π) (x : O)
    (h : ∀ n : ℕ, π ^ n ∣ x) : x = 0 := by
  by_contra hx
  obtain ⟨n, hn⟩ := FiniteMultiplicity.of_not_isUnit hirr.not_isUnit hx
  exact hn (h _)

lemma dvr_red [IsDomain O] [IsDiscreteValuationRing O] {π : O} (hirr : Irreducible π)
    (v : AddValuation V (WithTop ℝ)) (hv : ∀ x, 0 ≤ v x) (x : O)
    (h : 0 < v (algebraMap O V x)) : π ∣ x := by
  by_contra hx
  have hxu : IsUnit x := by
    by_contra hnu
    have h1 : x ∈ IsLocalRing.maximalIdeal O := (IsLocalRing.mem_maximalIdeal x).2 hnu
    rw [hirr.maximalIdeal_eq, Ideal.mem_span_singleton] at h1
    exact hx h1
  obtain ⟨y, hy⟩ := hxu.exists_right_inv
  have h2 : v (algebraMap O V x) + v (algebraMap O V y) = 0 := by
    rw [← v.map_mul, ← map_mul, hy, map_one, v.map_one]
  have h3 : v (algebraMap O V x) ≤ 0 := by
    rw [← h2]; exact le_add_of_nonneg_right (hv _)
  exact absurd h (not_lt.2 h3)

/-- **Theorem A.**  `O` is a discrete valuation ring of characteristic `0` (completeness is not needed),
`π` a uniformiser, `p ≥ 0` the residue characteristic, `V ⊇ O` a ring with a valuation extending that of
`O` whose elements of valuation `0` are units (e.g. the integers of the algebraic closure of `K`, which
contain the points in all finite extensions).  Conditions (2.1), (2.2) are `hκ`, `hM`, `hlim`; `n i` is any
lower bound for the polar coefficients, so in particular the polar size `n_c(f)`. -/
theorem theoremA [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] (π : O) (hirr : Irreducible π)
    (p : ℕ) [CharP (O ⧸ Ideal.span {π}) p]
    (v : AddValuation V (WithTop ℝ)) (hv : ∀ x, 0 ≤ v x) (hunit : ∀ x, v x = 0 → IsUnit x)
    (hπ : v (algebraMap O V π) = 1)
    (f : PowerSeries O) (c : ℕ → V) (hc : ∀ i j, i ≠ j → v (c i - c j) = 0)
    (a : ℕ → ℤ → V) (m : ℕ → ℕ) (κ M n : ℕ → ℝ)
    (hexp : ∀ i, ExpandsMod π v hv f (c i) (a i) (min (M i) (2 * n i)))
    (hm : ∀ i, 1 ≤ m i)
    (hκ : ∀ i, v (a i (-(m i : ℤ))) = κ i)
    (hM : ∀ i, ∀ j : ℕ, m i < j → (M i : WithTop ℝ) ≤ v (a i (-(j : ℤ))))
    (hn : ∀ i, ∀ j : ℕ, 1 ≤ j → (n i : WithTop ℝ) ≤ v (a i (-(j : ℤ))))
    (hlim : Tendsto (fun i => min (M i) (2 * n i) - κ i - ell v p (m i)) atTop atTop) :
    Hypertranscendental f :=
  theoremA_general π (dvr_sep hirr) p v hv hunit hπ (dvr_red hirr v hv) f c hc a m κ M n hexp hm hκ hM
    hn hlim

/-! ### Theorem A' -/

/-- Coarsening of the precision. -/
lemma ExpandsMod.mono {π : O} {v : AddValuation V (WithTop ℝ)} {hv : ∀ x, 0 ≤ v x}
    {f : PowerSeries O} {c : V} {a : ℤ → V} {μ μ' : ℝ} (h : μ' ≤ μ)
    (hexp : ExpandsMod π v hv f c a μ) : ExpandsMod π v hv f c a μ' := by
  obtain ⟨k, hk, P, Q, y, hQ, hdiv, hy, hQy⟩ := hexp
  have hle : lvl v hv μ ≤ lvl v hv μ' := fun x hx =>
    le_trans (by exact_mod_cast h) ((lvl_mem v hv).1 hx)
  let θ : V ⧸ lvl v hv μ →+* V ⧸ lvl v hv μ' := Ideal.Quotient.factor hle
  refine ⟨k, h.trans hk, P, Q, y.map θ, hQ, hdiv, fun j => ?_, ?_⟩
  · change θ (y.coeff j) = _
    rw [hy]; rfl
  · have h1 := congrArg (fun z : (V ⧸ lvl v hv μ)⸨X⸩ => z.map θ) hQy
    simp only [map_mul_laurent, xpand_map] at h1
    exact h1

/-- **Theorem A'** (bounded order, no residue computation), general form.  Beyond the place `Δ`,
independent of the point, the polar coefficients have valuation at least `M i`; `n i` is the polar size;
`min(M, 2n) - n → ∞`. -/
theorem theoremA'_general [IsDomain O] [CharZero O] (π : O)
    (hsep : ∀ x : O, (∀ n : ℕ, π ^ n ∣ x) → x = 0)
    (v : AddValuation V (WithTop ℝ)) (hv : ∀ x, 0 ≤ v x) (hunit : ∀ x, v x = 0 → IsUnit x)
    (hπ : v (algebraMap O V π) = 1) (hred : ∀ x : O, 0 < v (algebraMap O V x) → π ∣ x)
    (f : PowerSeries O) (c : ℕ → V) (hc : ∀ i j, i ≠ j → v (c i - c j) = 0)
    (a : ℕ → ℤ → V) (Δ : ℕ) (M n : ℕ → ℝ)
    (hexp : ∀ i, ExpandsMod π v hv f (c i) (a i) (min (M i) (2 * n i)))
    (hM : ∀ i, ∀ j : ℕ, Δ < j → (M i : WithTop ℝ) ≤ v (a i (-(j : ℤ))))
    (hn : ∀ i, ∀ j : ℕ, 1 ≤ j → (n i : WithTop ℝ) ≤ v (a i (-(j : ℤ))))
    (hn' : ∀ i, ∃ j : ℕ, 1 ≤ j ∧ v (a i (-(j : ℤ))) = n i)
    (hnM : ∀ i, n i < M i)
    (hlim : Tendsto (fun i => min (M i) (2 * n i) - n i) atTop atTop) :
    Hypertranscendental f := by
  classical
  set G : ℕ → ℝ := fun i => (min (M i) (2 * n i) - n i) / (Δ + 1) with hG
  have hΔ : (0 : ℝ) < Δ + 1 := by positivity
  have hGeq : ∀ i, min (M i) (2 * n i) = n i + (Δ + 1) * G i := by
    intro i; rw [hG]; field_simp; ring
  have hGlim : Tendsto G atTop atTop := hlim.atTop_div_const hΔ
  -- we discard the finitely many points with `G < 0`
  obtain ⟨i₀, hi₀⟩ := (hGlim.eventually_ge_atTop 0).exists_forall_of_atTop
  -- the pigeonhole: the last place `m ≤ Δ` with `v(a_{-m}) ≤ n + m G`
  have key : ∀ i, i₀ ≤ i → ∃ (m : ℕ) (κ : ℝ), 1 ≤ m ∧ m ≤ Δ ∧ v (a i (-(m : ℤ))) = κ ∧
      κ ≤ n i + m * G i ∧
      ∀ j : ℕ, m < j → ((min (M i) (κ + G i) : ℝ) : WithTop ℝ) ≤ v (a i (-(j : ℤ))) := by
    intro i hi
    have hG0 := hi₀ i hi
    let T := (Finset.Icc 1 Δ).filter
      fun m : ℕ => v (a i (-(m : ℤ))) ≤ ((n i + m * G i : ℝ) : WithTop ℝ)
    have hT : T.Nonempty := by
      obtain ⟨j, hj1, hj2⟩ := hn' i
      refine ⟨j, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hj1, ?_⟩, ?_⟩⟩
      · by_contra hcon
        have h1 := hM i j (by omega)
        rw [hj2] at h1
        have h2 : M i ≤ n i := by exact_mod_cast h1
        linarith [hnM i]
      · rw [hj2, WithTop.coe_le_coe]
        have : (0 : ℝ) ≤ j * G i := by positivity
        linarith
    have hmem := T.max'_mem hT
    set m := T.max' hT with hm
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hmem
    obtain ⟨h3, h4⟩ := Finset.mem_Icc.1 h1
    obtain ⟨κ, hκ⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top h2)
    have h5 : κ ≤ n i + m * G i := by
      rw [← hκ] at h2; exact_mod_cast h2
    refine ⟨m, κ, h3, h4, hκ.symm, h5, fun j hj => ?_⟩
    by_cases hjΔ : j ≤ Δ
    · have h6 : ¬ v (a i (-(j : ℤ))) ≤ ((n i + j * G i : ℝ) : WithTop ℝ) := by
        intro h
        have : j ∈ T := Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, hjΔ⟩, h⟩
        have := T.le_max' j this
        omega
      refine le_trans ?_ (not_le.1 h6).le
      rw [WithTop.coe_le_coe]
      refine (min_le_right _ _).trans ?_
      have h7 : (m : ℝ) + 1 ≤ j := by exact_mod_cast hj
      nlinarith
    · exact le_trans (by exact_mod_cast min_le_left _ _) (hM i j (by omega))
  choose! m κ hm1 hmΔ hκ hκle hbeyond using key
  -- apply the general criterion along `i ↦ i₀ + i`
  have hge : ∀ i, G (i₀ + i) ≤
      min (min (M (i₀ + i)) (κ (i₀ + i) + G (i₀ + i))) (2 * n (i₀ + i)) - κ (i₀ + i) := by
    intro i
    have h0 := hi₀ (i₀ + i) (by omega)
    have h1 := hκle (i₀ + i) (by omega)
    have h2 : (m (i₀ + i) : ℝ) ≤ Δ := by exact_mod_cast hmΔ (i₀ + i) (by omega)
    have h3 := hGeq (i₀ + i)
    have h4 := min_le_left (M (i₀ + i)) (2 * n (i₀ + i))
    have h5 := min_le_right (M (i₀ + i)) (2 * n (i₀ + i))
    have h6 : (m (i₀ + i) : ℝ) * G (i₀ + i) ≤ Δ * G (i₀ + i) := by gcongr
    rw [le_sub_iff_add_le, le_min_iff, le_min_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> nlinarith
  have hshift : Tendsto (fun i => i₀ + i) atTop atTop := 
    tendsto_atTop_mono (fun i => (Nat.le_add_left i i₀ : i ≤ i₀ + i)) tendsto_id
  -- `v(m(m+1)⋯)` takes finitely many finite values
  refine criterion_general π hsep v hv hunit hπ hred f (fun i => c (i₀ + i))
    (fun i j hij => hc _ _ (by omega)) (fun i => a (i₀ + i)) (fun i => m (i₀ + i))
    (fun i => min (M (i₀ + i)) (κ (i₀ + i) + G (i₀ + i))) (fun i => n (i₀ + i))
    (fun i => (hexp (i₀ + i)).mono (min_le_min_right _ (min_le_left _ _)))
    (fun i => hm1 _ (by omega)) (fun i => hn _) (fun i => hbeyond _ (by omega)) ?_
  intro N α
  have hbd : ∃ C : ℝ, ∀ l : ℕ, 1 ≤ l → l ≤ Δ →
      v ((l.ascFactorial N : ℕ) : V) ≤ (C : WithTop ℝ) := by
    obtain ⟨p, hp⟩ := CharP.exists (O ⧸ Ideal.span {π})
    obtain ⟨C, hC⟩ := v_asc_le π v hv hsep hπ hred p N
    refine ⟨C + ∑ l ∈ Finset.range (Δ + 1), |ell v p l|, fun l hl hl2 => (hC l hl).trans ?_⟩
    rw [WithTop.coe_le_coe]
    have := Finset.single_le_sum (f := fun l => |ell v p l|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hl2))
    linarith [le_abs_self (ell v p l)]
  obtain ⟨C, hC⟩ := hbd
  filter_upwards [(hGlim.comp hshift).eventually_gt_atTop (C + α)] with i hi
  rw [hκ _ (by omega)]
  calc _ ≤ (C : WithTop ℝ) + κ (i₀ + i) + ((α : ℝ) : WithTop ℝ) := by
        gcongr
        exact hC _ (hm1 _ (by omega)) (hmΔ _ (by omega))
    _ = ((C + κ (i₀ + i) + α : ℝ) : WithTop ℝ) := by push_cast; rfl
    _ < _ := by
        rw [WithTop.coe_lt_coe]
        have := hge i
        simp only [Function.comp_apply] at hi
        linarith

/-- **Theorem A'** over a discrete valuation ring of characteristic `0`. -/
theorem theoremA' [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] (π : O)
    (hirr : Irreducible π)
    (v : AddValuation V (WithTop ℝ)) (hv : ∀ x, 0 ≤ v x) (hunit : ∀ x, v x = 0 → IsUnit x)
    (hπ : v (algebraMap O V π) = 1)
    (f : PowerSeries O) (c : ℕ → V) (hc : ∀ i j, i ≠ j → v (c i - c j) = 0)
    (a : ℕ → ℤ → V) (Δ : ℕ) (M n : ℕ → ℝ)
    (hexp : ∀ i, ExpandsMod π v hv f (c i) (a i) (min (M i) (2 * n i)))
    (hM : ∀ i, ∀ j : ℕ, Δ < j → (M i : WithTop ℝ) ≤ v (a i (-(j : ℤ))))
    (hn : ∀ i, ∀ j : ℕ, 1 ≤ j → (n i : WithTop ℝ) ≤ v (a i (-(j : ℤ))))
    (hn' : ∀ i, ∃ j : ℕ, 1 ≤ j ∧ v (a i (-(j : ℤ))) = n i)
    (hnM : ∀ i, n i < M i)
    (hlim : Tendsto (fun i => min (M i) (2 * n i) - n i) atTop atTop) :
    Hypertranscendental f :=
  theoremA'_general π (dvr_sep hirr) v hv hunit hπ (dvr_red hirr v hv) f c hc a Δ M n hexp hM hn hn' hnM
    hlim

end

end HT

#print axioms HT.criterion_general
#print axioms HT.theoremA
#print axioms HT.theoremA'
