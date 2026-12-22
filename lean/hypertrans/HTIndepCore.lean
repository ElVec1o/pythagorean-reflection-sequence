import HTCore

/-!
# Theorem 2.10 (`thm:D`), the estimate at one point

`HTCore.point_bound` for a differential polynomial in several series `f l`, `l ∈ ι`.  The variable `(l, j)`
stands for the `j`-th derivative of `f l`.
-/

namespace HT

open Polynomial LaurentSeries

noncomputable section

/-- The value of a differential polynomial in several series. -/
def evalADEs {ι R : Type*} [CommRing R] (f : ι → PowerSeries R) (P : MvPolynomial (ι × ℕ) R[X]) :
    PowerSeries R :=
  MvPolynomial.eval₂ (Polynomial.coeToPowerSeries.ringHom) (fun p => dq^[p.2] (f p.1)) P

lemma taylor_sq_zero' {R E : Type*} [CommRing R] [CommRing E] {σ : Type*} [DecidableEq σ] (φ : R →+* E) (s : Finset σ)
    (u h : σ → E) (hh : ∀ i ∈ s, ∀ j ∈ s, h i * h j = 0) (h0 : ∀ j ∉ s, h j = 0)
    (P : MvPolynomial σ R) :
    MvPolynomial.eval₂ φ (fun j => u j + h j) P =
      MvPolynomial.eval₂ φ u P +
        ∑ j ∈ s, MvPolynomial.eval₂ φ u (MvPolynomial.pderiv j P) * h j := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [MvPolynomial.eval₂_add, hp, hq, map_add, add_mul, Finset.sum_add_distrib]
    ring
  | mul_X p i hp =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, hp, MvPolynomial.pderiv_mul,
      MvPolynomial.eval₂_add, add_mul, Finset.sum_add_distrib]
    have e1 : ∑ j ∈ s, MvPolynomial.eval₂ φ u p *
        MvPolynomial.eval₂ φ u (MvPolynomial.pderiv j (MvPolynomial.X i)) * h j =
        MvPolynomial.eval₂ φ u p * h i := by
      by_cases hi : i ∈ s
      · rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj
          rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hj)]
          simp
        · exact fun h => absurd hi h
      · rw [h0 i hi, mul_zero]
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [MvPolynomial.pderiv_X_of_ne (fun e => hi (by rw [e]; exact hj))]
        simp
    have e2 : (∑ j ∈ s, MvPolynomial.eval₂ φ u (MvPolynomial.pderiv j p) * h j) * h i = 0 := by
      rw [Finset.sum_mul]
      refine Finset.sum_eq_zero fun j hj => ?_
      by_cases hi : i ∈ s
      · rw [mul_assoc, hh j hj i hi, mul_zero]
      · rw [h0 i hi, mul_zero]
    have e3 : ∑ j ∈ s, MvPolynomial.eval₂ φ u (MvPolynomial.pderiv j p) * u i * h j =
        (∑ j ∈ s, MvPolynomial.eval₂ φ u (MvPolynomial.pderiv j p) * h j) * u i := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1, e3]
    linear_combination e2

lemma eval₂_sub_mem' {R E : Type*} [CommRing R] [CommRing E] {σ : Type*} (φ : R →+* E) (J : Ideal E)
    (u w : σ → E) (hJ : ∀ j, w j - u j ∈ J) (P : MvPolynomial σ R) :
    MvPolynomial.eval₂ φ w P - MvPolynomial.eval₂ φ u P ∈ J := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [MvPolynomial.eval₂_add]
    have := J.add_mem hp hq
    convert this using 1; ring
  | mul_X p i hp =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    have := J.add_mem (J.mul_mem_right (w i) hp)
      (J.mul_mem_left (MvPolynomial.eval₂ φ u p) (hJ i))
    convert this using 1; ring


variable {O V : Type*} [CommRing O] [CommRing V] [Algebra O V]

lemma Rel.evalADEs {ι A : Type*} [CommRing A] {ψ : O →+* A} {c : A} {g : ι → PowerSeries O}
    {y : ι → A⸨X⸩} (h : ∀ l, Rel ψ c (g l) (y l)) (P : MvPolynomial (ι × ℕ) O[X]) :
    Rel ψ c (evalADEs g P) (MvPolynomial.eval₂ (xpand ψ c) (fun p => D^[p.2] (y p.1)) P) := by
  unfold HT.evalADEs
  induction P using MvPolynomial.induction_on with
  | C a => simp [Rel.poly]
  | add p q hp hq => simpa only [MvPolynomial.eval₂_add] using hp.add hq
  | mul_X p i hp =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval₂_X]
    exact hp.mul ((h i.1).iter i.2)

lemma evalADEs_congr {ι : Type*} {f g : ι → PowerSeries O} {b : O} (h : ∀ l, PowerSeries.C b ∣ g l - f l)
    (P : MvPolynomial (ι × ℕ) O[X]) : PowerSeries.C b ∣ evalADEs g P - evalADEs f P := by
  rw [← Ideal.mem_span_singleton]
  refine eval₂_sub_mem' _ _ _ _ (fun p => ?_) P
  rw [Ideal.mem_span_singleton]
  obtain ⟨l, j⟩ := p
  induction j with
  | zero => exact h l
  | succ j ih =>
    beta_reduce at ih ⊢
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    obtain ⟨w, hw⟩ := ih
    refine ⟨dq w, ?_⟩
    rw [dq, dq, ← map_sub, hw, Derivation.leibniz]
    simp

variable (π : O) (v : AddValuation V (WithTop ℝ)) (hv : ∀ x, 0 ≤ v x)

theorem point_bound' [IsDomain O] (hunit : ∀ x, v x = 0 → IsUnit x)
    (hπ : v (algebraMap O V π) = 1) {ι : Type*} [DecidableEq ι] (i₀ : ι)
    {f : ι → PowerSeries O} {P : MvPolynomial (ι × ℕ) O[X]} {N : ℕ}
    (hN : ∀ p ∈ P.vars, p.1 = i₀ → p.2 ≤ N) (hP : evalADEs f P = 0)
    {α : ℕ} {d₁ n₁ : O[X]}
    (hS : PowerSeries.C (π ^ (α + 1)) ∣
      (d₁ : PowerSeries O) * evalADEs f (MvPolynomial.pderiv (i₀, N) P) -
        PowerSeries.C (π ^ α) * (n₁ : PowerSeries O))
    {c : V} (hc : v (n₁.eval₂ (algebraMap O V) c) = 0)
    {a : ι → ℤ → V} {μ n : ℝ} {m : ℕ} (hexp : ∀ l, ExpandsMod π v hv (f l) c (a l) μ)
    (hm : 1 ≤ m) (hn : ∀ j : ℕ, 1 ≤ j → (n : WithTop ℝ) ≤ v (a i₀ (-(j : ℤ))))
    (hμn : μ ≤ 2 * n) (hM : ∀ j : ℕ, m < j → (μ : WithTop ℝ) ≤ v (a i₀ (-(j : ℤ))))
    (hreg : ∀ l, l ≠ i₀ → ∀ j : ℕ, 1 ≤ j → (μ : WithTop ℝ) ≤ v (a l (-(j : ℤ))))
    (hαn : (α : ℝ) + 1 ≤ n) (hαμ : (α : ℝ) + 1 ≤ μ) :
    (μ : WithTop ℝ) ≤ v ((m.ascFactorial N : ℕ) : V) + v (a i₀ (-(m : ℤ))) + ((α : ℝ) : WithTop ℝ) := by
  classical
  choose k' hk' hexp using hexp
  set k := ⌈μ⌉₊ with hkdef
  have hk : μ ≤ k := Nat.le_ceil μ
  have hkk : ∀ l, k ≤ k' l := fun l => Nat.ceil_le.2 (hk' l)
  generalize hI : lvl v hv μ = I at hexp
  choose P₀ Q₀ y hQ hdiv hy hQy using hexp
  set ψ : O →+* V ⧸ I := redHom I with hψ
  set c' : V ⧸ I := Ideal.Quotient.mk _ c with hc'
  have hμ0 : 0 < μ := by have : (0 : ℝ) ≤ α := Nat.cast_nonneg α; linarith
  have hnt : Nontrivial (V ⧸ I) := by
    refine Ideal.Quotient.nontrivial_iff.2 fun h => ?_
    have h1 : (1 : V) ∈ I := h ▸ Submodule.mem_top
    rw [← hI, lvl_mem, v.map_one] at h1
    have : μ ≤ 0 := by exact_mod_cast h1
    linarith
  have hA : ∀ x : V ⧸ I, IsUnit x ∨ IsNilpotent x := by
    rw [← hI]; exact quot_unit_or_nilp v hv hunit
  -- the rational approximation of `f`
  have hρ' : ∀ l, ∃ ρ : PowerSeries O, (Q₀ l : PowerSeries O) * ρ = P₀ l ∧ PowerSeries.C (π ^ k) ∣ ρ - f l := by
    intro l
    obtain ⟨ρ, h1, h2⟩ := exists_quotient (hQ l) (hdiv l)
    refine ⟨ρ, h1, (map_dvd PowerSeries.C (pow_dvd_pow π (hkk l))).trans ?_⟩
    rw [← neg_sub]; exact (dvd_neg).2 h2
  choose ρ hρ hρf using hρ'
  have hrel : ∀ l, Rel ψ c' (ρ l) (y l) := fun l => ⟨Q₀ l, P₀ l, hQ l, hρ l, hQy l⟩
  -- the regular part and the polar part
  set g₀ : ι → PowerSeries (V ⧸ I) := fun l => PowerSeries.mk fun i => Ideal.Quotient.mk I (a l i) with hg₀
  set r : ι → (V ⧸ I)⸨X⸩ := fun l => HahnSeries.ofPowerSeries ℤ (V ⧸ I) (g₀ l) with hr
  have hh_nonneg : ∀ l, ∀ i : ℤ, 0 ≤ i → (y l - r l).coeff i = 0 := by
    intro l i hi
    obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    rw [HahnSeries.coeff_sub, hy, hr, LaurentSeries.coeff_coe_powerSeries, hg₀,
      PowerSeries.coeff_mk, sub_self]
  have hh_neg' : ∀ l, ∀ j : ℕ, 1 ≤ j → (y l - r l).coeff (-(j : ℤ)) = Ideal.Quotient.mk I (a l (-(j : ℤ))) := by
    intro l j hj
    rw [HahnSeries.coeff_sub, hy, hr, PowerSeries.coeff_coe, if_pos (by omega), sub_zero]
  have hother : ∀ l, l ≠ i₀ → y l = r l := by
    intro l hl
    rw [← sub_eq_zero]
    ext i
    rw [HahnSeries.coeff_zero]
    rcases le_or_gt 0 i with hi | hi
    · exact hh_nonneg l i hi
    · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -i by omega)
      have : i = -(j : ℤ) := by omega
      subst this
      rw [hh_neg' l j (by omega), Ideal.Quotient.eq_zero_iff_mem, ← hI]
      exact hreg l hl j (by omega)
  set h := y i₀ - r i₀ with hh
  have hh_neg : ∀ j : ℕ, 1 ≤ j → h.coeff (-(j : ℤ)) = Ideal.Quotient.mk I (a i₀ (-(j : ℤ))) := hh_neg' i₀
  have hh_low : ∀ i : ℤ, i < -(m : ℤ) → h.coeff i = 0 := by
    intro i hi
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -i by omega)
    have : i = -(j : ℤ) := by omega
    subst this
    rw [hh_neg j (by omega), Ideal.Quotient.eq_zero_iff_mem]
    rw [← hI]; exact hM j (by omega)
  set J : Ideal (V ⧸ I) := (lvl v hv n).map (Ideal.Quotient.mk I) with hJ
  have hh_J : ∀ i, h.coeff i ∈ J := by
    intro i
    rcases le_or_gt 0 i with hi | hi
    · rw [hh, hh_nonneg i₀ i hi]; exact J.zero_mem
    · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -i by omega)
      have : i = -(j : ℤ) := by omega
      subst this
      rw [hh_neg j (by omega)]
      exact Ideal.mem_map_of_mem _ (hn j (by omega))
  have hJJ : J * J = ⊥ := by
    rw [hJ, ← Ideal.map_mul, ← le_bot_iff, Ideal.map_le_iff_le_comap, Ideal.mul_le]
    intro x hx z hz
    rw [Ideal.mem_comap, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem, ← hI, lvl_mem, v.map_mul]
    rw [lvl_mem] at hx hz
    calc (μ : WithTop ℝ) ≤ ((n + n : ℝ) : WithTop ℝ) := by exact_mod_cast (by linarith)
      _ = (n : WithTop ℝ) + n := by push_cast; rfl
      _ ≤ v x + v z := add_le_add hx hz
  have hDJ : ∀ j i, (D^[j] h).coeff i ∈ J := by
    intro j i
    obtain ⟨z, hz⟩ := D_iter_coeff h j i
    rw [hz]
    exact J.mul_mem_left _ (hh_J _)
  have hDlow : ∀ (j : ℕ) (i : ℤ), i < -((m : ℤ) + j) → (D^[j] h).coeff i = 0 := by
    intro j i hi
    obtain ⟨z, hz⟩ := D_iter_coeff h j i
    rw [hz, hh_low _ (by omega), mul_zero]
  have hyr : ∀ p : ι × ℕ, D^[p.2] (y p.1) = D^[p.2] (r p.1) + if p.1 = i₀ then D^[p.2] h else 0 := by
    rintro ⟨l, j⟩
    by_cases hl : l = i₀
    · subst hl
      have : y l = r l + h := by rw [hh]; ring
      rw [if_pos rfl]
      conv_lhs => rw [this]
      exact iterate_map_add D j (r l) h
    · rw [if_neg hl, add_zero, hother l hl]
  -- values at the regular part are power series
  have hregv : ∀ R : MvPolynomial (ι × ℕ) O[X], ∃ G : PowerSeries (V ⧸ I),
      MvPolynomial.eval₂ (xpand ψ c') (fun p : ι × ℕ => D^[p.2] (r p.1)) R =
        HahnSeries.ofPowerSeries ℤ (V ⧸ I) G := by
    intro R
    refine ⟨MvPolynomial.eval₂ (xpandS ψ c')
      (fun p : ι × ℕ => (PowerSeries.derivative _)^[p.2] (g₀ p.1)) R, ?_⟩
    rw [MvPolynomial.eval₂_comp_left (HahnSeries.ofPowerSeries ℤ (V ⧸ I)), ← xpand_eq]
    congr 1
    funext p
    exact D_iter_ofPS (g₀ p.1) p.2
  -- (i) `P(y) = 0`
  have hPy : MvPolynomial.eval₂ (xpand ψ c') (fun p : ι × ℕ => D^[p.2] (y p.1)) P = 0 := by
    have h1 : PowerSeries.C (π ^ k) ∣ evalADEs ρ P := by
      have := evalADEs_congr hρf P
      rwa [hP, sub_zero] at this
    obtain ⟨z, hz⟩ := (Rel.evalADEs hrel P).dvd hA h1
    have h0 : ψ (π ^ k) = 0 := by
      rw [hψ, redHom, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, ← hI, lvl_mem,
        v_natPow π v hπ]
      exact_mod_cast hk
    rw [hz, h0, map_zero, zero_mul]
  -- Taylor
  set s : Finset (ι × ℕ) := {i₀} ×ˢ Finset.range (N + 1) with hs
  have hmem : ∀ p : ι × ℕ, p ∈ s ↔ p.1 = i₀ ∧ p.2 ≤ N := fun p => by
    rw [hs, Finset.mem_product, Finset.mem_singleton, Finset.mem_range, Nat.lt_succ_iff]
  set H : ι × ℕ → (V ⧸ I)⸨X⸩ := fun p => if p ∈ s then D^[p.2] h else 0 with hH
  have hHJ : ∀ j i, (H j).coeff i ∈ J := by
    intro j i
    simp only [hH]
    split_ifs
    · exact hDJ j.2 i
    · simp
  have hHH : ∀ i j, H i * H j = 0 := by
    intro i j
    ext l
    have := coeffs_mul (hHJ i) (hHJ j) l
    rw [hJJ, Ideal.mem_bot] at this
    rw [this, HahnSeries.coeff_zero]
  have hcongr : MvPolynomial.eval₂ (xpand ψ c') (fun p : ι × ℕ => D^[p.2] (y p.1)) P =
      MvPolynomial.eval₂ (xpand ψ c') (fun p : ι × ℕ => D^[p.2] (r p.1) + H p) P := by
    refine MvPolynomial.eval₂_congr _ _ _ ?_
    intro i t hi ht
    have hiv : i ∈ P.vars := by
      rw [MvPolynomial.mem_vars_iff_mem_support]
      exact ⟨t, MvPolynomial.mem_support_iff.2 ht, hi⟩
    rw [hyr]
    simp only [hH]
    by_cases hl : i.1 = i₀
    · rw [if_pos hl, if_pos ((hmem i).2 ⟨hl, hN i hiv hl⟩)]
    · rw [if_neg hl, if_neg (fun h' => hl ((hmem i).1 h').1)]
  have hT := taylor_sq_zero' (xpand ψ c') s (fun p : ι × ℕ => D^[p.2] (r p.1)) H
    (fun i _ j _ => hHH i j) (fun j hj => by simp only [hH]; rw [if_neg hj]) P
  rw [← hcongr, hPy] at hT
  -- (ii) the coefficient of `s^{-(m+N)}`
  obtain ⟨G, hG⟩ := hregv (MvPolynomial.pderiv (i₀, N) P)
  have hcoef : PowerSeries.constantCoeff G * (D^[N] h).coeff (-((m : ℤ) + N)) = 0 := by
    have h1 := congrArg (fun z => HahnSeries.coeff z (-((m : ℤ) + N))) hT
    simp only [HahnSeries.coeff_zero, HahnSeries.coeff_add] at h1
    obtain ⟨G₀, hG₀⟩ := hregv P
    rw [hG₀, PowerSeries.coeff_coe, if_pos (by omega), zero_add] at h1
    have hNs : (i₀, N) ∈ s := (hmem _).2 ⟨rfl, le_rfl⟩
    rw [show ∀ F : ι × ℕ → (V ⧸ I)⸨X⸩, (∑ j ∈ s, F j).coeff (-((m : ℤ) + N)) =
      ∑ j ∈ s, (F j).coeff (-((m : ℤ) + N)) from
        fun F => map_sum (HahnSeries.coeff.addMonoidHom _) F _] at h1
    rw [Finset.sum_eq_single_of_mem (i₀, N) hNs] at h1
    · simp only [hH] at h1
      rw [if_pos hNs, hG, coeff_ps_mul _ _ _ (hDlow N)] at h1
      exact h1.symm
    · rintro ⟨l, j⟩ hj hjN
      obtain ⟨hl, hjle⟩ := (hmem _).1 hj
      have hjlt : j < N := by
        refine lt_of_le_of_ne hjle fun h' => hjN ?_
        simp only at hl h'
        rw [hl, h']
      obtain ⟨Gj, hGj⟩ := hregv (MvPolynomial.pderiv (l, j) P)
      simp only [hH]
      rw [if_pos hj, hGj, coeff_ps_mul, hDlow j _ (by omega), mul_zero]
      intro i hi
      exact hDlow j i (by omega)
  rw [D_iter_coeff_low, hh_neg m hm] at hcoef
  -- (iii) the constant term of `S(f_+)`
  obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (I := I) (PowerSeries.constantCoeff G)
  set S := MvPolynomial.pderiv (i₀, N) P with hSdef
  set Y := MvPolynomial.eval₂ (xpand ψ c') (fun p : ι × ℕ => D^[p.2] (y p.1)) S with hYdef
  have hYG : ∀ i, (Y - HahnSeries.ofPowerSeries ℤ (V ⧸ I) G).coeff i ∈ J := by
    have := eval₂_sub_mem' (xpand ψ c') (coeffIdeal J) (fun p : ι × ℕ => D^[p.2] (r p.1))
      (fun p : ι × ℕ => D^[p.2] (y p.1)) (fun p => by
        rw [mem_coeffIdeal]; intro i
        beta_reduce
        rw [hyr p, add_sub_cancel_left]
        split_ifs
        · exact hDJ p.2 i
        · simp) S
    rw [hG] at this
    exact this
  -- comparison with the generic value
  have hkα : α + 1 ≤ k := by
    have : ((α + 1 : ℕ) : ℝ) ≤ k := by push_cast; linarith
    exact_mod_cast this
  have hdiv2 : PowerSeries.C (π ^ (α + 1)) ∣
      (d₁ : PowerSeries O) * evalADEs ρ S - ((Polynomial.C (π ^ α) * n₁ : O[X]) : PowerSeries O) := by
    have h1 : PowerSeries.C (π ^ (α + 1)) ∣ evalADEs ρ S - evalADEs f S :=
      (map_dvd (PowerSeries.C) (pow_dvd_pow π hkα)).trans (evalADEs_congr hρf S)
    have := (h1.mul_left (d₁ : PowerSeries O)).add hS
    convert this using 1
    rw [Polynomial.coe_mul, Polynomial.coe_C]
    ring
  have hrel2 : Rel ψ c' ((d₁ : PowerSeries O) * evalADEs ρ S -
      ((Polynomial.C (π ^ α) * n₁ : O[X]) : PowerSeries O))
      (xpand ψ c' d₁ * Y - xpand ψ c' (Polynomial.C (π ^ α) * n₁)) :=
    ((Rel.poly d₁).mul (Rel.evalADEs hrel S)).sub (Rel.poly _)
  obtain ⟨z, hz⟩ := hrel2.dvd hA hdiv2
  -- everything modulo `{v ≥ α + 1}`
  set K : Ideal (V ⧸ I) := (lvl v hv (α + 1)).map (Ideal.Quotient.mk I) with hK
  have hJK : J ≤ K := by
    refine Ideal.map_mono fun x hx => ?_
    rw [lvl_mem] at hx ⊢
    refine le_trans ?_ hx
    exact_mod_cast hαn
  have hzK : ∀ i, (HahnSeries.C (ψ (π ^ (α + 1))) * z).coeff i ∈ K := by
    intro i
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
    refine K.mul_mem_right _ (Ideal.mem_map_of_mem _ ?_)
    rw [lvl_mem, v_natPow π v hπ]
    push_cast; exact le_rfl
  have hdYG : ∀ i, (xpand ψ c' d₁ * (Y - HahnSeries.ofPowerSeries ℤ (V ⧸ I) G)).coeff i ∈ K :=
    fun i => hJK ((coeffIdeal J).mul_mem_left (xpand ψ c' d₁) (mem_coeffIdeal.2 hYG) i)
  have hconst : ∀ p : PowerSeries (V ⧸ I),
      (HahnSeries.ofPowerSeries ℤ (V ⧸ I) p).coeff 0 = PowerSeries.constantCoeff p := by
    intro p
    have := LaurentSeries.coeff_coe_powerSeries p 0
    rw [Nat.cast_zero] at this
    rw [this]; simp
  have hfin : Ideal.Quotient.mk I (d₁.eval₂ (algebraMap O V) c * t -
      algebraMap O V (π ^ α) * n₁.eval₂ (algebraMap O V) c) ∈ K := by
    have e1 : xpand ψ c' d₁ * HahnSeries.ofPowerSeries ℤ (V ⧸ I) G -
        xpand ψ c' (Polynomial.C (π ^ α) * n₁) =
        HahnSeries.C (ψ (π ^ (α + 1))) * z -
          xpand ψ c' d₁ * (Y - HahnSeries.ofPowerSeries ℤ (V ⧸ I) G) := by
      rw [← hz]; ring
    have e2 := congrArg (fun z => HahnSeries.coeff z 0) e1
    simp only [HahnSeries.coeff_sub] at e2
    rw [xpand_eq, RingHom.comp_apply, RingHom.comp_apply, ← map_mul, hconst, hconst, map_mul,
      xpandS_constantCoeff, xpandS_constantCoeff, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      ← ht] at e2
    have e3 : ∀ p : O[X], p.eval₂ ψ c' = Ideal.Quotient.mk I (p.eval₂ (algebraMap O V) c) := by
      intro p
      rw [Polynomial.hom_eval₂]; rfl
    rw [e3, e3] at e2
    rw [map_sub, map_mul, map_mul]
    change Ideal.Quotient.mk I (d₁.eval₂ (algebraMap O V) c) * Ideal.Quotient.mk I t -
      ψ (π ^ α) * Ideal.Quotient.mk I (n₁.eval₂ (algebraMap O V) c) ∈ K
    have e5 : HahnSeries.ofPowerSeries ℤ (V ⧸ I) (xpandS ψ c' d₁) = xpand ψ c' d₁ := by
      rw [xpand_eq]; rfl
    rw [e2, e5]
    exact K.sub_mem (hzK 0) (hdYG 0)
  have hvfin : (((α : ℝ) + 1 : ℝ) : WithTop ℝ) ≤ v (d₁.eval₂ (algebraMap O V) c * t -
      algebraMap O V (π ^ α) * n₁.eval₂ (algebraMap O V) c) := by
    rw [hK, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hfin
    obtain ⟨x, hx, hx2⟩ := hfin
    rw [Ideal.Quotient.eq] at hx2
    have h1 : (((α : ℝ) + 1 : ℝ) : WithTop ℝ) ≤ v (x - (d₁.eval₂ (algebraMap O V) c * t -
      algebraMap O V (π ^ α) * n₁.eval₂ (algebraMap O V) c)) :=
      le_trans (by exact_mod_cast hαμ) ((lvl_mem v hv).1 (hI ▸ hx2))
    have := v.map_le_sub ((lvl_mem v hv).1 hx) h1
    rwa [sub_sub_cancel] at this
  have hvt : v t ≤ ((α : ℝ) : WithTop ℝ) := by
    by_contra hcon
    push Not at hcon
    have h1 : ((α : ℝ) : WithTop ℝ) < v (d₁.eval₂ (algebraMap O V) c * t) := by
      rw [v.map_mul]
      exact lt_of_lt_of_le hcon (le_add_of_nonneg_left (hv _))
    have h2 : ((α : ℝ) : WithTop ℝ) < v (d₁.eval₂ (algebraMap O V) c * t -
      algebraMap O V (π ^ α) * n₁.eval₂ (algebraMap O V) c) :=
      lt_of_lt_of_le (by exact_mod_cast lt_add_one (α : ℝ)) hvfin
    have h3 := v.map_lt_add h1 (show ((α : ℝ) : WithTop ℝ) < v (-(d₁.eval₂ (algebraMap O V) c * t -
      algebraMap O V (π ^ α) * n₁.eval₂ (algebraMap O V) c)) by rwa [v.map_neg])
    rw [neg_sub, add_sub_cancel, v.map_mul, v_natPow π v hπ, hc, add_zero] at h3
    exact lt_irrefl _ h3
  -- (iv)
  have hlast : t * ((-1) ^ N * ((m.ascFactorial N : ℕ) : V) * a i₀ (-(m : ℤ))) ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simpa [ht] using hcoef
  rw [← hI, lvl_mem, v.map_mul, v.map_mul, v.map_mul, v.map_pow, v.map_neg, v.map_one, nsmul_zero,
    zero_add] at hlast
  calc (μ : WithTop ℝ) ≤ _ := hlast
    _ ≤ ((α : ℝ) : WithTop ℝ) + (v ((m.ascFactorial N : ℕ) : V) + v (a i₀ (-(m : ℤ)))) :=
        add_le_add_left hvt _
    _ = _ := add_comm _ _

end

end HT
#print axioms HT.point_bound'
