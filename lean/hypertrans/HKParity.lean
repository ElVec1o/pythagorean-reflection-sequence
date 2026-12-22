import HKLin
import Mathlib.Data.Nat.Prime.Int

/-!
# Parity lemma, part 2

`parity_lemma`: a series with integer coefficients whose set of odd coefficients is very sparse and meets every class
modulo every power of 2 infinitely often satisfies no algebraic differential equation. (Garrabrant-Pak, unpublished;
Pak-Soukup, Lemma 3.6.) Multisets with repeated entries are allowed, and no tail of the series is split off:
among the coefficients of least 2-adic valuation one of maximal size is taken.
-/

namespace HK

open Finset Filter HT

noncomputable section

/-- The product `∏ h_j^{ν_j}`. -/
def hv (h : PowerSeries ℤ) (ν : ℕ →₀ ℕ) : ℤ := ν.prod fun j e => PowerSeries.coeff j h ^ e

lemma aeval_G (h : PowerSeries ℤ) (p : MvPolynomial ℕ ℤ) (S : Finset ℕ) (c n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X ^ c * MvPolynomial.aeval
      (fun j => PowerSeries.C (PowerSeries.coeff j h) * PowerSeries.X ^ j : ℕ → PowerSeries ℤ) (G p S)) =
    ∑ ν ∈ (G p S).support, if c + wt ν = n then (G p S).coeff ν * hv h ν else 0 := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have h1 : ∏ i ∈ ν.support, (PowerSeries.C (PowerSeries.coeff i h) * PowerSeries.X ^ i : PowerSeries ℤ) ^ ν i =
      PowerSeries.C (hv h ν) * PowerSeries.X ^ wt ν := by
    rw [hv, Finsupp.prod, map_prod, wt_apply, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_pow, map_pow, ← pow_mul, mul_comm i]
  have h2 : algebraMap ℤ (PowerSeries ℤ) ((G p S).coeff ν) = PowerSeries.C ((G p S).coeff ν) := rfl
  rw [h1, h2, show PowerSeries.X ^ c * (PowerSeries.C ((G p S).coeff ν) * (PowerSeries.C (hv h ν) * PowerSeries.X ^ wt ν))
    = PowerSeries.C ((G p S).coeff ν * hv h ν) * (PowerSeries.X ^ (c + wt ν) : PowerSeries ℤ) by
      rw [map_mul, pow_add]; ring, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  by_cases hn : n = c + wt ν
  · rw [if_pos hn, if_pos hn.symm, mul_one]
  · rw [if_neg hn, if_neg (Ne.symm hn), mul_zero]

/-- `s^i h^(i)` has coefficients `(j)_i h_j`. -/
lemma coeff_X_pow_dq (h : PowerSeries ℤ) (i n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X ^ i * dq^[i] h) = (n.descFactorial i : ℕ) * PowerSeries.coeff n h := by
  have h1 : ∀ i n, PowerSeries.coeff n (dq^[i] h) =
      ((n + i).descFactorial i : ℕ) * PowerSeries.coeff (n + i) h := by
    intro i
    induction i with
    | zero => intro n; simp
    | succ i ih =>
      intro n
      rw [Function.iterate_succ_apply', PowerSeries.coeff_derivative, ih,
        show n + 1 + i = n + (i + 1) by ring, Nat.descFactorial_succ, show n + (i + 1) - i = n + 1 by omega]
      push_cast; ring
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with hi
  · rw [h1, Nat.sub_add_cancel hi]
  · rw [Nat.descFactorial_of_lt (by omega)]; simp

/-- The coefficient of `s^n` of a differential polynomial, in terms of `q`. -/
lemma coeff_rel (h : PowerSeries ℤ) (p : MvPolynomial ℕ ℤ) (c n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X ^ c * MvPolynomial.aeval (fun i => PowerSeries.X ^ i * dq^[i] h) p) =
    ∑ ν ∈ (G p (range (n + 1))).support,
      if c + wt ν = n then (G p (range (n + 1))).coeff ν * hv h ν else 0 := by
  rw [← aeval_G]
  have e : MvPolynomial.aeval
      (fun j => PowerSeries.C (PowerSeries.coeff j h) * PowerSeries.X ^ j : ℕ → PowerSeries ℤ) (G p (range (n + 1)))
      = MvPolynomial.aeval (fun i => MvPolynomial.aeval
      (fun j => PowerSeries.C (PowerSeries.coeff j h) * PowerSeries.X ^ j : ℕ → PowerSeries ℤ)
        (Lam (range (n + 1)) i)) p := by
    rw [G, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  rw [e, ← sub_eq_zero, ← map_sub, ← mul_sub]
  have hd : (PowerSeries.X ^ (n + 1) : PowerSeries ℤ) ∣
      MvPolynomial.aeval (fun i => PowerSeries.X ^ i * dq^[i] h) p - MvPolynomial.aeval (fun i => MvPolynomial.aeval
      (fun j => PowerSeries.C (PowerSeries.coeff j h) * PowerSeries.X ^ j : ℕ → PowerSeries ℤ)
        (Lam (range (n + 1)) i)) p := by
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def]
    refine dvd_eval₂_sub _ (fun i => ?_) p
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    rw [map_sub, coeff_X_pow_dq, Lam, map_sum, map_sum, Finset.sum_eq_single m]
    · rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
      have h2 : ∀ z : ℤ, algebraMap ℤ (PowerSeries ℤ) z = PowerSeries.C z := fun _ => rfl
      rw [h2, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_self, mul_one, sub_self]
    · intro b _ hb
      rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
      have h2 : ∀ z : ℤ, algebraMap ℤ (PowerSeries ℤ) z = PowerSeries.C z := fun _ => rfl
      rw [h2, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_neg (Ne.symm hb)]
      simp
    · intro hm'; exact absurd (Finset.mem_range.2 hm) hm'
  exact PowerSeries.X_pow_dvd_iff.1 (hd.mul_left _) n (Nat.lt_succ_self n)

/-- The set of odd coefficients is sparse. -/
def Sparse (O : Set ℕ) : Prop := ∀ K : ℕ, ∃ R, ∀ n ∈ O, R < n → ∀ m ∈ O, m < n → K * (m + 1) < n

/-- Every class modulo every power of 2 is met infinitely often. -/
def Equi (O : Set ℕ) : Prop := ∀ b r : ℕ, ∃ᶠ n in atTop, n ∈ O ∧ (2 ^ b : ℤ) ∣ (n : ℤ) - r

theorem parity_core {h : PowerSeries ℤ} (h1 : Sparse {n | ¬ (2 : ℤ) ∣ PowerSeries.coeff n h})
    (h2 : Equi {n | ¬ (2 : ℤ) ∣ PowerSeries.coeff n h}) (C : ℕ) (p : ℕ → MvPolynomial ℕ ℤ)
    (hp : ∃ c ∈ range (C + 1), p c ≠ 0) :
    ∑ c ∈ range (C + 1), PowerSeries.X ^ c * MvPolynomial.aeval (fun i => PowerSeries.X ^ i * dq^[i] h) (p c) ≠ 0 := by
  classical
  intro hrel
  set O : Set ℕ := {n | ¬ (2 : ℤ) ∣ PowerSeries.coeff n h} with hO
  -- a nonzero coefficient
  have hN : ∃ c ∈ range (C + 1), ∃ ν, ν ≠ 0 ∧ q (p c) ν ≠ 0 := by
    by_contra hcon
    push Not at hcon
    choose! e he using fun c (hc : c ∈ range (C + 1)) => eq_C_of_q (hcon c hc)
    obtain ⟨c, hc, hpc⟩ := hp
    apply hpc
    have h3 := congrArg (PowerSeries.coeff c) hrel
    rw [map_sum, Finset.sum_eq_single c] at h3
    · rw [he c hc, MvPolynomial.aeval_C] at h3
      have h2 : ∀ z : ℤ, algebraMap ℤ (PowerSeries ℤ) z = PowerSeries.C z := fun _ => rfl
      rw [h2, mul_comm, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_self, mul_one, map_zero] at h3
      rw [he c hc, h3, map_zero]
    · intro b hb hbc
      rw [he b hb, MvPolynomial.aeval_C]
      have h2 : ∀ z : ℤ, algebraMap ℤ (PowerSeries ℤ) z = PowerSeries.C z := fun _ => rfl
      rw [h2, mul_comm, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_neg (Ne.symm hbc), mul_zero]
    · intro h; exact absurd hc h
  -- the least valuation
  have hV : ∃ V : ℕ, ∃ c ∈ range (C + 1), ∃ ν, ν ≠ 0 ∧ ¬ (2 ^ (V + 1) : ℤ) ∣ q (p c) ν := by
    obtain ⟨c, hc, ν, h0, hq⟩ := hN
    refine ⟨(q (p c) ν).natAbs, c, hc, ν, h0, fun hd => ?_⟩
    have h3 := Int.natAbs_dvd_natAbs.2 hd
    rw [Int.natAbs_pow] at h3
    have h4 := Nat.le_of_dvd (Int.natAbs_pos.2 hq) h3
    have h5 : (q (p c) ν).natAbs + 1 < 2 ^ ((q (p c) ν).natAbs + 1) := Nat.lt_two_pow_self
    simp only [Int.reduceAbs] at h4
    omega
  set V := Nat.find hV
  have hVs := Nat.find_spec hV
  have hdvd : ∀ c ∈ range (C + 1), ∀ ν, ν ≠ 0 → (2 ^ V : ℤ) ∣ q (p c) ν := by
    intro c hc ν hν
    rcases Nat.eq_zero_or_pos V with h0 | h0
    · rw [h0, pow_zero]; exact one_dvd _
    · by_contra hcon
      refine Nat.find_min hV (m := V - 1) (by omega) ⟨c, hc, ν, hν, ?_⟩
      rw [Nat.sub_add_cancel h0]; exact hcon
  -- bound for the sizes, and a coefficient of maximal size
  set D := (range (C + 1)).sup fun c => (p c).totalDegree
  have hD : ∀ c ∈ range (C + 1), ∀ ν, q (p c) ν ≠ 0 → ν.degree ≤ D := fun c hc ν hq =>
    (degree_le_of_q hq).trans (Finset.le_sup (f := fun c => (p c).totalDegree) hc)
  let Q : ℕ → Prop := fun d => ∃ c ∈ range (C + 1), ∃ ν, ν ≠ 0 ∧ ¬ (2 ^ (V + 1) : ℤ) ∣ q (p c) ν ∧ ν.degree = d
  have hQb : ∀ d, Q d → d ≤ D := by
    rintro d ⟨c, hc, ν, _, hq, rfl⟩
    exact hD c hc ν fun h0 => hq (by rw [h0]; exact dvd_zero _)
  obtain ⟨c0, hc0, ν0, hν0, hq0, hd0⟩ : Q (Nat.findGreatest Q D) := by
    obtain ⟨c, hc, ν, h0, hq⟩ := hVs
    exact Nat.findGreatest_spec (hQb _ ⟨c, hc, ν, h0, hq, rfl⟩) ⟨c, hc, ν, h0, hq, rfl⟩
  have hmax : ∀ c ∈ range (C + 1), ∀ ν, ν ≠ 0 → ν0.degree < ν.degree → (2 ^ (V + 1) : ℤ) ∣ q (p c) ν := by
    intro c hc ν hν hlt
    by_contra hcon
    have hQ : Q ν.degree := ⟨c, hc, ν, hν, hcon, rfl⟩
    have := Nat.le_findGreatest (hQb _ hQ) hQ
    omega
  -- move the indices into the sparse set
  obtain ⟨R0, hR0⟩ := h1 (D + C + 1)
  set R := max R0 C
  obtain ⟨σ, hσ, hσP⟩ := extraction_forall_of_frequently
    (P := fun j n => (n ∈ O ∧ (2 ^ (V + 1) : ℤ) ∣ (n : ℤ) - j) ∧ R < n)
    fun j => (h2 (V + 1) j).and_eventually (eventually_gt_atTop R)
  set μ := ν0.mapDomain σ with hμ
  have hμs : ∀ j ∈ μ.support, j ∈ O ∧ R < j := by
    intro j hj
    rw [hμ, Finsupp.mapDomain_support_of_injective hσ.injective, Finset.mem_image] at hj
    obtain ⟨i, _, rfl⟩ := hj
    exact ⟨(hσP i).1.1, (hσP i).2⟩
  have hμd : μ.degree = ν0.degree := Finsupp.degree_mapDomain σ ν0
  have hμ0 : μ ≠ 0 := by
    rw [Ne, ← Finsupp.degree_eq_zero_iff, hμd, Finsupp.degree_eq_zero_iff]; exact hν0
  have hqμ : ¬ (2 ^ (V + 1) : ℤ) ∣ q (p c0) μ := fun hcon => hq0 <| by
    have := q_mapDomain hσ.injective (fun j => (hσP j).1.2) (p c0) ν0
    exact (dvd_sub_right hcon).1 this
  have hodd : ¬ (2 : ℤ) ∣ hv h μ := by
    rw [hv, Finsupp.prod, Prime.dvd_finsetProd_iff Int.prime_two]
    rintro ⟨j, hj, hdj⟩
    exact (hμs j hj).1 (Int.prime_two.dvd_of_dvd_pow hdj)
  have hmain : ¬ (2 ^ (V + 1) : ℤ) ∣ q (p c0) μ * hv h μ := by
    intro hcon
    refine hqμ (IsCoprime.dvd_of_dvd_mul_right ?_ hcon)
    exact IsCoprime.pow_left ((Prime.coprime_iff_not_dvd Int.prime_two).2 hodd)
  -- the coefficient of `s^n`
  set n := c0 + wt μ with hn
  have hnC : C < n := by
    obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.2 hμ0
    have h3 := (hμs j hj).2
    have h4 : wt (Finsupp.single j 1) ≤ wt μ := wt_mono (Finsupp.single_le_iff.2
      (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hj)))
    rw [wt_single] at h4
    have := le_max_right R0 C
    omega
  have hμn : μ.support ⊆ range (n + 1) := by
    intro j hj
    have h4 : wt (Finsupp.single j 1) ≤ wt μ := wt_mono (Finsupp.single_le_iff.2
      (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hj)))
    rw [wt_single] at h4
    exact Finset.mem_range.2 (by omega)
  have hco := congrArg (PowerSeries.coeff n) hrel
  rw [map_sum, map_zero] at hco
  simp only [coeff_rel] at hco
  apply hmain
  have hterm : ∀ c ∈ range (C + 1), ∀ ν ∈ (G (p c) (range (n + 1))).support, ¬ (c = c0 ∧ ν = μ) →
      (2 ^ (V + 1) : ℤ) ∣ if c + wt ν = n then (G (p c) (range (n + 1))).coeff ν * hv h ν else 0 := by
    intro c hc ν hν hne
    split_ifs with hs
    swap
    · exact dvd_zero _
    rw [MvPolynomial.mem_support_iff] at hν
    rw [coeff_G] at hν ⊢
    split_ifs at hν ⊢ with hsub
    swap
    · exact absurd rfl hν
    have hcC : c ≤ C := Nat.lt_succ_iff.1 (Finset.mem_range.1 hc)
    have hν0' : ν ≠ 0 := by
      rintro rfl
      rw [map_zero] at hs; omega
    by_cases hall : ∀ j ∈ ν.support, j ∈ O
    · have hνμ : ν ≠ μ := by
        rintro rfl
        exact hne ⟨by omega, rfl⟩
      have := sparse_unique (O := O) (C := C) (D := D) (R := R) (le_max_right _ _)
        (fun n hn hRn => hR0 n hn (lt_of_le_of_lt (le_max_left _ _) hRn)) hμs hall
        (hD c0 hc0 μ fun h0 => hqμ (by rw [h0]; exact dvd_zero _)) (hD c hc ν hν) hcC
        (Nat.lt_succ_iff.1 (Finset.mem_range.1 hc0)) hs hνμ
      exact (hmax c hc ν hν0' (hμd ▸ this)).mul_right _
    · push Not at hall
      obtain ⟨j, hj, hjO⟩ := hall
      have h3 : (2 : ℤ) ∣ PowerSeries.coeff j h := by
        by_contra hcon; exact hjO hcon
      have h4 : (2 : ℤ) ∣ hv h ν := by
        rw [hv, Finsupp.prod]
        exact (h3.trans (dvd_pow_self _ (Finsupp.mem_support_iff.1 hj))).trans
          (Finset.dvd_prod_of_mem (fun j => PowerSeries.coeff j h ^ ν j) hj)
      rw [pow_succ]
      exact mul_dvd_mul (hdvd c hc ν hν0') h4
  rw [← Finset.add_sum_erase _ _ hc0] at hco
  have hμG : (G (p c0) (range (n + 1))).coeff μ = q (p c0) μ := by rw [coeff_G, if_pos hμn]
  have hμS : μ ∈ (G (p c0) (range (n + 1))).support := by
    rw [MvPolynomial.mem_support_iff, hμG]
    exact fun h0 => hqμ (by rw [h0]; exact dvd_zero _)
  rw [← Finset.add_sum_erase _ _ hμS, if_pos rfl, hμG, add_assoc] at hco
  rw [eq_neg_of_add_eq_zero_left hco]
  refine (dvd_neg.2 (dvd_add (Finset.dvd_sum fun ν hν => ?_) (Finset.dvd_sum fun c hc => Finset.dvd_sum fun ν hν => ?_)))
  · exact hterm c0 hc0 ν (Finset.mem_of_mem_erase hν) fun h => Finset.ne_of_mem_erase hν h.2
  · exact hterm c (Finset.mem_of_mem_erase hc) ν hν fun h => Finset.ne_of_mem_erase hc h.1

/-- **The parity lemma** (Lemma 7). -/
theorem parity_lemma {h : PowerSeries ℤ} (h1 : Sparse {n | ¬ (2 : ℤ) ∣ PowerSeries.coeff n h})
    (h2 : Equi {n | ¬ (2 : ℤ) ∣ PowerSeries.coeff n h}) : Hypertranscendental h := by
  classical
  intro P hP hrel
  set N := P.support.sup wt with hN
  let P' : (ℕ →₀ ℕ) → Polynomial ℤ := fun u => Polynomial.X ^ (N - wt u) * P.coeff u
  set C := P.support.sup fun u => (P' u).natDegree with hC
  let p : ℕ → MvPolynomial ℕ ℤ := fun c => ∑ u ∈ P.support, MvPolynomial.monomial u ((P' u).coeff c)
  refine parity_core h1 h2 C p ?_ ?_
  · obtain ⟨u, hu⟩ := MvPolynomial.support_nonempty.2 hP
    have h3 : P' u ≠ 0 := mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (MvPolynomial.mem_support_iff.1 hu)
    refine ⟨(P' u).natDegree, Finset.mem_range.2 (Nat.lt_succ_of_le
      (Finset.le_sup (f := fun u => (P' u).natDegree) hu)), fun h0 => ?_⟩
    have h4 := congrArg (MvPolynomial.coeff u) h0
    simp only [p, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, MvPolynomial.coeff_zero,
      Finset.sum_ite_eq', if_pos hu] at h4
    exact h3 (Polynomial.leadingCoeff_eq_zero.1 h4)
  · have h3 : ∀ c, PowerSeries.X ^ c * MvPolynomial.aeval (fun i => PowerSeries.X ^ i * dq^[i] h) (p c) =
        ∑ u ∈ P.support, PowerSeries.C ((P' u).coeff c) * PowerSeries.X ^ c *
          ((PowerSeries.X : PowerSeries ℤ) ^ wt u * ∏ i ∈ u.support, (dq^[i] h) ^ u i) := by
      intro c
      simp only [p]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [MvPolynomial.aeval_monomial, Finsupp.prod, wt_apply, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      have h2 : ∀ z : ℤ, algebraMap ℤ (PowerSeries ℤ) z = PowerSeries.C z := fun _ => rfl
      rw [h2, ← mul_assoc, mul_comm (PowerSeries.X ^ c)]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [mul_pow, ← pow_mul, mul_comm i]
    rw [Finset.sum_congr rfl fun c _ => h3 c, Finset.sum_comm]
    have h4 : ∀ u ∈ P.support, ∑ c ∈ range (C + 1), PowerSeries.C ((P' u).coeff c) * PowerSeries.X ^ c *
          ((PowerSeries.X : PowerSeries ℤ) ^ wt u * ∏ i ∈ u.support, (dq^[i] h) ^ u i) =
        PowerSeries.X ^ N * (((P.coeff u : Polynomial ℤ) : PowerSeries ℤ) * ∏ i ∈ u.support, (dq^[i] h) ^ u i) := by
      intro u hu
      rw [← Finset.sum_mul]
      have h5 : ∑ c ∈ range (C + 1), PowerSeries.C ((P' u).coeff c) * PowerSeries.X ^ c =
          ((P' u : Polynomial ℤ) : PowerSeries ℤ) := by
        conv_rhs => rw [Polynomial.as_sum_range' (P' u) (C + 1) (Nat.lt_succ_of_le
          (Finset.le_sup (f := fun u => (P' u).natDegree) hu))]
        rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Polynomial.coeToPowerSeries.ringHom_apply, ← Polynomial.C_mul_X_pow_eq_monomial]
        push_cast; rfl
      rw [h5]
      simp only [P']
      push_cast
      have h6 : N = (N - wt u) + wt u := (Nat.sub_add_cancel (Finset.le_sup (f := wt) hu)).symm
      conv_rhs => rw [h6, pow_add]
      ring
    rw [Finset.sum_congr rfl h4, ← Finset.mul_sum]
    have h7 : ∑ u ∈ P.support, (((P.coeff u : Polynomial ℤ) : PowerSeries ℤ) * ∏ i ∈ u.support, (dq^[i] h) ^ u i) = evalADE h P := by
      rw [evalADE, MvPolynomial.eval₂_eq]; rfl
    rw [h7, hrel, mul_zero]

end

end HK

#print axioms HK.parity_lemma
