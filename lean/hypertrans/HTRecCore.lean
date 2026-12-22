import HTBasic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Infinite

/-!
# Algebraic difference equations: the criterion for integer sequences

`recVal u P n = P(n, u_n, u_{n+1}, …)`.  `RecGood x` is what the proof uses about a sequence of integers: for every prime
`N = 2n+1 ≥ 5` there is a period `T` prime to `N` with `x_{t+T} - x_t ≡ 2^n g_t` modulo `2^{2n}` for large `t`, where `g` modulo 2
is `N`-periodic and satisfies no linear relation with fewer than `N-1` consecutive terms.
`RecGood.run`: then for every nonzero `P` and every `m` there is an arithmetic progression at all members `c + dk` of which, and at
the `m - 1` integers after it, `P(n, x_n, …)` does not vanish.
-/

namespace HT

open Polynomial Filter

noncomputable section

/-- `P(n, u_n, u_{n+1}, …)`; the variable `j` of `P` stands for `u_{n+j}`, the coefficients are polynomials in `n`. -/
def recVal {R : Type*} [CommRing R] (u : ℕ → R) (P : MvPolynomial ℕ R[X]) (n : ℕ) : R :=
  MvPolynomial.eval₂ (Polynomial.evalRingHom (n : R)) (fun j => u (n + j)) P

section recVal
variable {R S : Type*} [CommRing R] [CommRing S]

lemma recVal_hom (i : R →+* S) (u : ℕ → R) (P : MvPolynomial ℕ R[X]) (n : ℕ) :
    i (recVal u P n) = MvPolynomial.eval₂ (i.comp (Polynomial.evalRingHom (n : R))) (fun j => i (u (n + j))) P := by
  rw [recVal, MvPolynomial.eval₂_comp_left]; rfl

lemma recVal_map (i : R →+* S) (u : ℕ → R) (P : MvPolynomial ℕ R[X]) (n : ℕ) :
    recVal (fun k => i (u k)) (MvPolynomial.map (Polynomial.mapRingHom i) P) n = i (recVal u P n) := by
  rw [recVal_hom, recVal, MvPolynomial.eval₂_map]
  congr 1
  apply Polynomial.ringHom_ext
  · intro a; simp
  · simp

@[simp] lemma recVal_mul (u : ℕ → R) (P Q : MvPolynomial ℕ R[X]) (n : ℕ) :
    recVal u (P * Q) n = recVal u P n * recVal u Q n := MvPolynomial.eval₂_mul _ _

@[simp] lemma recVal_add (u : ℕ → R) (P Q : MvPolynomial ℕ R[X]) (n : ℕ) :
    recVal u (P + Q) n = recVal u P n + recVal u Q n := MvPolynomial.eval₂_add _ _

/-- `P(X + a, Y_a, Y_{a+1}, …)`. -/
def shiftP (a : ℕ) : MvPolynomial ℕ R[X] →+* MvPolynomial ℕ R[X] :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Polynomial.compRingHom (X + C (a : R)))) fun j => MvPolynomial.X (a + j)

lemma recVal_shiftP (u : ℕ → R) (P : MvPolynomial ℕ R[X]) (a n : ℕ) :
    recVal u (shiftP a P) n = recVal u P (n + a) := by
  have : (MvPolynomial.eval₂Hom (Polynomial.evalRingHom (n : R)) fun j => u (n + j)).comp (shiftP a) =
      MvPolynomial.eval₂Hom (Polynomial.evalRingHom ((n + a : ℕ) : R)) fun j => u (n + a + j) := by
    apply MvPolynomial.ringHom_ext
    · intro p; simp [shiftP]
    · intro j; simp [shiftP, add_assoc]
  exact congrArg (fun F : MvPolynomial ℕ R[X] →+* R => F P) this

lemma shiftP_injective (a : ℕ) : Function.Injective (shiftP (R := R) a) := by
  have h : shiftP (R := R) a = (MvPolynomial.rename (a + ·)).toRingHom.comp
      (MvPolynomial.map (Polynomial.compRingHom (X + C (a : R)))) := by
    apply MvPolynomial.ringHom_ext
    · intro p; simp [shiftP]
    · intro j; simp [shiftP]
  rw [h]
  refine (MvPolynomial.rename_injective _ (add_right_injective a)).comp (MvPolynomial.map_injective _ ?_)
  intro p q hpq
  have h1 := congrArg (fun p : R[X] => p.comp (X - C (a : R))) hpq
  simpa [Polynomial.comp_assoc] using h1


lemma coeff_pderiv' (i : ℕ) (P : MvPolynomial ℕ R) (v : ℕ →₀ ℕ) :
    MvPolynomial.coeff v (MvPolynomial.pderiv i P) = MvPolynomial.coeff (v + Finsupp.single i 1) P * ((v i + 1 : ℕ) : R) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, MvPolynomial.coeff_add, hp, hq, MvPolynomial.coeff_add, add_mul]
  | monomial s a =>
    rw [MvPolynomial.pderiv_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases h : s = v + Finsupp.single i 1
    · rw [if_pos (by rw [h, add_tsub_cancel_right]), if_pos h, h]; simp
    · rw [if_neg h, zero_mul]
      split_ifs with h2
      · by_cases h3 : s i = 0
        · rw [h3]; simp
        · exact absurd (by rw [← h2, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h3))]) h
      · rfl

lemma totalDegree_pderiv' (i : ℕ) (P : MvPolynomial ℕ R) {e : ℕ} (h : P.totalDegree ≤ e + 1) :
    (MvPolynomial.pderiv i P).totalDegree ≤ e := by
  refine Finset.sup_le fun u hu => ?_
  have h1 : MvPolynomial.coeff (u + Finsupp.single i 1) P ≠ 0 := fun h0 => MvPolynomial.mem_support_iff.1 hu (by
    rw [coeff_pderiv', h0, zero_mul])
  have h2 := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.2 h1)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at h2
  omega

end recVal

/-! ### The data -/

/-- The data at one prime `N = 2n+1`. -/
def RecAt (x : ℕ → ℤ) (n : ℕ) : Prop :=
  ∃ (T : ℕ) (g : ℕ → ℤ) (t₀ : ℕ), Nat.Coprime T (2 * n + 1) ∧ 0 < T ∧ (2 ^ (2 * n) : ℤ) ∣ T ∧
    (∀ t ≥ t₀, (2 ^ (2 * n) : ℤ) ∣ x (t + T) - x t - 2 ^ n * g t) ∧
    (∀ t ≥ t₀, (2 : ℤ) ∣ g (t + (2 * n + 1)) - g t) ∧
    ∀ (r : ℕ) (s : ℕ → ℤ), r + 1 < 2 * n + 1 → (∀ t ≥ t₀, (2 : ℤ) ∣ ∑ j ∈ Finset.range (r + 1), s j * g (t + j)) →
      ∀ j ∈ Finset.range (r + 1), (2 : ℤ) ∣ s j

/-- The data at all primes `≥ 5`. -/
def RecGood (x : ℕ → ℤ) : Prop := ∀ n, 2 ≤ n → (2 * n + 1).Prime → RecAt x n

lemma exists_half_prime (K : ℕ) : ∃ n, K ≤ n ∧ 2 ≤ n ∧ (2 * n + 1).Prime := by
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (2 * K + 5)
  obtain ⟨n, hn⟩ := hpp.odd_of_ne_two (by omega)
  exact ⟨n, by omega, by omega, hn ▸ hpp⟩

/-- Reduction of `P(n, x_n, …)` modulo `b`. -/
lemma recVal_cast (b : ℕ) (x : ℕ → ℤ) (P : MvPolynomial ℕ ℤ[X]) (n : ℕ) :
    ((recVal x P n : ℤ) : ZMod b) = MvPolynomial.eval₂ ((Int.castRingHom (ZMod b)).comp (Polynomial.evalRingHom (n : ℤ)))
      (fun j => ((x (n + j) : ℤ) : ZMod b)) P := recVal_hom (Int.castRingHom (ZMod b)) x P n

lemma evalHom_congr {b : ℕ} {n n' : ℕ} (h : ((n : ℕ) : ZMod b) = n') :
    (Int.castRingHom (ZMod b)).comp (Polynomial.evalRingHom (n : ℤ)) =
      (Int.castRingHom (ZMod b)).comp (Polynomial.evalRingHom (n' : ℤ)) := by
  apply Polynomial.ringHom_ext
  · intro a; simp
  · simpa using h

/-- `x` is eventually periodic modulo `b`, with a period divisible by `b`: so is `P(n, x_n, …)`. -/
lemma recVal_period {b T t₀ : ℕ} {x : ℕ → ℤ} (hT : (b : ℤ) ∣ T) (hx : ∀ t ≥ t₀, (b : ℤ) ∣ x (t + T) - x t)
    (P : MvPolynomial ℕ ℤ[X]) (t : ℕ) (ht : t₀ ≤ t) (k : ℕ) :
    ((recVal x P (t + k * T) : ℤ) : ZMod b) = (recVal x P t : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← ih, recVal_cast, recVal_cast, evalHom_congr (n' := t + k * T)]
    · congr 1
      funext j
      have h1 := hx (t + k * T + j) (by omega)
      rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
      rwa [show t + (k + 1) * T + j = t + k * T + j + T by ring]
    · have h2 : ((T : ℕ) : ZMod b) = 0 := by
        have := (ZMod.intCast_zmod_eq_zero_iff_dvd (T : ℤ) b).2 hT
        simpa using this
      push_cast
      rw [h2]; ring

/-- **One step** (Theorem R(i)).  `2^a` divides all partial derivatives at large `n`, and `2^{a+1}` does not divide them all, infinitely
often.  Then `2^{n+a+1}` does not divide `P(t, x_t, …)`, infinitely often. -/
theorem RecAt.step {x : ℕ → ℤ} {n : ℕ} (h : RecAt x n) (P : MvPolynomial ℕ ℤ[X]) {r a : ℕ}
    (hr : ∀ j ∈ P.vars, j < r + 1) (hrn : r + 1 < 2 * n + 1) (han : a + 1 ≤ n)
    (ha : ∀ᶠ t in atTop, ∀ j, (2 ^ a : ℤ) ∣ recVal x (MvPolynomial.pderiv j P) t)
    (ha' : ∃ᶠ t in atTop, ∃ j, ¬ (2 ^ (a + 1) : ℤ) ∣ recVal x (MvPolynomial.pderiv j P) t) :
    ∃ᶠ t in atTop, ¬ (2 ^ (n + a + 1) : ℤ) ∣ recVal x P t := by
  classical
  intro hcon
  simp only [not_not] at hcon
  obtain ⟨T, g, t₀, hcop, hT0, hTb, hx, hg, hnd⟩ := h
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.1 (hcon.and ha)
  obtain ⟨t, ht, j₀, hj₀⟩ := (frequently_atTop.1 ha') (max t₀ t₁)
  have htt0 : t₀ ≤ t := le_trans (le_max_left _ _) ht
  have htt1 : t₁ ≤ t := le_trans (le_max_right _ _) ht
  -- the values of the partial derivatives at `t`
  have hsd := (ht₁ t htt1).2
  choose s hs using hsd
  have hpow : (2 : ℤ) ^ n ∣ 2 ^ (2 * n) := pow_dvd_pow 2 (by omega)
  -- they do not change modulo `2^n` along `t + kT`
  have hper : ∀ j k, (2 ^ (a + 1) : ℤ) ∣ recVal x (MvPolynomial.pderiv j P) (t + k * T) - 2 ^ a * s j := by
    intro j k
    have h1 := recVal_period (b := 2 ^ n) (T := T) (t₀ := t₀) (x := x)
      (by push_cast; exact hpow.trans hTb) (fun t ht => by
        push_cast
        have h2 := (hpow.trans (hx t ht)).add (dvd_mul_right ((2 : ℤ) ^ n) (g t))
        convert h2 using 1; ring) (MvPolynomial.pderiv j P) t htt0 k
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd, hs j] at h1
    push_cast at h1
    exact (pow_dvd_pow 2 han).trans h1
  -- Taylor
  have key : ∀ k, (2 : ℤ) ∣ ∑ j ∈ Finset.range (r + 1), s j * g (t + k * T + j) := by
    intro k
    set t' := t + k * T with ht'
    have ht'0 : t₀ ≤ t' := by omega
    have ht'1 : t₁ ≤ t' := by omega
    set b : ℕ := 2 ^ (2 * n) with hb
    have hcong : ∀ (φ : ℤ[X] →+* ZMod b) (u v : ℕ → ZMod b), (∀ j < r + 1, u j = v j) →
        MvPolynomial.eval₂ φ u P = MvPolynomial.eval₂ φ v P := by
      intro φ u v huv
      refine MvPolynomial.eval₂_congr _ _ _ @fun i c hi hc => huv i (hr i ?_)
      rw [MvPolynomial.mem_vars_iff_mem_support]
      exact ⟨c, MvPolynomial.mem_support_iff.2 hc, hi⟩
    have hTz : ((T : ℕ) : ZMod b) = 0 := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd (T : ℤ) b).2 (by rw [hb]; push_cast; exact hTb)
      simpa using this
    let H : ℕ → ZMod b := fun j => if j < r + 1 then ((2 ^ n * g (t' + j) : ℤ) : ZMod b) else 0
    have hHH : ∀ i j, H i * H j = 0 := by
      intro i j
      simp only [H]
      split_ifs
      · rw [← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd, hb]
        push_cast
        exact ⟨g (t' + i) * g (t' + j), by rw [two_mul, pow_add]; ring⟩
      all_goals simp
    have h1 := taylor_sq_zero ((Int.castRingHom (ZMod b)).comp (Polynomial.evalRingHom (t' : ℤ)))
      (Finset.range (r + 1)) (fun j => ((x (t' + j) : ℤ) : ZMod b)) H (fun i _ j _ => hHH i j)
      (fun j hj => by simp only [H]; rw [if_neg (by simpa using hj)]) P
    have h2 : ((recVal x P (t' + T) : ℤ) : ZMod b) = MvPolynomial.eval₂
        ((Int.castRingHom (ZMod b)).comp (Polynomial.evalRingHom (t' : ℤ)))
        (fun j => ((x (t' + j) : ℤ) : ZMod b) + H j) P := by
      rw [recVal_cast, evalHom_congr (n' := t') (by push_cast; rw [hTz, add_zero])]
      refine hcong _ _ _ fun j hj => ?_
      simp only [H]
      rw [if_pos hj, ← Int.cast_add, ← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd, hb]
      push_cast
      have h3 := hx (t' + j) (by omega)
      convert h3 using 1
      rw [show t' + T + j = t' + j + T by ring]; ring
    rw [← h2, ← recVal_cast] at h1
    have h3 : ((recVal x P (t' + T) - recVal x P t' - 2 ^ n * ∑ j ∈ Finset.range (r + 1),
        recVal x (MvPolynomial.pderiv j P) t' * g (t' + j) : ℤ) : ZMod b) = 0 := by
      rw [Int.cast_sub, Int.cast_sub, h1, Finset.mul_sum, Int.cast_sum, add_sub_cancel_left, sub_eq_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [H]
      rw [if_pos (Finset.mem_range.1 hj), ← recVal_cast, ← Int.cast_mul]
      congr 1; ring
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, hb] at h3
    push_cast at h3
    have h4 : (2 : ℤ) ^ (n + a + 1) ∣ 2 ^ (2 * n) := pow_dvd_pow 2 (by omega)
    have h5 := ((ht₁ (t' + T) (by omega)).1.sub (ht₁ t' ht'1).1).sub (h4.trans h3)
    rw [sub_sub_cancel, show n + a + 1 = n + (a + 1) by ring, pow_add] at h5
    have h6 := (mul_dvd_mul_iff_left (pow_ne_zero n (two_ne_zero (α := ℤ)))).1 h5
    have h7 : (2 ^ (a + 1) : ℤ) ∣ ∑ j ∈ Finset.range (r + 1), 2 ^ a * s j * g (t' + j) := by
      have h8 : (2 ^ (a + 1) : ℤ) ∣ ∑ j ∈ Finset.range (r + 1),
          (recVal x (MvPolynomial.pderiv j P) t' - 2 ^ a * s j) * g (t' + j) :=
        Finset.dvd_sum fun j _ => (hper j k).mul_right _
      have h9 := h6.sub h8
      rw [← Finset.sum_sub_distrib] at h9
      convert h9 using 1
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [show ∑ j ∈ Finset.range (r + 1), 2 ^ a * s j * g (t' + j) = 2 ^ a * ∑ j ∈ Finset.range (r + 1), s j * g (t' + j) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring, pow_succ] at h7
    exact (mul_dvd_mul_iff_left (pow_ne_zero a (two_ne_zero (α := ℤ)))).1 h7
  -- all residues modulo `N`
  have hgN : ∀ m, ∀ t ≥ t₀, (2 : ℤ) ∣ g (t + m * (2 * n + 1)) - g t := by
    intro m
    induction m with
    | zero => intro t _; simp
    | succ m ih =>
      intro t ht
      have h1 := (hg (t + m * (2 * n + 1)) (by omega)).add (ih t ht)
      convert h1 using 1
      rw [show t + (m + 1) * (2 * n + 1) = t + m * (2 * n + 1) + (2 * n + 1) by ring]; ring
  have hgN' : ∀ u v, t₀ ≤ u → t₀ ≤ v → u ≡ v [MOD 2 * n + 1] → (2 : ℤ) ∣ g u - g v := by
    intro u v hu hv huv
    rcases le_total u v with hle | hle
    · obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd' hle).1 huv
      have h1 := hgN m u hu
      rw [show u + m * (2 * n + 1) = v by rw [mul_comm, ← hm]; omega] at h1
      rw [← dvd_neg, neg_sub]; exact h1
    · obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd' hle).1 huv.symm
      have h1 := hgN m v hv
      rwa [show v + m * (2 * n + 1) = u by rw [mul_comm, ← hm]; omega] at h1
  have hfin := hnd r s hrn (fun u hu => by
    obtain ⟨k, hk⟩ : ∃ k, t + k * T ≡ u [MOD 2 * n + 1] := by
      obtain ⟨y, -, hy⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop (by omega)
      have hy' : T * y ≡ 1 [MOD 2 * n + 1] := by
        rw [Nat.ModEq, hy, Nat.mod_eq_of_lt (by omega)]
      refine ⟨y * (u + 2 * n * t), ?_⟩
      have h1 := (hy'.mul_right (u + 2 * n * t)).add_left t
      rw [one_mul, show t + (u + 2 * n * t) = u + (2 * n + 1) * t by ring] at h1
      rw [show t + y * (u + 2 * n * t) * T = t + T * y * (u + 2 * n * t) by ring]
      exact h1.trans (by simp [Nat.ModEq])
    have h1 : (2 : ℤ) ∣ ∑ j ∈ Finset.range (r + 1), s j * (g (u + j) - g (t + k * T + j)) :=
      Finset.dvd_sum fun j _ => (hgN' _ _ (by omega) (by omega) (hk.symm.add_right j)).mul_left _
    have h2 := h1.add (key k)
    rw [← Finset.sum_add_distrib] at h2
    convert h2 using 1
    exact Finset.sum_congr rfl fun j _ => by ring)
  apply hj₀
  by_cases hj : j₀ < r + 1
  · obtain ⟨z, hz⟩ := hfin j₀ (Finset.mem_range.2 hj)
    exact ⟨z, by rw [hs, hz, pow_succ]; ring⟩
  · rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars fun h => hj (hr _ h)]
    simp [recVal]

/-- **Theorem R over the integers**: some power of 2 does not divide `P(n, x_n, …)`, for infinitely many `n`. -/
theorem RecGood.nondvd {x : ℕ → ℤ} (h : RecGood x) : ∀ (e : ℕ) (P : MvPolynomial ℕ ℤ[X]), P.totalDegree ≤ e → P ≠ 0 →
    ∃ M : ℕ, ∃ᶠ t in atTop, ¬ (2 ^ M : ℤ) ∣ recVal x P t := by
  classical
  intro e
  induction e with
  | zero =>
    intro P hP hP0
    obtain ⟨p, rfl⟩ : ∃ p, P = MvPolynomial.C p := ⟨_, MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 (by omega)⟩
    have hp : p ≠ 0 := fun h => hP0 (by rw [h, MvPolynomial.C_0])
    obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, p.eval (n₀ : ℤ) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      refine hp (Polynomial.eq_zero_of_infinite_isRoot p ((Set.infinite_range_of_injective
        (Nat.cast_injective (R := ℤ))).mono ?_))
      rintro _ ⟨n, rfl⟩
      exact hcon n
    refine ⟨(p.eval (n₀ : ℤ)).natAbs, frequently_atTop.2 fun K => ⟨n₀ + K * 2 ^ (p.eval (n₀ : ℤ)).natAbs, ?_, ?_⟩⟩
    · have := Nat.one_le_two_pow (n := (p.eval (n₀ : ℤ)).natAbs); nlinarith
    · intro hd
      set M := (p.eval (n₀ : ℤ)).natAbs with hM
      have h1 : recVal x (MvPolynomial.C p) (n₀ + K * 2 ^ M) = p.eval ((n₀ + K * 2 ^ M : ℕ) : ℤ) := by simp [recVal]
      rw [h1] at hd
      have h2 := Polynomial.sub_dvd_eval_sub ((n₀ + K * 2 ^ M : ℕ) : ℤ) (n₀ : ℤ) p
      have h3 : (2 ^ M : ℤ) ∣ ((n₀ + K * 2 ^ M : ℕ) : ℤ) - n₀ := ⟨K, by push_cast; ring⟩
      have h4 := hd.sub (h3.trans h2)
      rw [sub_sub_cancel] at h4
      have h5 := Int.natAbs_dvd_natAbs.2 h4
      rw [← hM, Int.natAbs_pow] at h5
      have h6 := Nat.le_of_dvd (Int.natAbs_pos.2 hn₀) h5
      exact absurd h6 (not_le.2 (Nat.lt_two_pow_self))
  | succ e ih =>
    intro P hP hP0
    by_cases hv : P.vars = ∅
    · refine ih P ?_ hP0
      rw [MvPolynomial.vars_eq_empty_iff_eq_C] at hv
      rw [hv, MvPolynomial.totalDegree_C]; exact Nat.zero_le _
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hv
    -- the derivative
    have hS0 : MvPolynomial.pderiv i P ≠ 0 := by
      obtain ⟨u, hu, hiu⟩ := (MvPolynomial.mem_vars_iff_mem_support i).1 hi
      have hiu' : u i ≠ 0 := Finsupp.mem_support_iff.1 hiu
      intro h0
      have h1 := congrArg (MvPolynomial.coeff (u - Finsupp.single i 1)) h0
      rw [coeff_pderiv', MvPolynomial.coeff_zero] at h1
      have h2 : u - Finsupp.single i 1 + Finsupp.single i 1 = u :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hiu'))
      rw [h2] at h1
      rcases mul_eq_zero.1 h1 with h3 | h3
      · exact MvPolynomial.mem_support_iff.1 hu h3
      · exact absurd h3 (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))
    have hSd : (MvPolynomial.pderiv i P).totalDegree ≤ e := totalDegree_pderiv' i P hP
    obtain ⟨M₀, hM₀⟩ := ih _ hSd hS0
    -- the least `a`
    let Q : ℕ → Prop := fun a => ∃ᶠ t in atTop, ∃ j, ¬ (2 ^ (a + 1) : ℤ) ∣ recVal x (MvPolynomial.pderiv j P) t
    have hQ : ∃ a, Q a := ⟨M₀, hM₀.mono fun t ht => ⟨i, fun h => ht ((pow_dvd_pow 2 (Nat.le_succ _)).trans h)⟩⟩
    let a := Nat.find hQ
    have ha' : Q a := Nat.find_spec hQ
    have ha : ∀ᶠ t in atTop, ∀ j, (2 ^ a : ℤ) ∣ recVal x (MvPolynomial.pderiv j P) t := by
      rcases Nat.eq_zero_or_pos a with h0 | h0
      · rw [h0]; exact Eventually.of_forall fun t j => by simp
      · have h1 : ¬ Q (a - 1) := Nat.find_min hQ (by omega)
        simp only [Q, not_frequently, not_exists, not_not] at h1
        rwa [Nat.sub_add_cancel h0] at h1
    obtain ⟨r, hr⟩ : ∃ r, ∀ j ∈ P.vars, j < r + 1 :=
      ⟨P.vars.sup id, fun j hj => Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)⟩
    obtain ⟨n, hn1, hn2, hn3⟩ := exists_half_prime (a + 1 + r + 1)
    exact ⟨n + a + 1, (h n hn2 hn3).step P hr (by omega) (by omega) ha ha'⟩

/-- **Strong form.**  For every nonzero `P` and every `m` there are `c`, `d > 0` such that `P(n, x_n, …) ≠ 0` for
`n = c + dk + j`, all `k` and all `j < m`. -/
theorem RecGood.run {x : ℕ → ℤ} (h : RecGood x) (P : MvPolynomial ℕ ℤ[X]) (hP : P ≠ 0) (m : ℕ) :
    ∃ c d : ℕ, 0 < d ∧ ∀ k, ∀ j < m, recVal x P (c + d * k + j) ≠ 0 := by
  classical
  let Pr := ∏ j ∈ Finset.range m, shiftP j P
  have hPr : Pr ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => (map_ne_zero_iff _ (shiftP_injective j)).2 hP
  have hval : ∀ t, recVal x Pr t = ∏ j ∈ Finset.range m, recVal x P (t + j) := by
    intro t
    have h1 := map_prod (MvPolynomial.eval₂Hom (Polynomial.evalRingHom (t : ℤ)) fun j => x (t + j))
      (fun j => shiftP j P) (Finset.range m)
    refine h1.trans (Finset.prod_congr rfl fun j _ => recVal_shiftP x P j t)
  obtain ⟨M, hM⟩ := h.nondvd _ Pr le_rfl hPr
  obtain ⟨n, hn1, hn2, hn3⟩ := exists_half_prime M
  obtain ⟨T, g, t₀, -, hT0, hTb, hx, -, -⟩ := h n hn2 hn3
  obtain ⟨c, hc, hcM⟩ := (frequently_atTop.1 hM) t₀
  have hpow : (2 : ℤ) ^ M ∣ 2 ^ (2 * n) := pow_dvd_pow 2 (by omega)
  refine ⟨c, T, hT0, fun k j hj h0 => hcM ?_⟩
  have h1 := recVal_period (b := 2 ^ M) (T := T) (t₀ := t₀) (x := x) (by push_cast; exact hpow.trans hTb)
    (fun t ht => by
      push_cast
      have h2 := (hpow.trans (hx t ht)).add ((pow_dvd_pow (2 : ℤ) hn1).mul_right (g t))
      convert h2 using 1; ring) Pr c hc k
  have h2 : recVal x Pr (c + k * T) = 0 := by
    rw [hval]
    exact Finset.prod_eq_zero (Finset.mem_range.2 hj) (by rw [mul_comm k T]; exact h0)
  rw [h2, Int.cast_zero, eq_comm, ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
  push_cast at h1
  exact h1

end

end HT
#print axioms HT.RecAt.step
#print axioms HT.RecGood.run
