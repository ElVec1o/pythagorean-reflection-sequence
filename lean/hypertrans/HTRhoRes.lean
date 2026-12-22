import HTRhoLoc

/-!
# Lemma 5.7, continued: the residues of `ρ'_j`
-/

namespace HT

open Polynomial LaurentSeries Filter

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {W : Type*} [CommRing W] [IsDomain W] (B : RootPlace W W) (i : ℕ)

local notation "ι" => RingHom.id W

lemma tau_rel (n : ℕ) : ∑ p ∈ Finset.antidiagonal n, rp W p.1 * tau W p.2 =
    PowerSeries.X ^ n * tau W n := by
  have := congrArg (PowerSeries.coeff n) (Rz_mul_Fz W)
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_rescale] at this
  simpa [Fz, rp] using this

lemma coeff_kill {R : Type*} [CommRing R] {k : ℕ} {f : PowerSeries R}
    (h : ∀ j < k, PowerSeries.coeff j f = 0) : PowerSeries.X ^ k ∣ f :=
  PowerSeries.X_pow_dvd_iff.2 h

/-- The algebra behind `π(z) ≡ π_{N-1} z^{N-1}/f_ζ(z)²`. -/
lemma residue_algebra {R : Type*} [CommRing R] [IsDomain R] {c : R} {n : ℕ} {a b K T : PowerSeries R}
    (hb : PowerSeries.X ^ n ∣ b)
    (h1 : PowerSeries.X ^ (2 * n) ∣ b * K - PowerSeries.C c * a * PowerSeries.rescale c b)
    (h2 : PowerSeries.X ^ n ∣ a * K - 1) (h3 : PowerSeries.X ^ n ∣ a * T - PowerSeries.rescale c T)
    (j : ℕ) (hj : j < 2 * n) (hc : 1 - c ^ (j + 1) ≠ 0) : PowerSeries.coeff j (b * T ^ 2) = 0 := by
  have hb' : PowerSeries.X ^ n ∣ PowerSeries.rescale c b := by
    refine PowerSeries.X_pow_dvd_iff.2 fun m hm => ?_
    rw [PowerSeries.coeff_rescale, PowerSeries.X_pow_dvd_iff.1 hb m hm, mul_zero]
  have key : PowerSeries.X ^ (2 * n) ∣
      b * T ^ 2 - PowerSeries.C c * PowerSeries.rescale c (b * T ^ 2) := by
    have e : b * T ^ 2 - PowerSeries.C c * PowerSeries.rescale c (b * T ^ 2) =
        T ^ 2 * a * (b * K - PowerSeries.C c * a * PowerSeries.rescale c b) -
          T ^ 2 * (b * (a * K - 1)) +
        PowerSeries.C c * (a * T + PowerSeries.rescale c T) *
          (PowerSeries.rescale c b * (a * T - PowerSeries.rescale c T)) := by
      rw [map_mul, map_pow]; ring
    rw [e]
    refine ((h1.mul_left _).sub (Dvd.dvd.mul_left ?_ _)).add (Dvd.dvd.mul_left ?_ _)
    · rw [two_mul, pow_add]; exact mul_dvd_mul hb h2
    · rw [two_mul, pow_add]; exact mul_dvd_mul hb' h3
  have h4 := PowerSeries.X_pow_dvd_iff.1 key j hj
  rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale] at h4
  refine (mul_eq_zero.1 (?_ : (1 - c ^ (j + 1)) * _ = 0)).resolve_left hc
  rw [pow_succ]; linear_combination h4

/-- **Lemma 5.7.** -/
theorem rho_local : ∃ (a b T : PowerSeries (PowerSeries W)) (β : W),
    (∀ j, j + 1 < B.N i → PowerSeries.coeff j b = 0) ∧
    (∀ j, j + 2 < 2 * B.N i →
      Rel ι (B.c i) (rp W j) (PA (PowerSeries.coeff j a) (PowerSeries.coeff j b))) ∧
    (∀ j, j + 1 < B.N i → Rel ι (B.c i) (tau W j) (PA (PowerSeries.coeff j T) 0)) ∧
    PowerSeries.coeff 0 a = 1 ∧ PowerSeries.coeff 0 T = 1 ∧ IsUnit β ∧
    ∀ j, j + 2 < 2 * B.N i → PowerSeries.coeff j
      (PowerSeries.map PowerSeries.constantCoeff b * PowerSeries.map PowerSeries.constantCoeff T ^ 2) =
        if j + 1 = B.N i then β else 0 := by
  have hN := B.hN i
  have H1 : ∀ j, ∃ a b : PowerSeries W, (j + 1 < B.N i → b = 0) ∧
      (j + 2 < 2 * B.N i → Rel ι (B.c i) (rp W j) (PA a b)) := fun j => by
    by_cases h : j + 2 < 2 * B.N i
    · obtain ⟨a, b, h1, h2⟩ := rp_pole B i j h
      exact ⟨a, b, h1, fun _ => h2⟩
    · exact ⟨0, 0, fun _ => rfl, fun h' => absurd h' h⟩
  have H2 : ∀ n, ∃ a b : PowerSeries W, (n + 1 < B.N i → b = 0) ∧ (n + 1 = B.N i → IsUnit b) ∧
      (n < B.N i → Rel ι (B.c i) (tau W n) (PA a b)) := fun n => by
    by_cases h : n < B.N i
    · obtain ⟨a, b, h1, h2, h3⟩ := tau_pole B i n h
      exact ⟨a, b, h1, h2, fun _ => h3⟩
    · exact ⟨0, 0, fun _ => rfl, fun h' => by omega, fun h' => absurd h' h⟩
  choose a b hb hr using H1
  choose t u hu huu ht using H2
  set c := B.c i with hc
  have hone : ∀ {x y : PowerSeries W}, y = 0 → Rel ι c 1 (PA x y) → x = 1 := by
    intro x y hy h
    have h1 := (Rel.qpow c 0)
    rw [pow_zero, pow_zero] at h1
    have h2 := h.PA_unique h1
    rw [hy, add_zero, add_zero] at h2
    exact mul_left_cancel₀ PowerSeries.X_ne_zero h2
  have ha0 : a 0 = 1 := hone (hb 0 (by omega)) (by rw [← rp_zero]; exact hr 0 (by omega))
  have ht0 : t 0 = 1 := hone (hu 0 (by omega)) (by rw [← tau_zero]; exact ht 0 (by omega))
  -- the Riccati equation
  let lin : ℕ → PowerSeries W := fun m => if m = 0 then 1 + qh c else if m = 1 then -(1 - qh c) else 0
  have hlin : ∀ m, Rel ι c (PowerSeries.coeff m (PowerSeries.C (1 + PowerSeries.X : PowerSeries W) -
      PowerSeries.C (1 - PowerSeries.X) * PowerSeries.X)) (PA (lin m) 0) := by
    intro m
    have h1 := Rel.polyPA c (1 + Polynomial.X)
    have h2 := Rel.polyPA c (-(1 - Polynomial.X))
    have h3 := Rel.polyPA c 0
    rw [map_add, map_one, xpandS_X] at h1
    rw [map_neg, map_sub, map_one, xpandS_X] at h2
    rw [map_zero] at h3
    rcases m with _ | _ | m
    · simpa [lin] using h1
    · simpa [lin, PowerSeries.coeff_X, PowerSeries.coeff_C] using h2
    · simpa [lin, PowerSeries.coeff_X, PowerSeries.coeff_C] using h3
  let k : ℕ → PowerSeries W := fun m => lin m - qh c * (qh c ^ m * a m)
  have hk : ∀ m, m + 2 < 2 * B.N i → Rel ι c (PowerSeries.coeff m (Kz W))
      (PA (k m) (-(qh c * (qh c ^ m * b m)))) := by
    intro m hm
    rw [Kz_coeff]
    have h1 := (hlin m).sub ((Rel.qpow c 1).mul ((Rel.qpow c m).mul (hr m hm)))
    rw [PA_mul (zero_mul _), PA_mul (zero_mul _), pow_one, pow_one] at h1
    convert h1 using 1
    simp only [k, PA, map_sub, map_neg, map_mul, map_add, map_zero, zero_mul, add_zero, mul_zero]
    ring
  have hric : ∀ j, j + 2 < 2 * B.N i →
      PowerSeries.X * (∑ p ∈ Finset.antidiagonal j, a p.1 * k p.2) +
        ∑ p ∈ Finset.antidiagonal j, (a p.1 * -(qh c * (qh c ^ p.2 * b p.2)) + b p.1 * k p.2) =
      PowerSeries.X * if j = 0 then 1 else 0 := by
    intro j hj
    have h1 : Rel ι c (if j = 0 then 1 else 0) (PA (if j = 0 then 1 else 0) 0) := by
      split_ifs
      · simpa using Rel.qpow c 0
      · simpa using Rel.polyPA c 0
    replace h1 : Rel ι c (∑ p ∈ Finset.antidiagonal j, rp W p.1 * PowerSeries.coeff p.2 (Kz W))
        (PA (if j = 0 then 1 else 0) 0) := by rw [rp_ricc]; exact h1
    have h2 := Rel.sum (ψ := ι) (c := c) (Finset.antidiagonal j) (g := fun p => rp W p.1 *
      PowerSeries.coeff p.2 (Kz W)) (y := fun p => PA (a p.1) (b p.1) *
        PA (k p.2) (-(qh c * (qh c ^ p.2 * b p.2)))) fun p hp => by
          have := Finset.mem_antidiagonal.1 hp
          exact (hr _ (by omega)).mul (hk _ (by omega))
    rw [Finset.sum_congr rfl fun p hp => PA_mul (by
      have := Finset.mem_antidiagonal.1 hp
      rcases lt_or_ge (p.1 + 1) (B.N i) with h | h
      · rw [hb _ h, zero_mul]
      · rw [hb p.2 (by omega)]; ring), PA_sum] at h2
    simpa using h2.PA_unique h1
  -- the relation `R(z) F(z) = F(qz)`
  have hlinr : ∀ j, j < B.N i →
      PowerSeries.X * (∑ p ∈ Finset.antidiagonal j, a p.1 * t p.2) +
        ∑ p ∈ Finset.antidiagonal j, (a p.1 * u p.2 + b p.1 * t p.2) =
      PowerSeries.X * (qh c ^ j * t j) + qh c ^ j * u j := by
    intro j hj
    have h1 := (Rel.qpow c j).mul (ht j hj)
    rw [← tau_rel, PA_mul (zero_mul _), zero_mul, add_zero] at h1
    have h2 := Rel.sum (ψ := ι) (c := c) (Finset.antidiagonal j) (g := fun p => rp W p.1 *
      tau W p.2) (y := fun p => PA (a p.1) (b p.1) * PA (t p.2) (u p.2)) fun p hp => by
          have := Finset.mem_antidiagonal.1 hp
          exact (hr _ (by omega)).mul (ht _ (by omega))
    rw [Finset.sum_congr rfl fun p hp => PA_mul (by
      have := Finset.mem_antidiagonal.1 hp
      rcases lt_or_ge (p.1 + 1) (B.N i) with h | h
      · rw [hb _ h, zero_mul]
      · rw [hu p.2 (by omega), mul_zero]), PA_sum] at h2
    exact h2.PA_unique h1
  let κ₀ := (PowerSeries.constantCoeff (R := W))
  have hq0 : κ₀ (qh c) = c := by simp [κ₀, qh]
  -- the residue at `N - 1`
  have hunit : IsUnit (κ₀ (b (B.N i - 1))) := by
    have h1 := congrArg κ₀ (hlinr (B.N i - 1) (by omega))
    simp only [map_add, map_mul, map_sum, map_pow, hq0] at h1
    rw [show κ₀ PowerSeries.X = 0 from PowerSeries.constantCoeff_X, zero_mul, zero_add, zero_mul, zero_add,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        fun x y => κ₀ (a x) * κ₀ (u y) + κ₀ (b x) * κ₀ (t y)] at h1
    obtain ⟨n, hn⟩ : ∃ n, B.N i - 1 = n + 1 := ⟨B.N i - 2, by omega⟩
    rw [hn] at h1 ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_eq_zero, Nat.sub_self, Nat.sub_zero, ha0,
      ht0, hb 0 (by omega), hu 0 (by omega), map_zero, map_one] at h1
    · have h2 : κ₀ (b (n + 1)) = -(1 - c ^ (n + 1)) * κ₀ (u (n + 1)) := by linear_combination h1
      rw [h2]
      refine IsUnit.mul (B.hcu i (n + 1) fun h => ?_).neg ((huu _ (by omega)).map _)
      have := Nat.le_of_dvd (by omega) h
      omega
    · intro m hm
      have := Finset.mem_range.1 hm
      rw [hu _ (by omega), hb _ (by omega)]; simp
  refine ⟨PowerSeries.mk a, PowerSeries.mk b, PowerSeries.mk t, κ₀ (b (B.N i - 1)),
    fun j hj => by rw [PowerSeries.coeff_mk, hb j hj],
    fun j hj => by simpa only [PowerSeries.coeff_mk] using hr j hj,
    fun j hj => by
      have := ht j (by omega)
      rw [hu j hj] at this
      simpa only [PowerSeries.coeff_mk] using this,
    by rw [PowerSeries.coeff_mk, ha0], by rw [PowerSeries.coeff_mk, ht0], hunit, fun j hj => ?_⟩
  have hbX : PowerSeries.X ^ (B.N i - 1) ∣ PowerSeries.map κ₀ (PowerSeries.mk b) :=
    coeff_kill fun m hm => by simp [hb m (by omega)]
  by_cases hjN : j + 1 = B.N i
  · rw [if_pos hjN]
    obtain ⟨g, hg⟩ := hbX
    have hj' : B.N i - 1 = j := by omega
    rw [hj'] at hg ⊢
    have h1 : PowerSeries.constantCoeff g = κ₀ (b j) := by
      have := congrArg (PowerSeries.coeff j) hg
      rw [PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self] at this
      simpa using this.symm
    change PowerSeries.coeff j (PowerSeries.map κ₀ (PowerSeries.mk b) * _) = _
    rw [hg, mul_assoc, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self]
    have h2 : PowerSeries.constantCoeff (PowerSeries.map κ₀ (PowerSeries.mk t)) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, PowerSeries.coeff_mk, ht0,
        map_one]
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_pow, h1]
    erw [h2]
    ring
  · rw [if_neg hjN]
    refine residue_algebra (n := B.N i - 1) (c := c) (a := PowerSeries.map κ₀ (PowerSeries.mk a))
      (K := PowerSeries.map κ₀ (PowerSeries.mk k)) hbX ?_ ?_ ?_ j (by omega) ?_
    · refine coeff_kill fun m hm => ?_
      have h1 := congrArg κ₀ (hric m (by omega))
      simp only [map_add, map_mul, map_sum] at h1
      rw [show κ₀ PowerSeries.X = 0 from PowerSeries.constantCoeff_X, zero_mul, zero_add, zero_mul,
        Finset.sum_add_distrib] at h1
      rw [map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
        Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib, add_comm, ← h1]
      congr 1
      · refine Finset.sum_congr rfl fun p _ => ?_
        simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_rescale, map_neg, map_mul,
          map_pow, hq0]
        ring
      · refine Finset.sum_congr rfl fun p _ => ?_
        simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk]
    · refine coeff_kill fun m hm => ?_
      have h1 := hric m (by omega)
      rw [Finset.sum_eq_zero (s := Finset.antidiagonal m) (f := fun p =>
        a p.1 * -(qh c * (qh c ^ p.2 * b p.2)) + b p.1 * k p.2) (fun p hp => by
          have := Finset.mem_antidiagonal.1 hp
          beta_reduce
          rw [hb _ (by omega), hb _ (by omega)]; ring), add_zero] at h1
      have h2 := congrArg κ₀ (mul_left_cancel₀ PowerSeries.X_ne_zero h1)
      rw [map_sub, PowerSeries.coeff_mul, PowerSeries.coeff_one, sub_eq_zero]
      simp only [map_sum, map_mul] at h2
      simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk]
      rw [h2]
      split_ifs <;> simp
    · refine coeff_kill fun m hm => ?_
      have h1 := hlinr m (by omega)
      rw [Finset.sum_eq_zero (s := Finset.antidiagonal m) (f := fun p => a p.1 * u p.2 + b p.1 * t p.2)
        (fun p hp => by
          have := Finset.mem_antidiagonal.1 hp
          beta_reduce
          rw [hb _ (by omega), hu _ (by omega)]; ring), hu m (by omega), mul_zero, add_zero, add_zero] at h1
      have h2 := congrArg κ₀ (mul_left_cancel₀ PowerSeries.X_ne_zero h1)
      rw [map_sub, PowerSeries.coeff_mul, sub_eq_zero]
      simp only [map_sum, map_mul, map_pow, hq0] at h2
      simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_rescale]
      exact h2
    · refine (B.hcu i (j + 1) ?_).ne_zero
      rintro ⟨s, hs⟩
      rcases s with _ | _ | s
      · omega
      · omega
      · nlinarith

end

end HT

#print axioms HT.rho_local
