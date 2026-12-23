import HTEisTau

/-!
# HTRamanujan: Ramanujan's differential equations for `E2`, `E4`, `E6` as identities of formal power series

    12 D E2 = E2² - E4,      3 D E4 = E2 E4 - E6,      2 D E6 = E2 E6 - E4²,       D = q d/dq.

`E2, E4, E6` are the divisor-sum series of HTEisDefs.  Proof (Ramanujan 1916): the coefficients of `t^3, t^5, t^7` in
(J1) and of `t^6` in (J2) (HTEisTau) are four convolution identities `conv3`, `conv5`, `conv7a`, `conv7b` between the
`F_r = ∑ σ_r(N) q^N`; `conv7b` is `E8 = E4²`.  Everything is over `ℚ` and is then mapped to any commutative `ℚ`-algebra.
-/

namespace HT.UN

open PowerSeries Finset

noncomputable section

set_option linter.unusedSimpArgs false

local notation "𝕋" => PowerSeries ℚ

theorem C_mul_mul_C_mul (a b : ℚ) (F G : ℚ⟦X⟧) : C a * F * (C b * G) = C (a * b) * (F * G) := by
  rw [map_mul]; ring

theorem coeffQ_ofNat_mul (n : ℕ) [n.AtLeastTwo] (f : ℚ⟦X⟧) (N : ℕ) :
    coeff N ((ofNat(n) : ℚ⟦X⟧) * f) = (ofNat(n) : ℚ) * coeff N f := coeff_ofNat_mul' ℚ n f N

theorem conv3 : 5 * Fs ℚ 3 = 12 * (Fs ℚ 1 * Fs ℚ 1) - Fs ℚ 1 + 6 * Dq (Fs ℚ 1) := by
  have h := tau_J1 2
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := coeff_bt2_vals
  have hX : tau 2 (Xe et ent) = _ := tau_Xe 1
  have hG : tau 2 (Gs 𝕋) = 0 := tau_Gs_succ 1
  simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.reduceSub, Nat.sub_zero, Nat.sub_self,
    hX, hG, tau_So, tau_Ce, C_mul_mul_C_mul, b0, b1, b2, b3] at h
  ext N
  have hN := congrArg (coeff N) h
  simp only [map_add, map_sub, coeff_C_mul, coeffQ_ofNat_mul, map_zero, mul_zero] at hN ⊢
  norm_num [Nat.factorial] at hN
  linear_combination (-3 : ℚ) * hN

theorem conv5 : 21 * Fs ℚ 5 = 240 * (Fs ℚ 1 * Fs ℚ 3) + 30 * Dq (Fs ℚ 3) - 10 * Fs ℚ 3 + Fs ℚ 1 := by
  have h := tau_J1 4
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := coeff_bt2_vals
  have hX : tau 4 (Xe et ent) = _ := tau_Xe 3
  have hG : tau 4 (Gs 𝕋) = 0 := tau_Gs_succ 3
  simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.reduceSub, Nat.sub_zero, Nat.sub_self,
    hX, hG, tau_So, tau_Ce, C_mul_mul_C_mul, b0, b1, b2, b3, b4, b5,
    show Fs ℚ 3 * Fs ℚ 1 = Fs ℚ 1 * Fs ℚ 3 from mul_comm _ _] at h
  ext N
  have hN := congrArg (coeff N) h
  simp only [map_add, map_sub, coeff_C_mul, coeffQ_ofNat_mul, map_zero, mul_zero] at hN ⊢
  norm_num [Nat.factorial] at hN
  linear_combination (-180 : ℚ) * hN

theorem conv7a : 42 * Dq (Fs ℚ 5) + 840 * (Fs ℚ 3 * Fs ℚ 3) + 504 * (Fs ℚ 1 * Fs ℚ 5) + 7 * Fs ℚ 3
    = 27 * Fs ℚ 7 + 21 * Fs ℚ 5 + Fs ℚ 1 := by
  have h := tau_J1 6
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := coeff_bt2_vals
  have hX : tau 6 (Xe et ent) = _ := tau_Xe 5
  have hG : tau 6 (Gs 𝕋) = 0 := tau_Gs_succ 5
  simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.reduceSub, Nat.sub_zero, Nat.sub_self,
    hX, hG, tau_So, tau_Ce, C_mul_mul_C_mul, b0, b1, b2, b3, b4, b5, b6, b7,
    show Fs ℚ 5 * Fs ℚ 1 = Fs ℚ 1 * Fs ℚ 5 from mul_comm _ _] at h
  ext N
  have hN := congrArg (coeff N) h
  simp only [map_add, map_sub, coeff_C_mul, coeffQ_ofNat_mul, map_zero, mul_zero] at hN ⊢
  norm_num [Nat.factorial] at hN
  linear_combination (7560 : ℚ) * hN

theorem Fs_mul_C_mul (r : ℕ) (c : ℚ) (G : ℚ⟦X⟧) : Fs ℚ r * (C c * G) = C c * (Fs ℚ r * G) :=
  mul_left_comm _ _ _

/-- `E8 = E4²` -/
theorem conv7b : Fs ℚ 7 = Fs ℚ 3 + 120 * (Fs ℚ 3 * Fs ℚ 3) := by
  have h := tau_J2 4
  obtain ⟨k0, k1, k2, k3, k4, k5, k6⟩ := coeff_kap_vals
  have hH : tau 4 (Hs 𝕋) = 0 := tau_Hs_succ 3
  have hG1 : tau 1 (Gs 𝕋) = 0 := tau_Gs_succ 0
  have hG2 : tau 2 (Gs 𝕋) = 0 := tau_Gs_succ 1
  have hG3 : tau 3 (Gs 𝕋) = 0 := tau_Gs_succ 2
  have hG4 : tau 4 (Gs 𝕋) = 0 := tau_Gs_succ 3
  have hG5 : tau 5 (Gs 𝕋) = 0 := tau_Gs_succ 4
  have hG6 : tau 6 (Gs 𝕋) = 0 := tau_Gs_succ 5
  simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.reduceSub, Nat.sub_zero, Nat.sub_self,
    hH, hG1, hG2, hG3, hG4, hG5, hG6, tau_Gs_zero, tau_Ce, tau_Le, C_mul_mul_C_mul, Fs_mul_C_mul,
    k0, k1, k2, k3, k4, k5, k6, zero_mul, mul_zero, add_zero,
    show Fs ℚ 5 * Fs ℚ 1 = Fs ℚ 1 * Fs ℚ 5 from mul_comm _ _] at h
  ext N
  have hN := congrArg (coeff N) h
  simp only [map_add, map_sub, coeff_C_mul, coeffQ_ofNat_mul, map_zero] at hN ⊢
  norm_num [Nat.factorial] at hN
  linear_combination (-20 : ℚ) * hN

/-! ### Ramanujan's equations -/

theorem Dq_ofNat_mul' {R : Type*} [CommRing R] (n : ℕ) [n.AtLeastTwo] (F : R⟦X⟧) :
    Dq ((ofNat(n) : R⟦X⟧) * F) = (ofNat(n) : R⟦X⟧) * Dq F := by
  have h0 : Dq (OfNat.ofNat n : R⟦X⟧) = 0 := by
    rw [← map_ofNat (C (R := R)) n]; exact Dq_C _
  rw [Dq_mul, h0, zero_mul, zero_add]

theorem ramanujan_E2_rat : 12 * Dq (E2 ℚ) = E2 ℚ ^ 2 - E4 ℚ := by
  simp only [E2, E4, Dq_sub, Dq_add, Dq_one, Dq_ofNat_mul']
  linear_combination (48 : ℚ⟦X⟧) * conv3

theorem ramanujan_E4_rat : 3 * Dq (E4 ℚ) = E2 ℚ * E4 ℚ - E6 ℚ := by
  simp only [E2, E4, E6, Dq_sub, Dq_add, Dq_one, Dq_ofNat_mul']
  linear_combination (-24 : ℚ⟦X⟧) * conv5

theorem ramanujan_E6_rat : 2 * Dq (E6 ℚ) = E2 ℚ * E6 ℚ - E4 ℚ ^ 2 := by
  simp only [E2, E4, E6, Dq_sub, Dq_add, Dq_one, Dq_ofNat_mul']
  linear_combination (-24 : ℚ⟦X⟧) * conv7a - 648 * conv7b

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- **Ramanujan, I.**  `12 q dE2/dq = E2² - E4` -/
theorem ramanujan_E2 : 12 * Dq (E2 R) = E2 R ^ 2 - E4 R := by
  have h := congrArg (PowerSeries.map (algebraMap ℚ R)) ramanujan_E2_rat
  simpa only [map_mul, map_sub, map_pow, map_ofNat, map_Dq, map_E2, map_E4] using h

/-- **Ramanujan, II.**  `3 q dE4/dq = E2 E4 - E6` -/
theorem ramanujan_E4 : 3 * Dq (E4 R) = E2 R * E4 R - E6 R := by
  have h := congrArg (PowerSeries.map (algebraMap ℚ R)) ramanujan_E4_rat
  simpa only [map_mul, map_sub, map_pow, map_ofNat, map_Dq, map_E2, map_E4, map_E6] using h

/-- **Ramanujan, III.**  `2 q dE6/dq = E2 E6 - E4²` -/
theorem ramanujan_E6 : 2 * Dq (E6 R) = E2 R * E6 R - E4 R ^ 2 := by
  have h := congrArg (PowerSeries.map (algebraMap ℚ R)) ramanujan_E6_rat
  simpa only [map_mul, map_sub, map_pow, map_ofNat, map_Dq, map_E2, map_E4, map_E6] using h

end

end HT.UN
#print axioms HT.UN.conv3
#print axioms HT.UN.conv5
#print axioms HT.UN.conv7a
#print axioms HT.UN.conv7b
#print axioms HT.UN.ramanujan_E2
#print axioms HT.UN.ramanujan_E4
#print axioms HT.UN.ramanujan_E6
