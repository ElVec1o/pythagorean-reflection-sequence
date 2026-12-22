import SF6b

/-!
# SF7: the sector `k = 0`

`D² φ(W_0) = w_0 + ∑_{s≥1} w_s`.  The inner sum over the right chain is identified by comparing two generating
functions of the same weighted set (`chain_sum` against `chain_mu`, `chain_max`).
-/

namespace HT

open PowerSeries

noncomputable section

/-- The inner sum of `W0e`, without the factor of the left chain. -/
def innerK (P : ℕ → M3.PS) (ε : ℤ) (δ : Bool) (i : ℕ) : M3.PS :=
  M3.tsum fun i' => M3.mulMono (M3.j0 ε δ (M3.kHead i) (M3.kHead i')) (M3.chi0 ε δ i i') 1 (M3.kGF P i')

lemma inner_true {P : ℕ → M3.PS} (hP : M3.IsBulkSol P) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (i m : ℕ)
    (hi : (M3.kHead i - 1).natAbs = 2 * m + 1) : innerK P ε true i = M3.muV P m := by
  refine M3.gf_unique ?_ (M3.chain_mu P hP m ε hε)
  refine M3.gf_congr (fun _ => Iff.rfl) (fun L hL => ⟨?_, ?_⟩)
    (M3.chain_sum P hP (fun i' => M3.j0 ε true (M3.kHead i) (M3.kHead i')) (M3.chi0 ε true i))
  · beta_reduce
    rw [(M3.kind_head L hL).1, M3.j0]
    simp only [M3.dz, M3.dOne, if_true, mul_zero, mul_one, add_zero]
    rw [hi]
  · simp [M3.chi0]

lemma inner_false {P : ℕ → M3.PS} (hP : M3.IsBulkSol P) {ε : ℤ} (i K : ℕ)
    (hi : (M3.kHead i - 1 + ε).natAbs = K) :
    innerK P ε false i = M3.Ehalf P K (decide (M3.kHead i = 1 - ε)) := by
  refine M3.gf_unique ?_ (M3.chain_max P hP K _)
  refine M3.gf_congr (fun _ => Iff.rfl) (fun L hL => ⟨?_, ?_⟩)
    (M3.chain_sum P hP (fun i' => M3.j0 ε false (M3.kHead i) (M3.kHead i')) (M3.chi0 ε false i))
  · beta_reduce
    rw [(M3.kind_head L hL).1, M3.j0]
    simp only [M3.dz, M3.dOne, Bool.false_eq_true, if_false, mul_zero, mul_one, sub_zero]
    rw [hi]
  · simp only [M3.chi0, true_and, decide_eq_true_eq]
    congr 1
    simp only [and_comm]

namespace Tr
variable {A : Type*} [CommRing A] (T : Tr A)

lemma inner_summable {P : ℕ → M3.PS} (hP : M3.IsBulkSol P) (J c : ℕ → ℕ) :
    M3.Summable fun i' => M3.mulMono (J i') (c i') 1 (M3.kGF P i') := fun i' =>
  M3.ord_mono (M3.mulMono_ord _ _ _ _ _ (M3.kGF_ord P hP i')) (by omega)

lemma W0e_eq {P : ℕ → M3.PS} (hP : M3.IsBulkSol P) (ε : ℤ) (δ : Bool) :
    T.φ (M3.W0e P ε δ) = T.φ (M3.B0 P) * T.φ (innerK P ε δ 0) +
      qsum fun b => T.φ (M3.Qb P (b + 1)) *
        (T.φ (innerK P ε δ (2 * (b + 1))) + T.φ (innerK P ε δ (2 * (b + 1) + 1))) := by
  have hs2 : ∀ i, M3.Summable fun i' => M3.mulMono (M3.j0 ε δ (M3.kHead i) (M3.kHead i')) (M3.chi0 ε δ i i') 1
      (M3.mul (M3.kGF P i) (M3.kGF P i')) := fun i i' =>
    M3.ord_mono (M3.mulMono_ord _ _ _ _ _ (M3.mul_ord (M3.kGF_ord P hP i) (M3.kGF_ord P hP i'))) (by omega)
  have hs1 : M3.Summable fun i => M3.tsum fun i' =>
      M3.mulMono (M3.j0 ε δ (M3.kHead i) (M3.kHead i')) (M3.chi0 ε δ i i') 1
        (M3.mul (M3.kGF P i) (M3.kGF P i')) := fun i => M3.tsum_ord fun i' =>
    M3.ord_mono (M3.mulMono_ord _ _ _ _ _ (M3.mul_ord (M3.kGF_ord P hP i) (M3.kGF_ord P hP i'))) (by omega)
  have hin : ∀ i, T.φ (M3.tsum fun i' =>
      M3.mulMono (M3.j0 ε δ (M3.kHead i) (M3.kHead i')) (M3.chi0 ε δ i i') 1
        (M3.mul (M3.kGF P i) (M3.kGF P i'))) = T.φ (M3.kGF P i) * T.φ (innerK P ε δ i) := by
    intro i
    rw [T.tsum (hs2 i), innerK, T.tsum (inner_summable hP _ _), qsum_mul_left (T.dvd (inner_summable hP _ _))]
    refine qsum_congr fun i' => ?_
    rw [T.mulMono, T.mulMono, T.mul]; ring
  have hd : ∀ i, X ^ i ∣ T.φ (M3.kGF P i) * T.φ (innerK P ε δ i) := fun i =>
    (T.ord _ _ (M3.kGF_ord P hP i)).mul_right _
  have h01 : innerK P ε δ 1 = innerK P ε δ 0 := rfl
  have hd2 : ∀ b, X ^ b ∣ T.φ (M3.kGF P (2 * b)) * T.φ (innerK P ε δ (2 * b)) +
      T.φ (M3.kGF P (2 * b + 1)) * T.φ (innerK P ε δ (2 * b + 1)) := fun b =>
    ((pow_dvd_pow _ (by omega)).trans (hd (2 * b))).add ((pow_dvd_pow _ (by omega)).trans (hd (2 * b + 1)))
  rw [M3.W0e, T.tsum hs1, qsum_congr hin, qsum_regroup hd, qsum_ite hd2, h01]
  congr 1
  · rw [M3.B0, T.add, add_mul]; rfl
  · refine qsum_congr fun b => ?_
    rw [M3.kGF_even P (b + 1) (by omega), M3.kGF_odd P (b + 1) (by omega)]; ring

variable [IsDomain A] [CharZero A] (Λ : Ladder A) {P : ℕ → M3.PS}

omit T [IsDomain A] in
lemma two_ne : (2 : PowerSeries A) ≠ 0 := by
  intro h
  have := congrArg constantCoeff h
  rw [map_ofNat, map_zero] at this
  exact two_ne_zero this

lemma Qb_sol (hP : M3.IsBulkSol P) (b : ℕ) :
    T.D Λ * T.φ (M3.Qb P (b + 1)) = Q A ^ (b + 1) * Λ.p (b + 1) := by
  apply mul_left_cancel₀ two_ne
  have h1 := T.bulk_sol Λ hP b
  rw [M3.Q_exact P hP (b + 1) (by omega), T.add, Ladder.psi, if_neg (Nat.succ_ne_zero b)] at h1
  linear_combination h1

lemma part (hP : M3.IsBulkSol P) (ε : ℤ) (δ : Bool) (k u₀ : PowerSeries A) (u : ℕ → PowerSeries A)
    (h0 : k * (T.D Λ * T.φ (innerK P ε δ 0)) = u₀)
    (hu : ∀ b, k * (T.D Λ * (T.φ (innerK P ε δ (2 * (b + 1))) + T.φ (innerK P ε δ (2 * (b + 1) + 1)))) = u b) :
    k * (T.D Λ ^ 2 * T.φ (M3.W0e P ε δ)) = Λ.a 0 * u₀ + qsum fun b => Q A ^ (b + 1) * Λ.p (b + 1) * u b := by
  have hd : ∀ b, X ^ b ∣ T.φ (M3.Qb P (b + 1)) *
      (T.φ (innerK P ε δ (2 * (b + 1))) + T.φ (innerK P ε δ (2 * (b + 1) + 1))) := by
    intro b
    refine Dvd.dvd.mul_right (T.ord _ _ ?_) _
    rw [← M3.kGF_even P (b + 1) (by omega)]
    exact M3.ord_mono (M3.kGF_ord P hP _) (by omega)
  have h1 : k * T.D Λ ^ 2 * qsum (fun b => T.φ (M3.Qb P (b + 1)) *
      (T.φ (innerK P ε δ (2 * (b + 1))) + T.φ (innerK P ε δ (2 * (b + 1) + 1)))) =
      qsum fun b => Q A ^ (b + 1) * Λ.p (b + 1) * u b := by
    rw [qsum_mul_left hd]
    refine qsum_congr fun b => ?_
    rw [← hu, ← T.Qb_sol Λ hP]; ring
  rw [T.W0e_eq hP, ← h1, ← h0, ← T.B0_sol Λ hP]; ring

lemma part_true (hP : M3.IsBulkSol P) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    2 * (T.D Λ ^ 2 * T.φ (M3.W0e P ε true)) = Λ.a 0 * (X * (Λ.p 0 + Λ.h 0)) + qsum fun b =>
      Q A ^ (b + 1) * Λ.p (b + 1) * (X * (Λ.p b + Λ.h b) + X * (Λ.p (b + 1) + Λ.h (b + 1))) := by
  refine T.part Λ hP ε true 2 _ _ ?_ fun b => ?_
  · rw [inner_true hP hε 0 0 (by simp [M3.kHead]), ← mul_assoc, T.muV_sol Λ hP]
  · rw [inner_true hP hε _ b (by rw [M3.kHead_even _ (by omega)]; omega),
      inner_true hP hε _ (b + 1) (by rw [M3.kHead_odd _ (by omega)]; omega), ← T.muV_sol Λ hP b,
      ← T.muV_sol Λ hP (b + 1)]; ring

lemma part_plus (hP : M3.IsBulkSol P) :
    T.D Λ ^ 2 * T.φ (M3.W0e P 1 false) = Λ.a 0 * (Λ.p 0 + T.sg Λ) + qsum fun b =>
      Q A ^ (b + 1) * Λ.p (b + 1) * (2 * Λ.p (b + 1)) := by
  have h := T.part Λ hP 1 false 1 (Λ.p 0 + T.sg Λ) (fun b => 2 * Λ.p (b + 1)) ?_ fun b => ?_
  · simpa only [one_mul] using h
  · rw [one_mul, inner_false hP 0 (2 * 0) (by simp [M3.kHead]), T.Ehalf_sol Λ hP]
    simp [M3.kHead]
  · rw [inner_false hP _ (2 * (b + 1)) (by rw [M3.kHead_even _ (by omega)]; omega),
      inner_false hP _ (2 * (b + 1)) (by rw [M3.kHead_odd _ (by omega)]; omega),
      decide_eq_false (by rw [M3.kHead_even _ (by omega)]; omega),
      decide_eq_false (by rw [M3.kHead_odd _ (by omega)]; omega)]
    have := T.Ehalf_sol Λ hP (b + 1) false
    simp only [Bool.false_eq_true, if_false] at this
    linear_combination 2 * this

lemma part_minus (hP : M3.IsBulkSol P) :
    T.D Λ ^ 2 * T.φ (M3.W0e P (-1) false) = Λ.a 0 * Λ.p 1 + qsum fun b =>
      Q A ^ (b + 1) * Λ.p (b + 1) * (Λ.p b + (if b = 0 then T.sg Λ else 0) + Λ.p (b + 2)) := by
  have h := T.part Λ hP (-1) false 1 (Λ.p 1) (fun b => Λ.p b + (if b = 0 then T.sg Λ else 0) + Λ.p (b + 2))
    ?_ fun b => ?_
  · simpa only [one_mul] using h
  · rw [one_mul, inner_false hP 0 (2 * 1) (by simp [M3.kHead]), T.Ehalf_sol Λ hP]
    simp [M3.kHead]
  · rw [inner_false hP _ (2 * b) (by rw [M3.kHead_even _ (by omega)]; omega),
      inner_false hP _ (2 * (b + 2)) (by rw [M3.kHead_odd _ (by omega)]; omega),
      decide_eq_false (p := M3.kHead (2 * (b + 1) + 1) = _) (by rw [M3.kHead_odd _ (by omega)]; omega)]
    have h1 := T.Ehalf_sol Λ hP (b + 2) false
    have h2 := T.Ehalf_sol Λ hP b (decide (M3.kHead (2 * (b + 1)) = 1 - -1))
    simp only [Bool.false_eq_true, if_false, decide_eq_true_eq] at h1 h2
    have h3 : (M3.kHead (2 * (b + 1)) = 1 - -1) ↔ b = 0 := by rw [M3.kHead_even _ (by omega)]; omega
    have h4 : Q A ^ b * (if M3.kHead (2 * (b + 1)) = 1 - -1 then T.sg Λ else 0) =
        if b = 0 then T.sg Λ else 0 := by
      by_cases hb : b = 0
      · rw [if_pos hb, if_pos (h3.2 hb), hb, pow_zero, one_mul]
      · rw [if_neg hb, if_neg (fun h => hb (h3.1 h)), mul_zero]
    rw [h4] at h2
    linear_combination h1 + h2

/-- **Sector 0.** -/
theorem W0_sol (hP : M3.IsBulkSol P) :
    T.D Λ ^ 2 * T.φ (M3.W0 P) = T.w00 Λ + qsum fun s => w0 Λ (s + 1) := by
  have h1 := T.part_true Λ hP (Or.inl rfl)
  have h2 := T.part_true Λ hP (Or.inr rfl)
  have h3 := T.part_plus Λ hP
  have h4 := T.part_minus Λ hP
  have hd : ∀ (f : ℕ → PowerSeries A) (b : ℕ), X ^ b ∣ Q A ^ (b + 1) * Λ.p (b + 1) * f b := by
    intro f b
    rw [Q_pow, mul_assoc]; exact (pow_dvd_pow _ (by omega)).mul_right _
  set U : ℕ → PowerSeries A := fun b => Q A ^ (b + 1) * Λ.p (b + 1) *
    (X * (Λ.p b + Λ.h b) + Λ.p b + if b = 0 then T.sg Λ else 0) with hU
  set V : ℕ → PowerSeries A := fun b => Q A ^ (b + 1) * Λ.p (b + 1) *
    (X * (Λ.p (b + 1) + Λ.h (b + 1)) + 2 * Λ.p (b + 1) + Λ.p (b + 2)) with hV
  have hUd : ∀ b, X ^ b ∣ U b := hd _
  have hVd : ∀ b, X ^ b ∣ V b := hd _
  have hUd' : ∀ b, X ^ b ∣ U (b + 1) := fun b => (pow_dvd_pow _ (Nat.le_succ b)).trans (hUd _)
  have e1 : (qsum fun b => Q A ^ (b + 1) * Λ.p (b + 1) * (X * (Λ.p b + Λ.h b) + X * (Λ.p (b + 1) + Λ.h (b + 1)))) +
      (qsum fun b => Q A ^ (b + 1) * Λ.p (b + 1) * (2 * Λ.p (b + 1))) +
      (qsum fun b => Q A ^ (b + 1) * Λ.p (b + 1) * (Λ.p b + (if b = 0 then T.sg Λ else 0) + Λ.p (b + 2))) =
      qsum U + qsum V := by
    have k1 := qsum_add (hd fun b => X * (Λ.p b + Λ.h b) + X * (Λ.p (b + 1) + Λ.h (b + 1)))
      (hd fun b => 2 * Λ.p (b + 1))
    have k2 := qsum_add (fun b => (hd (fun b => X * (Λ.p b + Λ.h b) + X * (Λ.p (b + 1) + Λ.h (b + 1))) b).add
      (hd (fun b => 2 * Λ.p (b + 1)) b)) (hd fun b => Λ.p b + (if b = 0 then T.sg Λ else 0) + Λ.p (b + 2))
    beta_reduce at k1 k2
    rw [← k1, ← k2, ← qsum_add hUd hVd]
    refine qsum_congr fun b => ?_
    simp only [hU, hV]; ring
  have e2 : qsum U = U 0 + qsum fun b => U (b + 1) := qsum_succ hUd
  have e3 : (qsum fun s => w0 Λ (s + 1)) = (qsum fun b => U (b + 1)) + qsum V := by
    rw [← qsum_add hUd' hVd]
    refine qsum_congr fun s => ?_
    simp only [hU, hV]
    rw [if_neg (Nat.succ_ne_zero s), w0, w0F, Λ.hh (s + 1), pow_succ (Q A) (s + 1)]
    ring
  have e4 : U 0 = Q A * (Q A * Λ.h 0) * (X * (Λ.p 0 + Λ.h 0) + Λ.p 0 + T.sg Λ) := by
    simp only [hU, if_true]
    rw [Λ.hh 0]; ring
  have h6 : Λ.p 1 = Q A * Λ.h 0 := Λ.hh 0
  rw [h6] at h4
  rw [M3.W0, T.add, T.add, T.add, w00, w00F, e3]
  apply mul_left_cancel₀ two_ne
  linear_combination h1 + h2 + 2 * h3 + 2 * h4 + 2 * e1 + 2 * e2 + 2 * e4

end Tr

end

end HT
#print axioms HT.Tr.W0_sol
