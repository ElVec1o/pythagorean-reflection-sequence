import SF1

/-!
# SF4: the bulk system

`D φ(P_b) = 2 q^b p_b` for `b ≥ 1`, with `D = A - g P`, `(1 - q y) g = q`, `P = p_0 - A`.
-/

namespace HT

open PowerSeries

noncomputable section

variable {A : Type*} [CommRing A]

lemma ite_dvd {t : ℕ → PowerSeries A} (h : ∀ b, X ^ b ∣ t b) (b : ℕ) : X ^ b ∣ if b = 0 then 0 else t b := by
  split_ifs
  · exact dvd_zero _
  · exact h b

lemma qsum_ite {t : ℕ → PowerSeries A} (h : ∀ b, X ^ b ∣ t b) :
    qsum (fun b => if b = 0 then 0 else t b) = qsum fun b => t (b + 1) := by
  rw [qsum_succ (ite_dvd h)]; simp

lemma X_cancel {f g : PowerSeries A} (h : X * f = X * g) : f = g := by
  ext n
  have := congrArg (coeff (n + 1)) h
  rwa [coeff_succ_X_mul, coeff_succ_X_mul] at this

lemma Q_cancel {f g : PowerSeries A} (h : Q A * f = Q A * g) : f = g := by
  rw [Q, sq, mul_assoc, mul_assoc] at h
  exact X_cancel (X_cancel h)

namespace Tr
variable (T : Tr A)

/-- `g = ∑_{L≥1} q^L y^{L-1}`. -/
def g : PowerSeries A := qsum fun L => if L = 0 then 0 else Q A ^ L * T.y ^ (L - 1)

lemma QL_dvd (L : ℕ) (f : PowerSeries A) : X ^ L ∣ Q A ^ L * f := by
  rw [Q_pow]; exact (pow_dvd_pow _ (by omega)).mul_right _

lemma hg : (1 - Q A * T.y) * T.g = Q A := by
  have h1 : T.g = qsum fun L => Q A ^ (L + 1) * T.y ^ L := by
    rw [g, qsum_ite fun L => QL_dvd L _]; rfl
  have hd : ∀ L, X ^ L ∣ Q A ^ (L + 1) * T.y ^ L := fun L =>
    (pow_dvd_pow _ (Nat.le_succ L)).trans (QL_dvd _ _)
  have h2 : T.g = Q A + Q A * T.y * T.g := by
    conv_lhs => rw [h1, qsum_succ hd]
    conv_rhs => rw [h1, qsum_mul_left hd]
    congr 1
    · simp
    · exact qsum_congr fun L => by ring
  linear_combination h2

variable (Λ : Ladder A)

/-- `P = p_0 - A`. -/
abbrev PP (Λ : Ladder A) : PowerSeries A := Λ.p 0 - Λ.a 0
/-- `D = A - g P`. -/
def D : PowerSeries A := Λ.a 0 - T.g * PP Λ
/-- `σ = -(1-y) g P`. -/
def sg : PowerSeries A := -(1 - T.y) * T.g * PP Λ

/-- `ψ_0 = A`, `ψ_b = 2 q^b p_b`. -/
def _root_.HT.Ladder.psi (Λ : Ladder A) (b : ℕ) : PowerSeries A :=
  if b = 0 then Λ.a 0 else 2 * Q A ^ b * Λ.p b

lemma _root_.HT.Ladder.kerPsi (s : ℕ) : qsum (fun u => Q A ^ max s u * Λ.psi u) = Λ.p s :=
  max_kernel (L := Λ.a) (by simp [Ladder.psi]) (fun s => by rw [Λ.ha]; simp [Ladder.psi])
    (fun s => by linear_combination Λ.hp s) Λ.dp s

/-- `∑_{b ≥ 1} q^{max(s,b)} ψ_b = p_s - q^s A`. -/
lemma _root_.HT.Ladder.kerPsi1 (s : ℕ) :
    qsum (fun u => Q A ^ max s (u + 1) * Λ.psi (u + 1)) = Λ.p s - Q A ^ s * Λ.a 0 := by
  have := Λ.kerPsi s
  rw [qsum_succ (ker_dvd s _)] at this
  rw [← this]; simp [Ladder.psi]

/-- `∑_{b ≥ 1} q^{max(s,b-1)} ψ_b = h_s - q^s A`. -/
lemma _root_.HT.Ladder.kerPsi2 (s : ℕ) :
    qsum (fun u => Q A ^ max s u * Λ.psi (u + 1)) = Λ.h s - Q A ^ s * Λ.a 0 := by
  refine max_kernel (v := fun u => Λ.psi (u + 1)) (L := fun s => Λ.a (s + 1) - Λ.a 0) ?_ (fun s => ?_)
    (Qs := fun s => Λ.h s - Q A ^ s * Λ.a 0) (fun s => ?_) (fun s => ?_) s
  · beta_reduce
    rw [Λ.ha]; simp [Ladder.psi]
  · beta_reduce
    rw [Λ.ha (s + 1)]; simp [Ladder.psi]; ring
  · beta_reduce
    apply Q_cancel
    have h1 := Λ.hp (s + 1)
    rw [Λ.hh, Λ.hh] at h1
    linear_combination h1
  · exact (Λ.dh s).sub (dvd_mul_right _ _)

section Bulk
variable {P : ℕ → M3.PS}

lemma φ_ite {F : ℕ → M3.PS} (a : ℕ) : T.φ (if a = 0 then M3.zeroPS else F a) =
    if a = 0 then 0 else T.φ (F a) := by
  split_ifs
  · exact T.zero
  · rfl

lemma tsum_ite {F : ℕ → M3.PS} (h : M3.Summable fun a => if a = 0 then M3.zeroPS else F a) :
    T.φ (M3.tsum fun a => if a = 0 then M3.zeroPS else F a) = qsum fun a => if a = 0 then 0 else T.φ (F a) := by
  rw [T.tsum h]; exact qsum_congr fun a => T.φ_ite a

/-- `∑_{b≥1} q^b φ(P_b)`. -/
def S1 (P : ℕ → M3.PS) : PowerSeries A := qsum fun a => Q A ^ (a + 1) * T.φ (P (a + 1))

lemma S1_dvd (P : ℕ → M3.PS) (a : ℕ) : X ^ a ∣ Q A ^ (a + 1) * T.φ (P (a + 1)) :=
  (pow_dvd_pow _ (Nat.le_succ a)).trans (QL_dvd _ _)

lemma run_dvd (L : ℕ) : X ^ L ∣ (if L = 0 then 0 else Q A ^ L * T.y ^ (L - 1)) :=
  ite_dvd (fun L => QL_dvd L _) L

lemma bulk (hP : M3.IsBulkSol P) (b : ℕ) (hb : 1 ≤ b) : T.φ (P b) =
    2 * Q A ^ b * (Q A ^ b + qsum (fun a => Q A ^ max b (a + 1) * T.φ (P (a + 1))) + T.g * Q A ^ b * T.S1 P) := by
  obtain ⟨h1, h2, h3⟩ := M3.psi_summable P b
  have e1 : T.φ (M3.bulkT2 P b) =
      2 * Q A ^ b * qsum (fun a => Q A ^ max b (a + 1) * T.φ (P (a + 1))) := by
    rw [M3.bulkT2, T.tsum_ite h1, qsum_congr (u := fun a => if a = 0 then 0 else
      2 * Q A ^ b * (Q A ^ max b a * T.φ (P a))), qsum_ite, qsum_mul_left]
    · intro a
      exact (pow_dvd_pow _ (Nat.le_succ a)).trans (ker_dvd b (fun a => T.φ (P a)) (a + 1))
    · exact fun a => (ker_dvd b (fun a => T.φ (P a)) a).mul_left _
    · intro a
      split_ifs with h
      · rfl
      · rw [T.mulMono, Q_pow, Q_pow, max_comm b a, pow_add, pow_zero]; push_cast; ring
  have e2 : ∀ a, T.φ (M3.bulkT3a P b a) = 2 * Q A ^ (2 * b) * T.g * (Q A ^ a * T.φ (P a)) := by
    intro a
    rw [M3.bulkT3a, T.tsum_ite (h2 a), g,
      show 2 * Q A ^ (2 * b) * qsum (fun L => if L = 0 then 0 else Q A ^ L * T.y ^ (L - 1)) *
        (Q A ^ a * T.φ (P a)) = 2 * Q A ^ (2 * b) * (Q A ^ a * T.φ (P a)) *
        qsum (fun L => if L = 0 then 0 else Q A ^ L * T.y ^ (L - 1)) by ring, qsum_mul_left T.run_dvd]
    refine qsum_congr fun L => ?_
    split_ifs with h
    · simp
    · rw [T.mulMono, Q_pow, Q_pow, Q_pow, pow_add, pow_add]; push_cast; ring
  have e3 : T.φ (M3.bulkT3 P b) = 2 * Q A ^ b * (T.g * Q A ^ b * T.S1 P) := by
    rw [M3.bulkT3, T.tsum_ite h3, S1, ← mul_assoc, qsum_mul_left (T.S1_dvd P),
      qsum_congr (u := fun a => if a = 0 then 0 else 2 * Q A ^ (2 * b) * T.g * (Q A ^ a * T.φ (P a))),
      qsum_ite fun a => (QL_dvd a _).mul_left _]
    · exact qsum_congr fun a => by ring
    · intro a; rw [e2]
  rw [hP b hb, M3.Psi, T.add, T.add, e1, e3, T.mono, Q_pow, show 4 * b = 2 * b + 2 * b by ring, pow_add, pow_zero]
  push_cast; ring

/-- The bulk vector. -/
theorem bulk_sol (hP : M3.IsBulkSol P) (b : ℕ) : T.D Λ * T.φ (P (b + 1)) = Λ.psi (b + 1) := by
  rw [← sub_eq_zero]
  have hψ : ∀ b, Λ.psi (b + 1) = 2 * Q A ^ (b + 1) * (T.D Λ * Q A ^ (b + 1) +
      qsum (fun a => Q A ^ max (b + 1) (a + 1) * Λ.psi (a + 1)) +
      T.g * Q A ^ (b + 1) * qsum fun a => Q A ^ (a + 1) * Λ.psi (a + 1)) := by
    intro b
    have h0 := Λ.kerPsi1 0
    simp only [Nat.zero_max, pow_zero, one_mul] at h0
    rw [h0, Λ.kerPsi1, D, Ladder.psi, if_neg (Nat.succ_ne_zero b)]
    ring
  refine eq_zero_of_contract (w := fun b => T.D Λ * T.φ (P (b + 1)) - Λ.psi (b + 1)) (fun n h b => ?_) b
  beta_reduce at h ⊢
  have hd1 : ∀ v : ℕ → PowerSeries A, ∀ a, X ^ a ∣ Q A ^ max (b + 1) (a + 1) * v (a + 1) := fun v a =>
    (pow_dvd_pow _ (Nat.le_succ a)).trans (ker_dvd (b + 1) v (a + 1))
  have hd2 : ∀ v : ℕ → PowerSeries A, ∀ a, X ^ a ∣ Q A ^ (a + 1) * v (a + 1) := fun v a =>
    (pow_dvd_pow _ (Nat.le_succ a)).trans (QL_dvd _ _)
  have key : T.D Λ * T.φ (P (b + 1)) - Λ.psi (b + 1) = 2 * Q A ^ (b + 1) *
      (qsum (fun a => Q A ^ max (b + 1) (a + 1) * (T.D Λ * T.φ (P (a + 1)) - Λ.psi (a + 1))) +
      T.g * Q A ^ (b + 1) * qsum fun a => Q A ^ (a + 1) * (T.D Λ * T.φ (P (a + 1)) - Λ.psi (a + 1))) := by
    have s1 : qsum (fun a => Q A ^ max (b + 1) (a + 1) * (T.D Λ * T.φ (P (a + 1)) - Λ.psi (a + 1))) =
        T.D Λ * qsum (fun a => Q A ^ max (b + 1) (a + 1) * T.φ (P (a + 1))) -
        qsum (fun a => Q A ^ max (b + 1) (a + 1) * Λ.psi (a + 1)) := by
      rw [qsum_mul_left (hd1 fun a => T.φ (P a)), ← qsum_sub (fun a => (hd1 (fun a => T.φ (P a)) a).mul_left _)
        (hd1 Λ.psi)]
      exact qsum_congr fun a => by ring
    have s2 : qsum (fun a => Q A ^ (a + 1) * (T.D Λ * T.φ (P (a + 1)) - Λ.psi (a + 1))) =
        T.D Λ * T.S1 P - qsum (fun a => Q A ^ (a + 1) * Λ.psi (a + 1)) := by
      rw [S1, qsum_mul_left (hd2 fun a => T.φ (P a)), ← qsum_sub (fun a => (hd2 (fun a => T.φ (P a)) a).mul_left _)
        (hd2 Λ.psi)]
      exact qsum_congr fun a => by ring
    rw [s1, s2]
    linear_combination T.D Λ * T.bulk hP (b + 1) (by omega) - hψ b
  rw [key, Q_pow, pow_succ']
  refine mul_dvd_mul ((dvd_pow_self _ (by omega)).mul_left _) ?_
  exact (qsum_dvd fun a => (h a).mul_left _).add ((qsum_dvd fun a => (h a).mul_left _).mul_left _)

lemma S1_sol (hP : M3.IsBulkSol P) : T.D Λ * T.S1 P = PP Λ := by
  rw [S1, qsum_mul_left (T.S1_dvd P)]
  have h0 := Λ.kerPsi1 0
  simp only [Nat.zero_max, pow_zero, one_mul] at h0
  rw [PP, ← h0]
  exact qsum_congr fun a => by rw [← T.bulk_sol Λ hP]; ring

lemma φ_gS (P : ℕ → M3.PS) : T.φ (M3.gS P) = T.g * T.S1 P := by
  obtain ⟨h1, h2⟩ := M3.gS_summable P
  have e2 : ∀ a, T.φ (M3.tsum (fun L => if L = 0 then M3.zeroPS else
      M3.mulMono (2 * a + 2 * L) (L - 1) 1 (P a))) = T.g * (Q A ^ a * T.φ (P a)) := by
    intro a
    rw [T.tsum_ite (h2 a), g, mul_comm (qsum _), qsum_mul_left T.run_dvd]
    refine qsum_congr fun L => ?_
    split_ifs with h
    · simp
    · rw [T.mulMono, Q_pow, Q_pow, pow_add]; push_cast; ring
  rw [M3.gS, T.tsum_ite h1, S1, qsum_mul_left (T.S1_dvd P),
    qsum_congr (u := fun a => if a = 0 then 0 else T.g * (Q A ^ a * T.φ (P a)))]
  · rw [qsum_ite fun a => (QL_dvd a _).mul_left _]
  · intro a; rw [e2]

lemma B0_sol (hP : M3.IsBulkSol P) : T.D Λ * T.φ (M3.B0 P) = Λ.a 0 := by
  rw [M3.B0, T.add, T.one, φ_gS]
  have := T.S1_sol Λ hP
  rw [D] at this ⊢
  linear_combination T.g * this

lemma B0z_sol (hP : M3.IsBulkSol P) : T.D Λ * T.φ (M3.B0z P) = Λ.a 0 + T.sg Λ := by
  rw [M3.B0z, T.add, T.one, T.mulMono, φ_gS]
  have := T.S1_sol Λ hP
  rw [D] at this ⊢
  rw [sg]; push_cast
  linear_combination T.y * T.g * this

end Bulk

end Tr

end

end HT
#print axioms HT.Tr.bulk_sol
#print axioms HT.Tr.B0z_sol
