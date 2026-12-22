import SF4

/-!
# SF5, SF6: the vectors `E`, `μ`, `λ` and the travel system

`D φ(λ_s) = (1+x)(p_s + x h_s) + [s=0] σ`, and
`φ(GV_s) = 2 q^{s+1} (φ(λ_s) + ∑_u q^{max(s,u)} φ(GV_u))`.
-/

namespace HT

open PowerSeries

noncomputable section

variable {A : Type*} [CommRing A]

lemma qsum_single (s : ℕ) (f : ℕ → PowerSeries A) (hf : X ^ s ∣ f s) :
    qsum (fun t => if s = t then f t else 0) = f s := by
  have hd : ∀ t, X ^ t ∣ if s = t then f t else 0 := by
    intro t
    split_ifs with h
    · subst h; exact hf
    · exact dvd_zero _
  rw [qsum_finite (L := s + 1) (fun k hk => if_neg (by omega)) hd]
  simp

namespace Tr
variable (T : Tr A) (Λ : Ladder A) {P : ℕ → M3.PS}

lemma ker_sol (hP : M3.IsBulkSol P) (m : ℕ) :
    T.D Λ * qsum (fun a => Q A ^ max m (a + 1) * T.φ (P (a + 1))) = Λ.p m - Q A ^ m * Λ.a 0 := by
  rw [← Λ.kerPsi1, qsum_mul_left fun a =>
    (pow_dvd_pow _ (Nat.le_succ a)).trans (ker_dvd m (fun a => T.φ (P a)) (a + 1))]
  exact qsum_congr fun a => by rw [← T.bulk_sol Λ hP]; ring

lemma ker_sol' (hP : M3.IsBulkSol P) (m : ℕ) :
    T.D Λ * qsum (fun a => Q A ^ max m a * T.φ (P (a + 1))) = Λ.h m - Q A ^ m * Λ.a 0 := by
  rw [← Λ.kerPsi2, qsum_mul_left (ker_dvd m fun a => T.φ (P (a + 1)))]
  exact qsum_congr fun a => by rw [← T.bulk_sol Λ hP]; ring

lemma Ehalf_sol (hP : M3.IsBulkSol P) (m : ℕ) (cf : Bool) :
    T.D Λ * T.φ (M3.Ehalf P (2 * m) cf) = Λ.p m + Q A ^ m * if cf then T.sg Λ else 0 := by
  have hs : M3.Summable (fun b => if b = 0 then M3.zeroPS else M3.mulMono (max (2 * m) (2 * b)) 0 1 (P b)) := by
    intro b
    by_cases h : b = 0
    · simp only [h, if_true]; exact M3.ord_zero _
    · simp only [h, if_false]; exact M3.ordGe_mulMono (by omega)
  have e : ∀ b, T.φ (M3.mulMono (max (2 * m) (2 * b)) 0 1 (P b)) = Q A ^ max m b * T.φ (P b) := by
    intro b
    rw [T.mulMono, Q_pow, show max (2 * m) (2 * b) = 2 * max m b by omega]; push_cast; ring
  rw [M3.Ehalf, T.add, T.tsum_ite hs, T.mulMono, Q_pow]
  simp only [e]
  rw [qsum_ite (ker_dvd m fun b => T.φ (P b)), mul_add, T.ker_sol Λ hP, Q_pow]
  cases cf
  · have := T.B0_sol Λ hP
    simp only [Bool.false_eq_true, if_false]; push_cast
    linear_combination X ^ (2 * m) * this
  · have := T.B0z_sol Λ hP
    simp only [if_true]; push_cast
    linear_combination X ^ (2 * m) * this

lemma muV_sol (hP : M3.IsBulkSol P) (m : ℕ) :
    2 * T.D Λ * T.φ (M3.muV P m) = X * (Λ.p m + Λ.h m) := by
  have e : ∀ b, 2 * T.φ (if b = 0 then M3.zeroPS else
      M3.add (M3.mulMono (max (2 * b - 1) (2 * m + 1)) 0 1 (M3.Qb P b))
          (M3.mulMono (max (2 * b + 1) (2 * m + 1)) 0 1 (M3.Qb P b))) =
      if b = 0 then 0 else X * (Q A ^ max m (b - 1) * T.φ (P b) + Q A ^ max m b * T.φ (P b)) := by
    intro b
    split_ifs with h
    · rw [T.zero, mul_zero]
    · rw [T.add, T.mulMono, T.mulMono, show max (2 * b - 1) (2 * m + 1) = 2 * max m (b - 1) + 1 by omega,
        show max (2 * b + 1) (2 * m + 1) = 2 * max m b + 1 by omega]
      conv_rhs => rw [M3.Q_exact P hP b (by omega), T.add]
      rw [Q_pow, Q_pow]; push_cast; ring
  have hd : ∀ b, X ^ b ∣ X * (Q A ^ max m (b - 1) * T.φ (P b) + Q A ^ max m b * T.φ (P b)) := by
    intro b
    rcases b with _ | b
    · simp
    · rw [Q_pow, Q_pow, pow_succ']
      exact mul_dvd_mul_left _ (((pow_dvd_pow _ (by omega)).mul_right _).add
        ((pow_dvd_pow _ (by omega)).mul_right _))
  have h1 : 2 * T.φ (M3.tsum (fun b => if b = 0 then M3.zeroPS else
      M3.add (M3.mulMono (max (2 * b - 1) (2 * m + 1)) 0 1 (M3.Qb P b))
          (M3.mulMono (max (2 * b + 1) (2 * m + 1)) 0 1 (M3.Qb P b)))) =
      X * (qsum (fun a => Q A ^ max m a * T.φ (P (a + 1))) +
        qsum (fun a => Q A ^ max m (a + 1) * T.φ (P (a + 1)))) := by
    have hd1 := ker_dvd m fun a => T.φ (P (a + 1))
    have hd2 : ∀ a, X ^ a ∣ Q A ^ max m (a + 1) * T.φ (P (a + 1)) := fun a =>
      (pow_dvd_pow _ (Nat.le_succ a)).trans (ker_dvd m (fun a => T.φ (P a)) (a + 1))
    rw [T.tsum (M3.mu_fam_summable P m), qsum_mul_left (T.dvd (M3.mu_fam_summable P m)), qsum_congr e, qsum_ite hd,
      ← qsum_add hd1 hd2, qsum_mul_left fun a => (hd1 a).add (hd2 a)]
    rfl
  have h2 := T.B0_sol Λ hP
  have h3 := T.ker_sol Λ hP m
  have h4 := T.ker_sol' Λ hP m
  rw [M3.muV, T.add, T.mulMono]
  rw [Q_pow] at h3 h4
  push_cast
  linear_combination T.D Λ * h1 + X * h3 + X * h4 + 2 * X ^ (2 * m + 1) * h2

/-- `D φ(λ_s)`. -/
def lam (s : ℕ) : PowerSeries A := (1 + X) * (Λ.p s + X * Λ.h s) + if s = 0 then T.sg Λ else 0

theorem lamV_sol (hP : M3.IsBulkSol P) (s : ℕ) : T.D Λ * T.φ (M3.lamV P s) = T.lam Λ s := by
  have h1 := T.Ehalf_sol Λ hP s (decide (s = 0))
  have h2 := T.Ehalf_sol Λ hP (s + 1) false
  have h3 := T.muV_sol Λ hP s
  rw [M3.lamV, T.add, T.add, M3.E_split, T.add, lam]
  rw [show 2 * (s + 1) = 2 * s + 2 by ring, Λ.hh] at h2
  simp only [Bool.false_eq_true, if_false, decide_eq_true_eq] at h1 h2
  by_cases h : s = 0
  · subst h
    simp only [if_true, pow_zero] at h1 ⊢
    linear_combination h1 + h2 + h3
  · simp only [if_neg h] at h1 ⊢
    linear_combination h1 + h2 + h3

/-- The travel system. -/
theorem GV_eq (P : ℕ → M3.PS) (s : ℕ) : T.φ (M3.GV P s) =
    2 * Q A ^ (s + 1) * (T.φ (M3.lamV P s) + qsum fun u => Q A ^ max s u * T.φ (M3.GV P u)) := by
  set e : ℕ → PowerSeries A := fun t => T.φ (M3.mulMono (2 + 2 * t) 0 2 (M3.lamV P t)) with he
  have he' : ∀ t, e t = 2 * Q A ^ (t + 1) * T.φ (M3.lamV P t) := by
    intro t
    rw [he]; beta_reduce
    rw [T.mulMono, Q_pow, show 2 + 2 * t = 2 * (t + 1) by ring]; push_cast; ring
  have hed : ∀ t, X ^ t ∣ e t := fun t => T.ord _ _ (M3.ordGe_mulMono (by omega))
  have hG : ∀ s, T.φ (M3.GV P s) = qsum fun t => T.φ (M3.Res s t) * e t := by
    intro s
    rw [M3.GV, T.tsum (M3.GV_fam_summable P s)]
    exact qsum_congr fun t => T.mul _ _
  have hR : ∀ t, T.φ (M3.Res s t) = (if s = t then 1 else 0) +
      qsum fun u => 2 * Q A ^ (s + 1) * (Q A ^ max s u * T.φ (M3.Res u t)) := by
    intro t
    rw [M3.neumann, T.add, M3.tMul, T.tsum (M3.tMul_summable M3.Res s t), M3.Iden]
    congr 1
    · split_ifs
      · exact T.one
      · exact T.zero
    · refine qsum_congr fun u => ?_
      rw [T.mulMono, Q_pow, Q_pow, M3.tA, show 2 + 2 * s + 2 * max s u = 2 * (s + 1) + 2 * max s u by ring,
        pow_add]; push_cast; ring
  have hd1 : ∀ t u, X ^ t ∣ 2 * Q A ^ (s + 1) * (Q A ^ max s u * T.φ (M3.Res u t)) * e t :=
    fun t u => (hed t).mul_left _
  have hd2 : ∀ t u, X ^ u ∣ 2 * Q A ^ (s + 1) * (Q A ^ max s u * T.φ (M3.Res u t)) * e t :=
    fun t u => ((ker_dvd s (fun u => T.φ (M3.Res u t)) u).mul_left _).mul_right _
  have hd3 : ∀ t u, X ^ u ∣ 2 * Q A ^ (s + 1) * (Q A ^ max s u * T.φ (M3.Res u t)) :=
    fun t u => (ker_dvd s (fun u => T.φ (M3.Res u t)) u).mul_left _
  have h1 : T.φ (M3.GV P s) = qsum (fun t => if s = t then e t else 0) +
      qsum fun t => qsum fun u => 2 * Q A ^ (s + 1) * (Q A ^ max s u * T.φ (M3.Res u t)) * e t := by
    rw [hG, ← qsum_add (fun t => ?_) fun t => qsum_dvd (hd1 t)]
    · refine qsum_congr fun t => ?_
      rw [hR, add_mul, qsum_mul_right (hd3 t)]
      split_ifs <;> ring
    · split_ifs
      · exact hed t
      · exact dvd_zero _
  rw [h1, qsum_single s e (hed s), qsum_comm hd1 hd2, he', mul_add]
  congr 1
  rw [qsum_mul_left (ker_dvd s _)]
  refine qsum_congr fun u => ?_
  rw [hG u, qsum_mul_left fun t => (hed t).mul_left _, qsum_mul_left fun t => ((hed t).mul_left _).mul_left _]
  exact qsum_congr fun t => by ring

end Tr

end

end HT
#print axioms HT.Tr.lamV_sol
#print axioms HT.Tr.GV_eq
