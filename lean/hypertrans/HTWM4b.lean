import HTWM4a
import SF8

/-!
# HTWM4b: the boundary vectors (L22)
-/

namespace HT

open PowerSeries

noncomputable section

variable {A : Type*} [CommRing A]

/-- `φ ∘ P_c` -/
def Pphi (A : Type*) [CommRing A] (b : ℕ) : PowerSeries A := (diagTr A).φ (M3.Pc b)

theorem B0_phi : (diagTr A).φ (M3.B0 M3.Pc) = 1 + (diagTr A).g * SD (Pphi A) := by
  rw [M3.B0, (diagTr A).add, (diagTr A).one, (diagTr A).φ_gS]
  rfl

theorem B0z_phi : (diagTr A).φ (M3.B0z M3.Pc) = 1 + Q A * ((diagTr A).g * SD (Pphi A)) := by
  rw [M3.B0z, (diagTr A).add, (diagTr A).one, (diagTr A).mulMono, (diagTr A).φ_gS]
  have hy : (diagTr A).y = Q A := rfl
  rw [hy]
  have : ((diagTr A).S1 M3.Pc) = SD (Pphi A) := rfl
  rw [this]
  push_cast; ring

theorem le_eq (s : ℕ) : (diagTr A).φ (M3.EV M3.Pc s) = leD (Pphi A) (diagTr A).g s := by
  have hy : (diagTr A).y = Q A := rfl
  have hF : ∀ b, (diagTr A).φ (M3.add (M3.mulMono (max (2 * s) (2 * b)) 0 1 (M3.Pc b))
      (M3.mulMono (max (2 * s + 2) (2 * b)) 0 1 (M3.Pc b))) =
      (Q A ^ max s b + Q A ^ max (s + 1) b) * Pphi A b := by
    intro b
    rw [(diagTr A).add, (diagTr A).mulMono, (diagTr A).mulMono, Q_pow, Q_pow,
      show max (2 * s) (2 * b) = 2 * max s b by omega,
      show max (2 * s + 2) (2 * b) = 2 * max (s + 1) b by omega]
    unfold Pphi
    push_cast; ring
  have hd : ∀ b, X ^ b ∣ (Q A ^ max s b + Q A ^ max (s + 1) b) * Pphi A b := by
    intro b
    rw [add_mul]
    exact (ker_dvd s (Pphi A) b).add ((pow_dvd_pow _ (by omega)).trans (ker_dvd (s + 1) (Pphi A) b))
  rw [M3.EV, (diagTr A).add, (diagTr A).add, (diagTr A).mulMono, (diagTr A).mulMono,
    (diagTr A).tsum_ite (M3.E_fam_summable M3.Pc s), qsum_congr (u := fun b => if b = 0 then 0 else
      (Q A ^ max s b + Q A ^ max (s + 1) b) * Pphi A b) (fun b => by
        by_cases h : b = 0
        · simp only [h, if_true]
        · simp only [h, if_false]; exact hF b),
    qsum_ite hd, B0_phi]
  unfold leD
  rw [M3.B0s]
  by_cases h : s = 0
  · subst h
    simp only [if_true]
    rw [B0z_phi, Q_pow, Q_pow]
    push_cast; ring
  · simp only [h, if_false]
    rw [B0_phi, Q_pow, Q_pow]
    push_cast; ring

theorem lo_eq (s : ℕ) : 2 * (diagTr A).φ (M3.muV M3.Pc s) = loD (Pphi A) (diagTr A).g s := by
  have hy : (diagTr A).y = Q A := rfl
  have e : ∀ b, 2 * (diagTr A).φ (if b = 0 then M3.zeroPS else
      M3.add (M3.mulMono (max (2 * b - 1) (2 * s + 1)) 0 1 (M3.Qb M3.Pc b))
          (M3.mulMono (max (2 * b + 1) (2 * s + 1)) 0 1 (M3.Qb M3.Pc b))) =
      if b = 0 then 0 else X * (Q A ^ max s (b - 1) * Pphi A b + Q A ^ max s b * Pphi A b) := by
    intro b
    split_ifs with h
    · rw [(diagTr A).zero, mul_zero]
    · rw [(diagTr A).add, (diagTr A).mulMono, (diagTr A).mulMono,
        show max (2 * b - 1) (2 * s + 1) = 2 * max s (b - 1) + 1 by omega,
        show max (2 * b + 1) (2 * s + 1) = 2 * max s b + 1 by omega]
      conv_rhs => rw [show Pphi A b = (diagTr A).φ (M3.add (M3.Qb M3.Pc b) (M3.Qb M3.Pc b)) by
        unfold Pphi; rw [← M3.Q_exact M3.Pc M3.bulk_exists b (by omega)]]
      rw [(diagTr A).add, Q_pow, Q_pow]
      have : (diagTr A).φ (M3.Qb M3.Pc b) = (diagTr A).φ (M3.Qb M3.Pc b) := rfl
      push_cast; ring
  have hd : ∀ b, X ^ b ∣ X * (Q A ^ max s (b - 1) * Pphi A b + Q A ^ max s b * Pphi A b) := by
    intro b
    rcases b with _ | b
    · simp
    · rw [Q_pow, Q_pow, pow_succ']
      exact mul_dvd_mul_left _ (((pow_dvd_pow _ (by omega)).mul_right _).add
        ((pow_dvd_pow _ (by omega)).mul_right _))
  have hd1 : ∀ a, X ^ a ∣ Q A ^ max s a * Pphi A (a + 1) := ker_dvd s (fun a => Pphi A (a + 1))
  have hd2 : ∀ a, X ^ a ∣ Q A ^ max s (a + 1) * Pphi A (a + 1) := fun a =>
    (pow_dvd_pow _ (Nat.le_succ a)).trans (ker_dvd s (fun a => Pphi A a) (a + 1))
  have hdt : ∀ a, X ^ a ∣ (Q A ^ max a s + Q A ^ max (a + 1) s) * Pphi A (a + 1) := by
    intro a
    rw [max_comm a s, max_comm (a + 1) s, add_mul]
    exact (hd1 a).add (hd2 a)
  have h1 : 2 * (diagTr A).φ (M3.tsum (fun b => if b = 0 then M3.zeroPS else
      M3.add (M3.mulMono (max (2 * b - 1) (2 * s + 1)) 0 1 (M3.Qb M3.Pc b))
          (M3.mulMono (max (2 * b + 1) (2 * s + 1)) 0 1 (M3.Qb M3.Pc b)))) =
      X * qsum (fun a => (Q A ^ max a s + Q A ^ max (a + 1) s) * Pphi A (a + 1)) := by
    rw [(diagTr A).tsum (M3.mu_fam_summable M3.Pc s),
      qsum_mul_left ((diagTr A).dvd (M3.mu_fam_summable M3.Pc s)), qsum_congr e, qsum_ite hd,
      qsum_mul_left hdt]
    exact qsum_congr fun a => by
      show X * (Q A ^ max s a * Pphi A (a + 1) + Q A ^ max s (a + 1) * Pphi A (a + 1)) = _
      rw [max_comm s a, max_comm s (a + 1), add_mul]
  rw [M3.muV, (diagTr A).add, (diagTr A).mulMono, mul_add, h1, B0_phi, loD]
  rw [Q_pow]
  push_cast; ring

end

end HT
