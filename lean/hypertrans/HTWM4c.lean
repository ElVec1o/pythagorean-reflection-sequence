import HTWM4b

/-!
# HTWM4c: the data exist (L21, existence part)
-/

namespace HT

open PowerSeries

noncomputable section

variable (A : Type*) [CommRing A]

theorem lam_eq (s : ℕ) : (diagTr A).φ (M3.lamV M3.Pc s) = lamD (Pphi A) (diagTr A).g s := by
  rw [M3.lamV, (diagTr A).add, (diagTr A).add, le_eq, lamD]
  have := lo_eq (A := A) s
  linear_combination this

theorem hP_disp (b : ℕ) (hb : 1 ≤ b) : Pphi A b = 2 * Q A ^ b * (Q A ^ b + qsum fun a =>
    (Q A ^ max b (a + 1) + (diagTr A).g * Q A ^ (a + 1 + b)) * Pphi A (a + 1)) := by
  have h := (diagTr A).bulk M3.bulk_exists b hb
  have hd1 : ∀ a, X ^ a ∣ Q A ^ max b (a + 1) * Pphi A (a + 1) := fun a =>
    (pow_dvd_pow _ (Nat.le_succ a)).trans (ker_dvd b (fun a => Pphi A a) (a + 1))
  have hd2 : ∀ a, X ^ a ∣ (diagTr A).g * Q A ^ (a + 1 + b) * Pphi A (a + 1) := by
    intro a
    rw [Q_pow]
    exact (((pow_dvd_pow _ (by omega)).mul_left _).mul_right _)
  have e : (qsum fun a => (Q A ^ max b (a + 1) + (diagTr A).g * Q A ^ (a + 1 + b)) * Pphi A (a + 1)) =
      (qsum fun a => Q A ^ max b (a + 1) * Pphi A (a + 1)) +
      (diagTr A).g * Q A ^ b * (diagTr A).S1 M3.Pc := by
    rw [qsum_congr (u := fun a => Q A ^ max b (a + 1) * Pphi A (a + 1) +
      (diagTr A).g * Q A ^ (a + 1 + b) * Pphi A (a + 1)) (fun a => by ring),
      qsum_add hd1 hd2]
    congr 1
    rw [Tr.S1, qsum_mul_left ((diagTr A).S1_dvd M3.Pc)]
    refine qsum_congr fun a => ?_
    unfold Pphi
    rw [pow_add (Q A) (a + 1) b]; ring
  rw [e]
  have h' : Pphi A b = 2 * Q A ^ b * (Q A ^ b + (qsum fun a => Q A ^ max b (a + 1) * Pphi A (a + 1)) +
      (diagTr A).g * Q A ^ b * (diagTr A).S1 M3.Pc) := h
  rw [h']; ring

/-- the data of M3, transported by `x ↦ X`, `y ↦ X²` -/
def dispM3 [IsDomain A] [CharZero A] : Disp A where
  P := Pphi A
  h b := (diagTr A).φ (M3.Qb M3.Pc b)
  g := (diagTr A).g
  v s := (diagTr A).φ (M3.GV M3.Pc s)
  hg := by rw [pow_two]; exact (diagTr A).hg
  hP := hP_disp A
  hh := fun b hb => by
    have := M3.Q_exact M3.Pc M3.bulk_exists b hb
    show 2 * (diagTr A).φ (M3.Qb M3.Pc b) = (diagTr A).φ (M3.Pc b)
    conv_rhs => rw [this]
    rw [(diagTr A).add]; ring
  hv := fun s => by
    rw [(diagTr A).GV_eq M3.Pc s]
    simp only [lam_eq]

end

end HT
