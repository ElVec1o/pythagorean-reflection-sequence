import SF2

/-!
# HTWM4a: the printed data of Theorem 3.1 and their uniqueness (L21, uniqueness part)

`Disp A` is the data `P_b`, `h_b = P_b/2`, `g`, `v = Tλ` given by their defining equations; `A` is a
commutative domain of characteristic 0.  Uniqueness is proved by contraction in the `X`-adic topology.
-/

namespace HT

open PowerSeries

noncomputable section

variable {A : Type*} [CommRing A]

/-- `S_D = ∑_{a≥1} q^a P_a` -/
def SD (P : ℕ → PowerSeries A) : PowerSeries A := qsum fun a => Q A ^ (a + 1) * P (a + 1)

def leD (P : ℕ → PowerSeries A) (g : PowerSeries A) (s : ℕ) : PowerSeries A :=
  (if s = 0 then 1 + Q A * g * SD P else 1 + g * SD P) * Q A ^ s + (1 + g * SD P) * Q A ^ (s + 1)
    + qsum fun b => (Q A ^ max s (b + 1) + Q A ^ max (s + 1) (b + 1)) * P (b + 1)

def loD (P : ℕ → PowerSeries A) (g : PowerSeries A) (s : ℕ) : PowerSeries A :=
  X * (2 * (1 + g * SD P) * Q A ^ s +
    qsum fun b => (Q A ^ max b s + Q A ^ max (b + 1) s) * P (b + 1))

def lamD (P : ℕ → PowerSeries A) (g : PowerSeries A) (s : ℕ) : PowerSeries A := leD P g s + loD P g s

/-- the printed data of Theorem 3.1, given by their defining equations -/
structure Disp (A : Type*) [CommRing A] where
  P : ℕ → PowerSeries A
  h : ℕ → PowerSeries A
  g : PowerSeries A
  v : ℕ → PowerSeries A
  hg : (1 - Q A ^ 2) * g = Q A
  hP : ∀ b, 1 ≤ b → P b = 2 * Q A ^ b * (Q A ^ b + qsum fun a =>
    (Q A ^ max b (a + 1) + g * Q A ^ (a + 1 + b)) * P (a + 1))
  hh : ∀ b, 1 ≤ b → 2 * h b = P b
  hv : ∀ s, v s = 2 * Q A ^ (s + 1) * (lamD P g s + qsum fun u => Q A ^ max s u * v u)

theorem term_dvd (g : PowerSeries A) (P : ℕ → PowerSeries A) (b a : ℕ) :
    X ^ a ∣ (Q A ^ max b (a + 1) + g * Q A ^ (a + 1 + b)) * P (a + 1) := by
  apply Dvd.dvd.mul_right
  apply dvd_add
  · rw [Q_pow]; exact pow_dvd_pow _ (by omega)
  · apply Dvd.dvd.mul_left
    rw [Q_pow]; exact pow_dvd_pow _ (by omega)

theorem diff_P (g : PowerSeries A) (P P' : ℕ → PowerSeries A) (b : ℕ)
    (h1 : P b = 2 * Q A ^ b * (Q A ^ b + qsum fun a => (Q A ^ max b (a + 1) + g * Q A ^ (a + 1 + b)) * P (a + 1)))
    (h2 : P' b = 2 * Q A ^ b * (Q A ^ b + qsum fun a => (Q A ^ max b (a + 1) + g * Q A ^ (a + 1 + b)) * P' (a + 1))) :
    P b - P' b = 2 * Q A ^ b * qsum fun a =>
      (Q A ^ max b (a + 1) + g * Q A ^ (a + 1 + b)) * (P (a + 1) - P' (a + 1)) := by
  have hs : (qsum fun a => (Q A ^ max b (a + 1) + g * Q A ^ (a + 1 + b)) * (P (a + 1) - P' (a + 1))) =
      (qsum fun a => (Q A ^ max b (a + 1) + g * Q A ^ (a + 1 + b)) * P (a + 1)) -
      (qsum fun a => (Q A ^ max b (a + 1) + g * Q A ^ (a + 1 + b)) * P' (a + 1)) := by
    rw [← qsum_sub (term_dvd g P b) (term_dvd g P' b)]
    exact qsum_congr fun a => mul_sub _ _ _
  rw [hs, h1, h2]; ring

namespace Disp
variable (D E : Disp A)

theorem unique_g [IsDomain A] : D.g = E.g := by
  have hu : IsUnit (1 - Q A ^ 2 : PowerSeries A) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp
  have := D.hg.trans E.hg.symm
  exact (hu.mul_right_inj).1 this

theorem unique_P [IsDomain A] (b : ℕ) (hb : 1 ≤ b) : D.P b = E.P b := by
  have hg := D.unique_g E
  let w : ℕ → PowerSeries A := fun b => if b = 0 then 0 else D.P b - E.P b
  have key : ∀ b, w b = 0 := by
    intro b
    refine eq_zero_of_contract (w := w) (fun n hn s => ?_) b
    by_cases hs : s = 0
    · simp [w, hs]
    · have e : w s = 2 * Q A ^ s * qsum fun a =>
          (Q A ^ max s (a + 1) + E.g * Q A ^ (a + 1 + s)) * w (a + 1) := by
        have h1 := D.hP s (by omega)
        have h2 := E.hP s (by omega)
        rw [hg] at h1
        have := diff_P E.g D.P E.P s h1 h2
        simp only [w, if_neg hs, Nat.add_one_ne_zero, if_false]
        exact this
      rw [e]
      have hq : (X : PowerSeries A) ^ 2 ∣ 2 * Q A ^ s := by
        apply Dvd.dvd.mul_left
        rw [Q_pow]; exact pow_dvd_pow _ (by omega)
      have hsum : (X : PowerSeries A) ^ n ∣ qsum fun a =>
          (Q A ^ max s (a + 1) + E.g * Q A ^ (a + 1 + s)) * w (a + 1) :=
        qsum_dvd fun a => (hn (a + 1)).mul_left _
      have := mul_dvd_mul hq hsum
      rw [← pow_add] at this
      exact (pow_dvd_pow _ (by omega)).trans this
  have := key b
  simp only [w, if_neg (show b ≠ 0 by omega)] at this
  exact sub_eq_zero.1 this

theorem lamD_congr {P P' : ℕ → PowerSeries A} {g g' : PowerSeries A} (hP : ∀ b, P (b + 1) = P' (b + 1))
    (hg : g = g') (s : ℕ) : lamD P g s = lamD P' g' s := by
  unfold lamD leD loD SD
  simp only [hP, hg]

theorem unique_h [IsDomain A] [CharZero A] (b : ℕ) (hb : 1 ≤ b) : D.h b = E.h b := by
  have h2 : (2 : PowerSeries A) ≠ 0 := by
    intro h
    have := congrArg PowerSeries.constantCoeff h
    rw [map_ofNat, map_zero] at this
    exact two_ne_zero this
  apply mul_left_cancel₀ h2
  rw [D.hh b hb, E.hh b hb, D.unique_P E b hb]

theorem unique_v [IsDomain A] (s : ℕ) : D.v s = E.v s := by
  have hg := D.unique_g E
  have hP : ∀ b, D.P (b + 1) = E.P (b + 1) := fun b => D.unique_P E (b + 1) (by omega)
  refine travel_unique (f := lamD D.P D.g) D.hv ?_ s
  intro s'
  rw [E.hv s', lamD_congr hP hg]

theorem unique [IsDomain A] [CharZero A] :
    D.g = E.g ∧ (∀ b, 1 ≤ b → D.P b = E.P b ∧ D.h b = E.h b) ∧ ∀ s, D.v s = E.v s :=
  ⟨D.unique_g E, fun b hb => ⟨D.unique_P E b hb, D.unique_h E b hb⟩, fun s => D.unique_v E s⟩

end Disp

end

end HT
