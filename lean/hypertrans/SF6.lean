import SF5

/-!
# SF6: the solution of the travel system and the telescoping certificate
-/

namespace HT

open PowerSeries

noncomputable section

variable {A : Type*} [CommRing A]

lemma Ladder.hh' (Λ : Ladder A) (s : ℕ) : Λ.h (s + 1) = Λ.h s - (1 - Q A) * Q A ^ s * Λ.a (s + 1) := by
  apply Q_cancel
  have h1 := Λ.hp (s + 1)
  rw [Λ.hh, Λ.hh] at h1
  linear_combination -h1

namespace Tr
variable (T : Tr A) (Λ : Ladder A) (Ci : PowerSeries A)

/-- `Λ_y = (1+x)A + 2xP + 2x(1-x)σ`. -/
def Lam : PowerSeries A := (1 + X) * Λ.a 0 + 2 * X * PP Λ + 2 * X * (1 - X) * T.sg Λ

/-- `2x(1-x) D φ(GV_s)`. -/
def GG (s : ℕ) : PowerSeries A :=
  if s = 0 then 2 * X * (Q A * Λ.a 0 - 2 * X * Q A * (Q A * Λ.h 0) - X * Λ.a 0) +
    2 * Q A * T.Lam Λ * Λ.b 0 * Ci
  else 2 * X * (2 * Q A * Q A ^ s * Λ.p s - 2 * X * Q A * Q A ^ s * (Q A * Λ.h s)) +
    4 * Q A * Q A ^ s * T.Lam Λ * Ci * Λ.r s

/-- Partial sums of `GG`. -/
def LL (s : ℕ) : PowerSeries A :=
  2 * X * (Q A * Λ.a s - X * Λ.a (s + 1)) + 2 * Q A * T.Lam Λ * Ci * Λ.b s

/-- `∑_u q^{max(s,u)} GG_u`. -/
def QQ (s : ℕ) : PowerSeries A :=
  2 * X * (Λ.p s - X * Q A * Λ.h s) + 2 * T.Lam Λ * Ci * Λ.r s -
    2 * X * (1 - X) * (1 + X) * (Λ.p s + X * Λ.h s)

lemma ker_GG (s : ℕ) : qsum (fun u => Q A ^ max s u * T.GG Λ Ci u) = T.QQ Λ Ci s := by
  refine max_kernel (L := T.LL Λ Ci) ?_ (fun s => ?_) (fun s => ?_) (fun s => ?_) s
  · rw [LL, GG, if_pos rfl, Λ.ha, Λ.hh]; ring
  · rw [LL, LL, GG, if_neg (Nat.succ_ne_zero s), Λ.ha (s + 1), Λ.hb, Λ.hh (s + 1), Λ.ha, Λ.hh s, Λ.hh' s,
      Λ.ha, Λ.hh s]; ring
  · rw [QQ, QQ, LL, Λ.hh' s, Λ.hp s, Λ.hr s, Λ.ha, Λ.hh s]; ring
  · rw [QQ]
    exact (((dvd_sub (Λ.dp s) ((Λ.dh s).mul_left _)).mul_left _).add ((Λ.dr s).mul_left _)).sub
      (((Λ.dp s).add ((Λ.dh s).mul_left _)).mul_left _)

variable {Ci} (hCi : Λ.C * Ci = 1)
include hCi

lemma GG_eq (s : ℕ) : T.GG Λ Ci s = 2 * Q A ^ (s + 1) * (2 * X * (1 - X) * T.lam Λ s + T.QQ Λ Ci s) := by
  by_cases h : s = 0
  · subst h
    have h1 := Λ.hp 0
    have h2 := Λ.hC
    have hL : T.Lam Λ = (1 + X) * Λ.a 0 + 2 * X * (Λ.p 0 - Λ.a 0) + 2 * X * (1 - X) * T.sg Λ := rfl
    rw [zero_add, Λ.hh, pow_zero] at h1
    rw [GG, if_pos rfl, lam, if_pos rfl, QQ]
    have h3 : 2 * Q A * T.Lam Λ * Λ.b 0 * Ci = 4 * Q A * T.Lam Λ * Ci * Λ.r 0 + 2 * Q A * T.Lam Λ := by
      linear_combination (-2 * Q A * T.Lam Λ * Ci) * h2 + 2 * Q A * T.Lam Λ * hCi
    rw [h3, hL, h1]; ring
  · rw [GG, if_neg h, lam, if_neg h, QQ]
    rw [pow_succ]; ring

/-- The travel system solved. -/
theorem GV_sol {P : ℕ → M3.PS} (hP : M3.IsBulkSol P) (s : ℕ) :
    2 * X * (1 - X) * T.D Λ * T.φ (M3.GV P s) = T.GG Λ Ci s := by
  refine travel_unique (f := fun s => 2 * X * (1 - X) * T.lam Λ s)
    (v := fun s => 2 * X * (1 - X) * T.D Λ * T.φ (M3.GV P s)) (w := T.GG Λ Ci) (fun s => ?_) (fun s => ?_) s
  · beta_reduce
    have h1 : qsum (fun u => Q A ^ max s u * (2 * X * (1 - X) * T.D Λ * T.φ (M3.GV P u))) =
        2 * X * (1 - X) * T.D Λ * qsum fun u => Q A ^ max s u * T.φ (M3.GV P u) := by
      rw [qsum_mul_left (ker_dvd s _)]; exact qsum_congr fun u => by ring
    rw [h1, ← T.lamV_sol Λ hP]
    linear_combination 2 * X * (1 - X) * T.D Λ * T.GV_eq P s
  · rw [ker_GG]; exact T.GG_eq Λ hCi s

end Tr

end

end HT
#print axioms HT.Tr.GV_sol
