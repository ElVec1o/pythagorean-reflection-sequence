import SF6

/-!
# The certificate: `∑_s ((1-x) λ_s G_s + 4x²(1-x)² w_s)` telescopes
-/

namespace HT

open PowerSeries

noncomputable section

section Poly
variable {R : Type*} [CommRing R]

/-- `w_s`, `s ≥ 1`; `t = q^s`. -/
def w0F (x t p h : R) : R := 2 * t * p ^ 2 + (1 + x ^ 2) * t * p * (x ^ 2 * h) +
  x * (t * p + x ^ 2 * t * (x ^ 2 * h)) * (p + h)

/-- `V_s`, the part without `Λ/C`. -/
def V1F (x t p a : R) : R := x * ((4 + 8 * x - 12 * x ^ 2) * t * p ^ 2 - 4 * (1 - x ^ 2) ^ 2 * t ^ 2 * p * a -
  2 * (1 - x ^ 2) ^ 2 * p * a + 2 * (1 - x ^ 2) ^ 2 * t * a ^ 2)
/-- `V_s`, the coefficient of `Λ/C`. -/
def V2F (x t p a r b : R) : R := (4 * x + 4 * x ^ 2 - 4 * (x ^ 2) ^ 2) * t * p * r -
  (2 * x - 2 * (x ^ 2) ^ 2) * p * b + (2 * x - 2 * x ^ 2) * a * r + (2 * x - 2 * x ^ 3) * t * a * b -
  (4 * x - 4 * x ^ 3) * t ^ 2 * a * r

lemma cert1 (x t h a : R) : let q := x ^ 2; let p := q * h + (1 - q) * t * a; let a' := a + 2 * (t * q) * (q * h)
    (1 - x) * ((1 + x) * (p + x * h)) * (2 * x * (2 * q * t * p - 2 * x * q * t * (q * h))) +
      4 * x ^ 2 * (1 - x) ^ 2 * w0F x t p h = V1F x t p a - V1F x (t * q) (q * h) a' := by
  intro q p a'; simp only [q, p, a', w0F, V1F]; ring

lemma cert2 (x t h a g b : R) : let q := x ^ 2; let p := q * h + (1 - q) * t * a
    let a' := a + 2 * (t * q) * (q * h); let r := g + (1 - q) * (t * q) * b; let b' := b + 2 * (t * q) * g
    (1 - x) * ((1 + x) * (p + x * h)) * (4 * q * t * r) =
      V2F x t p a r b - V2F x (t * q) (q * h) a' g b' := by
  intro q p a' r b'; simp only [q, p, a', r, b', V2F]; ring

/-- `R_y`. -/
def Ry (x a P sg : R) : R := (1 - 2 * x - x ^ 2 + 4 * x ^ 3 + 2 * x ^ 4) * a ^ 2 +
  2 * x * (1 + x ^ 2 + 2 * x ^ 4) * a * P + 4 * x ^ 3 * P ^ 2 + 4 * x ^ 3 * (1 - x ^ 2) * sg * (x ^ 2 * a + P)

/-- `w_0`. -/
def w00F (x a p h sg : R) : R := a * p + a * (x ^ 2 * h) + x ^ 2 * (x ^ 2 * h) * p +
  x * (a + x ^ 2 * (x ^ 2 * h)) * (p + h) + sg * (a + x ^ 2 * (x ^ 2 * h))

lemma certF (x a h e g sg Ci C : R) (hC : 2 * (g + (1 - x ^ 2) * x ^ 2 * e) = e - C) (hCi : C * Ci = 1) :
    let q := x ^ 2; let p := q * h + (1 - q) * a; let a' := a + 2 * q * (q * h); let e' := e + 2 * q * g
    let L := (1 + x) * a + 2 * x * (p - a) + 2 * x * (1 - x) * sg
    (1 - x) * ((1 + x) * (p + x * h) + sg) *
      (2 * x * (q * a - 2 * x * q * (q * h) - x * a) + 2 * q * L * e * Ci) +
      4 * x ^ 2 * (1 - x) ^ 2 * w00F x a p h sg + (V1F x q (q * h) a' + L * Ci * V2F x q (q * h) a' g e') =
    x * (L ^ 2 * e * Ci - Ry x a (p - a) sg) := by
  have h' : C = e - 2 * (g + (1 - x ^ 2) * x ^ 2 * e) := by linear_combination hC
  subst h'
  intro q p a' e' L
  simp only [q, p, a', e', L, w00F, V1F, V2F, Ry]
  linear_combination (-(x * ((1 - x) * a + 2 * x ^ 4 * h) *
    ((1 + x) * a + 2 * x * (x ^ 2 * h + (1 - x ^ 2) * a - a) + 2 * x * (1 - x) * sg))) * hCi

end Poly

namespace Tr
variable {A : Type*} [CommRing A] (T : Tr A) (Λ : Ladder A) {Ci : PowerSeries A}

/-- `w_s`. -/
abbrev w0 (Λ : Ladder A) (s : ℕ) : PowerSeries A := w0F X (Q A ^ s) (Λ.p s) (Λ.h s)
abbrev w00 : PowerSeries A := w00F X (Λ.a 0) (Λ.p 0) (Λ.h 0) (T.sg Λ)

/-- `V_s`. -/
def VV (Ci : PowerSeries A) (s : ℕ) : PowerSeries A := V1F X (Q A ^ s) (Λ.p s) (Λ.a s) +
  T.Lam Λ * Ci * V2F X (Q A ^ s) (Λ.p s) (Λ.a s) (Λ.r s) (Λ.b s)

lemma VV_dvd (s : ℕ) : X ^ s ∣ T.VV Λ Ci s := by
  have h0 : (X : PowerSeries A) ^ s ∣ Q A ^ s := by rw [Q_pow]; exact pow_dvd_pow _ (by omega)
  refine h0.trans ?_
  obtain ⟨p, hp⟩ := Λ.dp s
  obtain ⟨r, hr⟩ := Λ.dr s
  rw [VV, V1F, V2F, hp, hr]
  generalize Q A ^ s = t
  refine ⟨?_, ?_⟩
  · exact X * ((4 + 8 * X - 12 * X ^ 2) * t ^ 2 * p ^ 2 - 4 * (1 - X ^ 2) ^ 2 * t ^ 2 * p * Λ.a s -
      2 * (1 - X ^ 2) ^ 2 * p * Λ.a s + 2 * (1 - X ^ 2) ^ 2 * Λ.a s ^ 2) +
      T.Lam Λ * Ci * ((4 * X + 4 * X ^ 2 - 4 * (X ^ 2) ^ 2) * t ^ 2 * p * r -
      (2 * X - 2 * (X ^ 2) ^ 2) * p * Λ.b s + (2 * X - 2 * X ^ 2) * Λ.a s * r +
      (2 * X - 2 * X ^ 3) * Λ.a s * Λ.b s - (4 * X - 4 * X ^ 3) * t ^ 2 * Λ.a s * r)
  · ring

lemma VV_step (s : ℕ) : (1 - X) * T.lam Λ (s + 1) * T.GG Λ Ci (s + 1) + 4 * X ^ 2 * (1 - X) ^ 2 * w0 Λ (s + 1) =
    T.VV Λ Ci (s + 1) - T.VV Λ Ci (s + 1 + 1) := by
  have h1 := cert1 (X : PowerSeries A) (Q A ^ (s + 1)) (Λ.h (s + 1)) (Λ.a (s + 1))
  have h2 := cert2 (X : PowerSeries A) (Q A ^ (s + 1)) (Λ.h (s + 1)) (Λ.a (s + 1)) (Λ.r (s + 1 + 1)) (Λ.b (s + 1))
  have hp := Λ.hp (s + 1)
  have ha := Λ.ha (s + 1)
  have hr := Λ.hr (s + 1)
  have hb := Λ.hb (s + 1)
  rw [Λ.hh (s + 1)] at hp ha
  rw [pow_succ (Q A) (s + 1)] at ha hr hb
  simp only at h1 h2
  rw [← hp, ← ha] at h1 h2
  rw [← hr, ← hb] at h2
  rw [lam, GG, if_neg (Nat.succ_ne_zero s), if_neg (Nat.succ_ne_zero s), VV, VV, pow_succ (Q A) (s + 1),
    Λ.hh (s + 1)]
  linear_combination h1 + T.Lam Λ * Ci * h2

lemma VV_zero (hCi : Λ.C * Ci = 1) : (1 - X) * T.lam Λ 0 * T.GG Λ Ci 0 + 4 * X ^ 2 * (1 - X) ^ 2 * T.w00 Λ +
    T.VV Λ Ci 1 = X * (T.Lam Λ ^ 2 * Λ.b 0 * Ci - Ry X (Λ.a 0) (PP Λ) (T.sg Λ)) := by
  have hr := Λ.hr 0
  have hp := Λ.hp 0
  have ha := Λ.ha 0
  have hb := Λ.hb 0
  have hC := Λ.hC
  simp only [zero_add, pow_zero, pow_one, mul_one, Λ.hh] at hr hp ha hb
  rw [hr] at hC
  have h1 := certF (X : PowerSeries A) (Λ.a 0) (Λ.h 0) (Λ.b 0) (Λ.r 1) (T.sg Λ) Ci Λ.C hC hCi
  simp only at h1
  rw [← hp, ← ha, ← hb] at h1
  rw [lam, GG, if_pos rfl, if_pos rfl, VV, pow_one, show Λ.p 1 = Q A * Λ.h 0 from Λ.hh 0, w00, Lam]
  linear_combination h1

end Tr

end

end HT
#print axioms HT.Tr.VV_step
#print axioms HT.Tr.VV_zero
