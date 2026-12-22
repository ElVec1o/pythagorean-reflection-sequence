import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Algebra.Algebra.Basic

/-!
# The cubic forms of Section 4 and Lemma 4.5 (`lem:mod2`)

`NV0 + x NV1 = N_V`, `NU0 + x NU1 = N_U` in the letters `A, B, C, E`; `X = 2 N_0 + (1+q) N_1`.
With `A = 1 + 2a, …` one has `X = 2 (x_0 + (1+q)^κ (a+b) + 2 rest)`, `κ = ε + 1`, which contains (b) and (c) of
Lemma 4.5.
-/

namespace HT

section
variable {S : Type*} [CommRing S]

/-- Even part of `N_V = Λ_1² E - R_1 C`. -/
def NV0 (q A B C E : S) : S := (A ^ 2 + q * B ^ 2) * E - (1 - q + 2 * q ^ 2) * A ^ 2 * C
/-- Odd part of `R_1`. -/
def R1o (q A B : S) : S := (-3 + 4 * q - 2 * q ^ 2) * A ^ 2 - (1 - q + 2 * q ^ 2) * (A * B) + q * B ^ 2
/-- Odd part of `N_V`. -/
def NV1 (q A B C E : S) : S := -2 * A * B * E - R1o q A B * C
/-- Even part of `N_U = ((1+q)Λ_q)² E - (1+q)² R_q C`. -/
def NU0 (q A B C E : S) : S :=
  (((1 + q - q ^ 2) * A - q ^ 2 * B) ^ 2 + q * (q * A - B) ^ 2) * E -
    (1 + q) ^ 2 * (1 - q + 2 * q ^ 2) * A ^ 2 * C
/-- Odd part of `N_U`. -/
def NU1 (q A B C E : S) : S :=
  2 * ((1 + q - q ^ 2) * A - q ^ 2 * B) * (q * A - B) * E -
    ((1 + q) ^ 2 * R1o q A B + q ^ 2 * (1 - q ^ 2) * (A + B) * ((2 * q - 1) * A - B)) * C

/-- `R_1`, as printed. -/
def R1p (x A B : S) : S :=
  (1 - 3 * x - x ^ 2 + 4 * x ^ 3 + 2 * x ^ 4 - 2 * x ^ 5) * A ^ 2 -
    x * (1 - x ^ 2 + 2 * x ^ 4) * A * B + x ^ 3 * B ^ 2
/-- `N_V = Λ_1² E - R_1 C`, `Λ_1 = A - xB`, as printed. -/
def NVp (x A B C E : S) : S := (A - x * B) ^ 2 * E - R1p x A B * C
/-- `N_U = ((1+q)Λ_q)² E - (1+q)² R_q C`, as printed. -/
def NUp (x A B C E : S) : S :=
  ((1 + x) * ((1 - x + 2 * x ^ 2 - x ^ 3) * A - x * (1 - x + x ^ 2) * B)) ^ 2 * E -
    ((1 + x ^ 2) ^ 2 * R1p x A B + x ^ 5 * (1 - (x ^ 2) ^ 2) * (A + B) * ((2 * x ^ 2 - 1) * A - B)) * C

lemma NV_eq (x A B C E : S) : NVp x A B C E = NV0 (x ^ 2) A B C E + x * NV1 (x ^ 2) A B C E := by
  unfold NVp NV0 NV1 R1o R1p; ring

lemma NU_eq (x A B C E : S) : NUp x A B C E = NU0 (x ^ 2) A B C E + x * NU1 (x ^ 2) A B C E := by
  unfold NUp NU0 NU1 R1o R1p; ring

/-- `(X_V(1+2a,…)/2 - x_V - (1+q)²(a+b))/2`. -/
def restV (q a b c e : S) : S :=
  a^2*(4*c*q^3 - 12*c*q^2 + 2*c*q + 2*c + 4*e + 2*q^3 - 6*q^2 + q + 3) + a*(4*b*c*q^3 +
    2*b*c*q^2 + 2*b*c - 4*b*e*q - 4*b*e + 2*b*q^3 + b*q^2 - 2*b*q - b + 6*c*q^3 - 11*c*q^2 +
    2*c*q + 3*c - 2*e*q + 2*e + 3*q^3 - 6*q^2 - q + 2) + b^2*(-2*c*q^2 - 2*c*q + 4*e*q - q^2 +
    q) + b*(2*c*q^3 - c*q^2 - 2*c*q + c + 2*e*q - 2*e + q^3 - q^2 - q - 1) + c*(2*q^3 - 3*q^2
    + 1)
/-- `(X_U(1+2a,…)/2 - x_U - (1+q)⁴(a+b))/2`. -/
def restU (q a b c e : S) : S :=
  a^2*(4*c*q^6 + 6*c*q^5 - 10*c*q^4 - 20*c*q^3 - 4*c*q^2 + 6*c*q + 2*c - 4*e*q^3 + 4*e*q^2 +
    12*e*q + 4*e + 2*q^6 + 3*q^5 - 5*q^4 - 12*q^3 + 9*q + 3) + a*(4*b*c*q^6 + 4*b*c*q^5 +
    2*b*c*q^4 + 8*b*c*q^3 + 8*b*c*q^2 + 4*b*c*q + 2*b*c + 4*b*e*q^4 - 8*b*e*q^3 - 16*b*e*q^2 -
    8*b*e*q - 4*b*e + 2*b*q^6 + 2*b*q^5 + 3*b*q^4 - 4*b*q^2 - 2*b*q - b + 6*c*q^6 + 8*c*q^5 -
    9*c*q^4 - 16*c*q^3 + 8*c*q + 3*c + 2*e*q^4 - 8*e*q^3 - 4*e*q^2 + 8*e*q + 2*e + 3*q^6 +
    4*q^5 - 4*q^4 - 14*q^3 - 5*q^2 + 6*q + 2) + b^2*(-2*c*q^5 - 4*c*q^4 - 4*c*q^3 - 4*c*q^2 -
    2*c*q + 4*e*q^4 + 4*e*q^3 + 4*e*q^2 + 4*e*q - q^5 + q) + b*(2*c*q^6 - 3*c*q^4 + c +
    6*e*q^4 - 4*e*q^2 - 2*e + q^6 + q^4 - 2*q^3 - 5*q^2 - 2*q - 1) + c*(2*q^6 + 2*q^5 - 3*q^4
    - 4*q^3 + 2*q + 1) + e*(2*q^4 - 2*q^3 - 2*q^2 + 2*q)

/-- `X_V/2`. -/
def XV (q a b c e : S) : S :=
  (2 * q ^ 3 - 3 * q ^ 2 + 1) + (1 + q) ^ 2 * (a + b) + 2 * restV q a b c e
/-- `X_U/2`. -/
def XU (q a b c e : S) : S :=
  (2 * q ^ 6 + 2 * q ^ 5 - q ^ 4 - 6 * q ^ 3 - 2 * q ^ 2 + 4 * q + 1) + (1 + q) ^ 4 * (a + b) +
    2 * restU q a b c e

lemma XV_eq (q a b c e : S) :
    2 * NV0 q (1 + 2 * a) (1 + 2 * b) (1 + 2 * c) (1 + 2 * e) +
      (1 + q) * NV1 q (1 + 2 * a) (1 + 2 * b) (1 + 2 * c) (1 + 2 * e) = 2 * XV q a b c e := by
  unfold NV0 NV1 R1o XV restV; ring

lemma XU_eq (q a b c e : S) :
    2 * NU0 q (1 + 2 * a) (1 + 2 * b) (1 + 2 * c) (1 + 2 * e) +
      (1 + q) * NU1 q (1 + 2 * a) (1 + 2 * b) (1 + 2 * c) (1 + 2 * e) = 2 * XU q a b c e := by
  unfold NU0 NU1 R1o XU restU; ring

/-- `G_V`, `2 G_V = (2-q) A + q B`. -/
def GV (q a b : S) : S := 1 + 2 * a + q * (b - a)
/-- `G_U`, `2 G_U = (2+q-2q²) A + q B`. -/
def GU (q a b : S) : S := (1 - q ^ 2) * (1 + 2 * a) + q * (1 + a + b)

lemma GV_eq (q a b : S) : 2 * GV q a b = (2 - q) * (1 + 2 * a) + q * (1 + 2 * b) := by unfold GV; ring
lemma GU_eq (q a b : S) : 2 * GU q a b = (2 + q - 2 * q ^ 2) * (1 + 2 * a) + q * (1 + 2 * b) := by
  unfold GU; ring

variable {S' : Type*} [CommRing S'] (θ : S →+* S') (q a b c e : S)
lemma map_XV : θ (XV q a b c e) = XV (θ q) (θ a) (θ b) (θ c) (θ e) := by
  simp only [XV, restV, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, map_neg]
lemma map_XU : θ (XU q a b c e) = XU (θ q) (θ a) (θ b) (θ c) (θ e) := by
  simp only [XU, restU, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, map_neg]
lemma map_NV0 : θ (NV0 q a b c e) = NV0 (θ q) (θ a) (θ b) (θ c) (θ e) := by
  simp only [NV0, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
lemma map_NV1 : θ (NV1 q a b c e) = NV1 (θ q) (θ a) (θ b) (θ c) (θ e) := by
  simp only [NV1, R1o, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, map_neg]
lemma map_NU0 : θ (NU0 q a b c e) = NU0 (θ q) (θ a) (θ b) (θ c) (θ e) := by
  simp only [NU0, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
lemma map_NU1 : θ (NU1 q a b c e) = NU1 (θ q) (θ a) (θ b) (θ c) (θ e) := by
  simp only [NU1, R1o, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, map_neg]
lemma map_NVp : θ (NVp q a b c e) = NVp (θ q) (θ a) (θ b) (θ c) (θ e) := by
  simp only [NVp, R1p, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
lemma map_NUp : θ (NUp q a b c e) = NUp (θ q) (θ a) (θ b) (θ c) (θ e) := by
  simp only [NUp, R1p, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
lemma map_GV : θ (GV q a b) = GV (θ q) (θ a) (θ b) := by
  simp only [GV, map_add, map_sub, map_mul, map_ofNat, map_one]
lemma map_GU : θ (GU q a b) = GU (θ q) (θ a) (θ b) := by
  simp only [GU, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]

/-- Left side of the closed form of `V`. -/
def LV (x A B C V : S) : S := x * C * ((2 - x ^ 2) * A + x ^ 2 * B) ^ 2 * V
/-- Left side of the closed form of `U`. -/
def LU (x A B C U : S) : S := x * C * ((2 + x ^ 2 - 2 * (x ^ 2) ^ 2) * A + x ^ 2 * B) ^ 2 * U
/-- Right side of the closed form of `V`. -/
def RV (x A B C E : S) : S := (1 + x) ^ 2 * NVp x A B C E
/-- Right side of the closed form of `U`. -/
def RU (x A B C E : S) : S := (1 + x) ^ 2 * NUp x A B C E

lemma map_LV (x V : S) : θ (LV x a b c V) = LV (θ x) (θ a) (θ b) (θ c) (θ V) := by
  simp only [LV, map_add, map_sub, map_mul, map_pow, map_ofNat]
lemma map_LU (x V : S) : θ (LU x a b c V) = LU (θ x) (θ a) (θ b) (θ c) (θ V) := by
  simp only [LU, map_add, map_sub, map_mul, map_pow, map_ofNat]
lemma map_RV : θ (RV q a b c e) = RV (θ q) (θ a) (θ b) (θ c) (θ e) := by
  simp only [RV, map_NVp, map_add, map_mul, map_pow, map_one]
lemma map_RU : θ (RU q a b c e) = RU (θ q) (θ a) (θ b) (θ c) (θ e) := by
  simp only [RU, map_NUp, map_add, map_mul, map_pow, map_one]

variable {ω : S'} (hω : ω ^ 2 = θ q) (V : S')
include hω
lemma LV_split : LV ω (θ a) (θ b) (θ c) V = ω * θ c * θ ((2 - q) * a + q * b) ^ 2 * V := by
  simp only [LV, hω, map_add, map_sub, map_mul, map_ofNat]
lemma LU_split : LU ω (θ a) (θ b) (θ c) V = ω * θ c * θ ((2 + q - 2 * q ^ 2) * a + q * b) ^ 2 * V := by
  simp only [LU, hω, map_add, map_sub, map_mul, map_pow, map_ofNat]
lemma RV_split : RV ω (θ a) (θ b) (θ c) (θ e) =
    (1 + ω) ^ 2 * (θ (NV0 q a b c e) + ω * θ (NV1 q a b c e)) := by
  rw [RV, NV_eq, hω, map_NV0, map_NV1]
lemma RU_split : RU ω (θ a) (θ b) (θ c) (θ e) =
    (1 + ω) ^ 2 * (θ (NU0 q a b c e) + ω * θ (NU1 q a b c e)) := by
  rw [RU, NU_eq, hω, map_NU0, map_NU1]
end

end HT
#print axioms HT.XU_eq
