import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# HTGM11: the telescoping certificate and the final algebra, in an arbitrary commutative ring

Pure algebra; no power series, no groups.  `Dat A` is a pair of sequences `g`, `h` in a commutative ring `A` with
the two three-term relations of `HTGM10` (`g_rec`, `h_rec`), inverses `u = 1/(1-x)`, `w = 1/(1-x²)`, and the two
constants `Cc`, `α` of the closed vectors.

* `ut_rec`, `ut_rec0`: the candidate `ũ_n = (g_n - x g_{n+1})/(1-x) + α h_{n+1}` solves the travel equation.
* `tele`: `κ q^{n+1} g_{n+1} (2ũ_{n+1} + 2ũ_n - g_{n+2} - 2g_{n+1} - g_n) = V_n - V_{n+1}` (one certificate; the sums
  `Q_0`, `M`, `Q` and the symmetry `Π` of the printed proof of Theorem 6.4 are not needed).
* `final_alg`: the boundary term is `𝒳(r, o; κ, x)`.
-/

namespace HTGM

structure Dat (A : Type*) [CommRing A] where
  x : A
  k : A
  u : A
  w : A
  α : A
  Cc : A
  g : ℕ → A
  h : ℕ → A
  hu : (1 - x) * u = 1
  hw : (1 - x ^ 2) * w = 1
  hg : ∀ a, x * (g a + g (a + 2)) = (1 + x ^ 2 - (1 - x ^ 2) * k * x ^ (2 * (a + 1))) * g (a + 1)
  hh : ∀ a, x * (h a + h (a + 2)) = (1 + x ^ 2 - (1 - x ^ 2) * k * x ^ (2 * a + 1)) * h (a + 1)
  hC : Cc * ((1 + x ^ 2 - (1 - x ^ 2) * k * x ^ 2) * g 0 - 2 * x * g 1) = (1 - x ^ 2) ^ 2
  hα : α * (h 0 - h 1) = (x + (1 + x) * k) * g 0 - g 1

namespace Dat

variable {A : Type*} [CommRing A] (D : Dat A)

/-- `ũ_n = U_{n+1}/C` -/
def ut (n : ℕ) : A := (D.g n - D.x * D.g (n + 1)) * D.u + D.α * D.h (n + 1)

def J (a : ℕ) : A := D.x * D.g a ^ 2 + D.x * D.g (a + 1) ^ 2 -
  (1 + D.x ^ 2 - (1 - D.x ^ 2) * D.k * D.x ^ (2 * a)) * D.g a * D.g (a + 1)

def N (a : ℕ) : A := D.g a * D.h (a + 2) - D.g (a + 1) * D.h (a + 1)

def N' (a : ℕ) : A := D.h a * D.g (a + 1) - D.h (a + 1) * D.g a

/-- the telescoping certificate -/
def V (a : ℕ) : A := (1 + D.x) * D.u * D.w ^ 2 * (D.x ^ 2 * D.J a - D.J (a + 1)) -
  2 * D.α * D.w * D.u * (D.x * D.N a + D.x ^ 2 * D.N' a)

/-- the travel equation away from the origin -/
theorem ut_rec (n : ℕ) : D.x * (D.ut (n + 2) + D.ut n) =
    (1 + D.x ^ 2 - (1 - D.x ^ 2) * D.k * D.x ^ (2 * n + 3)) * D.ut (n + 1) -
      (1 - D.x ^ 2) * D.k * (D.x ^ (2 * n + 4) * D.g (n + 2) + D.x ^ (2 * n + 2) * D.g (n + 1)) := by
  have G1 := D.hg n
  have G2 := D.hg (n + 1)
  have H1 := D.hh (n + 1)
  have hu := D.hu
  simp only [ut]
  linear_combination D.u * G1 - D.u * D.x * G2 + D.α * H1 -
    (1 - D.x ^ 2) * D.k * (D.x ^ (2 * n + 2) * D.g (n + 1) + D.x ^ (2 * n + 4) * D.g (n + 2)) * hu

/-- the travel equation at the origin -/
theorem ut_rec0 : D.x * (D.Cc * D.ut 1 + D.Cc * D.ut 0) =
    (1 + D.x ^ 2 - (1 - D.x ^ 2) * D.k * D.x) * (D.Cc * D.ut 0) -
      (1 - D.x ^ 2) * (D.k * D.x ^ 2 * D.Cc * D.g 1 + D.k * D.x ^ 2 * D.Cc * D.g 0 + (1 - D.x ^ 2)) := by
  have G0 := D.hg 0
  have H0 := D.hh 0
  have hu := D.hu
  have hC := D.hC
  have hα := D.hα
  simp only [ut]
  linear_combination D.Cc * (-D.u * D.x) * G0 + D.Cc * D.α * H0 - D.Cc * D.x * hα +
    D.Cc * (-D.g 0 * (1 - (1 + D.x) * D.k * D.x) + D.g 1 * D.x * (1 - (1 - D.x ^ 2) * D.k * D.x)) * hu - hC

theorem LJ (n : ℕ) : D.J n - D.J (n + 1) = (1 - D.x ^ 2) ^ 2 * D.k * D.x ^ (2 * n) * D.g n * D.g (n + 1) := by
  simp only [J]
  linear_combination (D.g n - D.g (n + 2)) * D.hg n

theorem LN (n : ℕ) : D.x * (D.N (n + 1) - D.N n) =
    (1 - D.x ^ 2) * (1 - D.x) * D.k * D.x ^ (2 * n + 2) * D.g (n + 1) * D.h (n + 2) := by
  simp only [N]
  linear_combination D.g (n + 1) * D.hh (n + 1) - D.h (n + 2) * D.hg n

theorem LN' (n : ℕ) : D.x * (D.N' (n + 1) - D.N' n) =
    (1 - D.x ^ 2) * (1 - D.x) * D.k * D.x ^ (2 * n + 1) * D.g (n + 1) * D.h (n + 1) := by
  simp only [N']
  linear_combination D.h (n + 1) * D.hg n - D.g (n + 1) * D.hh n

/-- the certificate -/
theorem tele (n : ℕ) : D.k * D.x ^ (2 * n + 2) * D.g (n + 1) *
    (2 * D.ut (n + 1) + 2 * D.ut n - D.g (n + 2) - 2 * D.g (n + 1) - D.g n) = D.V n - D.V (n + 1) := by
  have j1 := D.LJ n
  have j2 := D.LJ (n + 1)
  have n1 := D.LN n
  have n2 := D.LN' n
  have hu := D.hu
  have hw := D.hw
  simp only [V, ut]
  generalize D.J n = J0 at *
  generalize D.J (n + 1) = J1 at *
  generalize D.J (n + 1 + 1) = J2 at *
  generalize D.N n = N0 at *
  generalize D.N (n + 1) = N1 at *
  generalize D.N' n = M0 at *
  generalize D.N' (n + 1) = M1 at *
  linear_combination
    (D.k * D.x ^ (2 * n + 2) * D.g (n + 1) * (2 * D.g (n + 1) + D.g n + D.g (n + 2)) -
      2 * D.k * D.x ^ (2 * n + 2) * D.g (n + 1) * D.α * (D.h (n + 1) + D.h (n + 2)) * ((1 - D.x ^ 2) * D.w)) * hu +
    (-(D.k * D.x ^ (2 * n + 2) * D.g (n + 1)) * (1 + D.x) * D.u * (D.g n - D.g (n + 2)) * (1 + (1 - D.x ^ 2) * D.w) -
      2 * D.k * D.x ^ (2 * n + 2) * D.g (n + 1) * D.α * (D.h (n + 1) + D.h (n + 2))) * hw -
    (1 + D.x) * D.u * D.w ^ 2 * D.x ^ 2 * j1 + (1 + D.x) * D.u * D.w ^ 2 * j2 -
    2 * D.α * D.w * D.u * n1 - 2 * D.α * D.w * D.u * D.x * n2

end Dat

/-! ### The closed form `𝒳` (copies of `HT.Dl`, `HT.Nf`, `HT.Xf` of `HTClosed`, same text) -/

section Xcl
variable {S : Type*} [CommRing S] (k x r o u w d m : S)

def Dl' : S := 1 + x ^ 2 - (1 - x ^ 2) * k * x ^ 2 - 2 * x ^ 2 * r

def Nf' : S := k * (x ^ 2 - 2 + 2 * u) - k * (1 - x ^ 2) * x * r +
  x * (1 + x) ^ 2 * w ^ 2 * (1 + x ^ 2 * r ^ 2 - (1 + x ^ 2 - (1 - x ^ 2) * k) * r) -
  2 * x ^ 2 * (x + (1 + x) * k - x * r) * w * u * m *
    ((r - 1) + o * (x ^ 2 - (1 - x ^ 2) * k - x ^ 2 * r))

def Xf' : S := (1 - x ^ 2) ^ 4 * Nf' k x r o u w m * d ^ 2 + (1 - x ^ 2) ^ 3 * (1 + x * r) * d

theorem Phi_zero (hu : (1 - x) * u = 1) (hw : (1 - x ^ 2) * w = 1) (hm : (1 - x * o) * m = 1) :
    Dl' k x r * ((2 * ((1 - x ^ 2 * r) * u + x * o * ((x + (1 + x) * k - x * r) * m)) - (1 + x * r)) - 1 - x
      * r) + (1 - x ^ 2) * (k * x ^ 2 * (2 * ((1 - x ^ 2 * r) * u + x * o * ((x + (1 + x) * k - x * r) * m)) -
      (1 + x * r)) + ((1 + x) * u * w ^ 2 * (x ^ 2 * (x + x ^ 3 * r ^ 2 - (1 + x ^ 2 - (1 - x ^ 2) * k) * x *
      r) - (x ^ 3 * r ^ 2 + x - (1 + x ^ 2 - (1 - x ^ 2) * k * x ^ 2) * x * r)) - 2 * w * u * ((x + (1 + x) * k
      - x * r) * m) * ((x * o * (1 + x ^ 2 - (1 - x ^ 2) * k * x) - x - x ^ 3 * r * o) + x ^ 2 * (x * r - x *
      o))) - Nf' k x r o u w m) = 0 := by
  unfold Dl' Nf'
  linear_combination
    (4*k*m*o*r*x^4 + 4*k*m*o*r*x^3 - 2*k*m*o*x^4 - 2*k*m*o*x^3 - 2*k*m*o*x^2 - 2*k*m*o*x + k*r*w^2*x^7 +
      2*k*r*w^2*x^6 - k*r*w^2*x^5 - 4*k*r*w^2*x^4 - k*r*w^2*x^3 + 2*k*r*w^2*x^2 + k*r*w^2*x + k*r*x^3 - k*r*x +
      2*k*x^2 - 2*k - 4*m*o*r^2*x^4 + 6*m*o*r*x^4 + 2*m*o*r*x^2 - 2*m*o*x^4 - 2*m*o*x^2 - r^2*w^2*x^7 -
      2*r^2*w^2*x^6 + 2*r^2*w^2*x^4 + r^2*w^2*x^3 - 4*r^2*x^3 + r*w^2*x^7 + 2*r*w^2*x^6 + r*w^2*x^5 - r*w^2*x^3
      - 2*r*w^2*x^2 - r*w^2*x + 2*r*x^3 - 4*r*x^2 + 2*r*x - w^2*x^5 - 2*w^2*x^4 + 2*w^2*x^2 + w^2*x + 2*x^2 + 2) * hu +
    (2*k*m*o*r*u*w*x^7 - 4*k*m*o*r*u*w*x^5 + 2*k*m*o*r*u*w*x^3 - 4*k*m*o*r*u*x^5 + 4*k*m*o*r*u*x^3 +
      2*k*m*o*u*w*x^6 - 4*k*m*o*u*w*x^4 + 2*k*m*o*u*w*x^2 + 2*k*m*o*u*x^5 - 2*k*m*o*u*x - 2*k*m*r*u*w*x^6 +
      4*k*m*r*u*w*x^4 - 2*k*m*r*u*w*x^2 - 2*k*m*u*w*x^5 + 4*k*m*u*w*x^3 - 2*k*m*u*w*x + k*r*u*w*x^6 -
      k*r*u*w*x^5 - 2*k*r*u*w*x^4 + 2*k*r*u*w*x^3 + k*r*u*w*x^2 - k*r*u*w*x - k*r*u*x^4 + k*r*u*x^3 + k*r*u*x^2
      - k*r*u*x + 2*k*u*w*x^5 - 4*k*u*w*x^3 + 2*k*u*w*x - 2*k*u*x^3 + 2*k*u*x - 2*m*o*r^2*u*w*x^7 +
      2*m*o*r^2*u*w*x^6 + 2*m*o*r^2*u*w*x^5 - 2*m*o*r^2*u*w*x^4 + 4*m*o*r^2*u*x^5 - 4*m*o*r^2*u*x^4 +
      2*m*o*r*u*w*x^7 - 4*m*o*r*u*w*x^6 + 4*m*o*r*u*w*x^4 - 2*m*o*r*u*w*x^3 - 6*m*o*r*u*x^5 + 6*m*o*r*u*x^4 -
      2*m*o*r*u*x^3 + 2*m*o*r*u*x^2 + 2*m*o*u*w*x^6 - 2*m*o*u*w*x^5 - 2*m*o*u*w*x^4 + 2*m*o*u*w*x^3 +
      2*m*o*u*x^5 - 2*m*o*u*x^4 + 2*m*o*u*x^3 - 2*m*o*u*x^2 + 2*m*r^2*u*w*x^6 - 2*m*r^2*u*w*x^5 -
      2*m*r^2*u*w*x^4 + 2*m*r^2*u*w*x^3 - 2*m*r*u*w*x^6 + 4*m*r*u*w*x^5 - 4*m*r*u*w*x^3 + 2*m*r*u*w*x^2 -
      2*m*u*w*x^5 + 2*m*u*w*x^4 + 2*m*u*w*x^3 - 2*m*u*w*x^2 + 4*r^2*u*w*x^5 - 4*r^2*u*w*x^3 - 4*r^2*u*x^3 -
      6*r*u*w*x^5 + 4*r*u*w*x^3 + 2*r*u*w*x + 6*r*u*x^3 + 2*r*u*x + 2*u*w*x^5 - 2*u*w*x - 2*u*x^3 - 2*u*x) * hw +
    (-2*k*r*u*w^2*x^8 + 6*k*r*u*w^2*x^6 - 6*k*r*u*w^2*x^4 + 2*k*r*u*w^2*x^2 - 2*k*u*w^2*x^7 + 6*k*u*w^2*x^5 -
      6*k*u*w^2*x^3 + 2*k*u*w^2*x + 2*r^2*u*w^2*x^8 - 2*r^2*u*w^2*x^7 - 4*r^2*u*w^2*x^6 + 4*r^2*u*w^2*x^5 +
      2*r^2*u*w^2*x^4 - 2*r^2*u*w^2*x^3 - 2*r*u*w^2*x^8 + 4*r*u*w^2*x^7 + 2*r*u*w^2*x^6 - 8*r*u*w^2*x^5 +
      2*r*u*w^2*x^4 + 4*r*u*w^2*x^3 - 2*r*u*w^2*x^2 - 2*u*w^2*x^7 + 2*u*w^2*x^6 + 4*u*w^2*x^5 - 4*u*w^2*x^4 -
      2*u*w^2*x^3 + 2*u*w^2*x^2) * hm

theorem Xid (hu : (1 - x) * u = 1) (hw : (1 - x ^ 2) * w = 1) (hd : Dl' k x r * d = 1)
    (hm : (1 - x * o) * m = 1) :
    (k * x ^ 2 * ((1 - x ^ 2) ^ 2 * d) + (1 - x ^ 2)) * (((1 - x ^ 2) ^ 2 * d) * (2 * ((1 - x ^ 2 * r) * u +
      x * o * ((x + (1 + x) * k - x * r) * m)) - (1 + x * r))) + ((1 - x ^ 2) ^ 2 * d) ^ 2 * ((1 + x) * u * w ^
      2 * (x ^ 2 * (x + x ^ 3 * r ^ 2 - (1 + x ^ 2 - (1 - x ^ 2) * k) * x * r) - (x ^ 3 * r ^ 2 + x - (1 + x ^
      2 - (1 - x ^ 2) * k * x ^ 2) * x * r)) - 2 * w * u * ((x + (1 + x) * k - x * r) * m) * ((x * o * (1 + x ^
      2 - (1 - x ^ 2) * k * x) - x - x ^ 3 * r * o) + x ^ 2 * (x * r - x * o))) = Xf' k x r o u w d m := by
  have hP := Phi_zero k x r o u w m hu hw hm
  unfold Xf'
  linear_combination (-((1 - x ^ 2) ^ 3 * d * ((2 * ((1 - x ^ 2 * r) * u + x * o * ((x + (1 + x) * k - x * r) * m)) - (1 + x * r)) - 1 - x * r))) * hd + (1 - x ^ 2) ^ 3 * d ^ 2 * hP

end Xcl

namespace Dat

variable {A : Type*} [CommRing A] (D : Dat A)

/-- the boundary term of the telescoped sum is `𝒳(r, o; κ, x)` -/
theorem final_alg (r o d m : A) (hr : D.g 1 = D.x * r * D.g 0) (ho : D.h 1 = D.x * o * D.h 0)
    (hd : Dl' D.k D.x r * d = 1) (hm : (1 - D.x * o) * m = 1) :
    (D.k * D.x ^ 2 * (D.Cc * D.g 0) + (1 - D.x ^ 2)) * (2 * (D.Cc * D.ut 0) - D.Cc * (D.g 1 + D.g 0)) +
      D.Cc ^ 2 * D.V 0 = Xf' D.k D.x r o D.u D.w d m := by
  have hg0 := D.hg 0
  have hh0 := D.hh 0
  have hC := D.hC
  have hα := D.hα
  have hu := D.hu
  have hw := D.hw
  have X := Xid D.k D.x r o D.u D.w d m hu hw hd hm
  simp only [V, J, N, N', ut]
  simp only [Nat.reduceAdd, Nat.reduceMul] at hg0 hh0 ⊢
  generalize D.g 0 = g0 at *
  generalize D.g 1 = g1 at *
  generalize D.g 2 = g2 at *
  generalize D.h 0 = h0 at *
  generalize D.h 1 = h1 at *
  generalize D.h 2 = h2 at *
  generalize D.x = x at *
  generalize D.k = k at *
  generalize D.u = u at *
  generalize D.w = w at *
  generalize D.α = α at *
  generalize D.Cc = Cc at *
  have hγ : Cc * g0 = (1 - x ^ 2) ^ 2 * d := by
    unfold Dl' at hd
    linear_combination d * hC + 2 * x * Cc * d * hr - Cc * g0 * hd
  have hβ : α * h0 = g0 * (x + (1 + x) * k - x * r) * m := by
    linear_combination m * hα - m * hr + α * m * ho - α * h0 * hm
  have e1 : Cc * ((g0 - x * g1) * u + α * h1) =
      Cc * g0 * ((1 - x ^ 2 * r) * u + x * o * ((x + (1 + x) * k - x * r) * m)) := by
    linear_combination (-Cc * x * u) * hr + Cc * α * ho + Cc * x * o * hβ
  have e2 : Cc * (g1 + g0) = Cc * g0 * (1 + x * r) := by linear_combination Cc * hr
  have e3 : Cc ^ 2 * (x * g0 ^ 2 + x * g1 ^ 2 - (1 + x ^ 2 - (1 - x ^ 2) * k) * g0 * g1) =
      (Cc * g0) ^ 2 * (x + x ^ 3 * r ^ 2 - (1 + x ^ 2 - (1 - x ^ 2) * k) * x * r) := by
    linear_combination Cc ^ 2 * (x * (g1 + x * r * g0) - (1 + x ^ 2 - (1 - x ^ 2) * k) * g0) * hr
  have e4 : Cc ^ 2 * (x * g1 ^ 2 + x * g2 ^ 2 - (1 + x ^ 2 - (1 - x ^ 2) * k * x ^ 2) * g1 * g2) =
      (Cc * g0) ^ 2 * (x ^ 3 * r ^ 2 + x - (1 + x ^ 2 - (1 - x ^ 2) * k * x ^ 2) * x * r) := by
    linear_combination Cc ^ 2 * (g2 - g0) * hg0 +
      Cc ^ 2 * (x * (g1 + x * r * g0) - (1 + x ^ 2 - (1 - x ^ 2) * k * x ^ 2) * g0) * hr
  have e5 : Cc ^ 2 * α * (x * (g0 * h2 - g1 * h1)) = (Cc * g0) ^ 2 * ((x + (1 + x) * k - x * r) * m) *
      (x * o * (1 + x ^ 2 - (1 - x ^ 2) * k * x) - x - x ^ 3 * r * o) := by
    linear_combination Cc ^ 2 * α * g0 * hh0 + Cc ^ 2 * α * (g0 * (1 + x ^ 2 - (1 - x ^ 2) * k * x) - x * g1) * ho -
      Cc ^ 2 * α * h0 * x ^ 2 * o * hr +
      Cc ^ 2 * g0 * (x * o * (1 + x ^ 2 - (1 - x ^ 2) * k * x) - x - x ^ 3 * r * o) * hβ
  have e6 : Cc ^ 2 * α * (h0 * g1 - h1 * g0) = (Cc * g0) ^ 2 * ((x + (1 + x) * k - x * r) * m) *
      (x * r - x * o) := by
    linear_combination Cc ^ 2 * α * h0 * hr - Cc ^ 2 * α * g0 * ho + Cc ^ 2 * g0 * (x * r - x * o) * hβ
  rw [← hγ] at X
  rw [← X]
  linear_combination 2 * (k * x ^ 2 * (Cc * g0) + (1 - x ^ 2)) * e1 - (k * x ^ 2 * (Cc * g0) + (1 - x ^ 2)) * e2 +
    (1 + x) * u * w ^ 2 * (x ^ 2 * e3 - e4) - 2 * w * u * (e5 + x ^ 2 * e6)

end Dat

end HTGM

#print axioms HTGM.Dat.ut_rec
#print axioms HTGM.Dat.ut_rec0
#print axioms HTGM.Dat.tele
#print axioms HTGM.Dat.final_alg
