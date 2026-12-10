/-
Q1Bracket.lean -- the finite rational arithmetic behind the hand proof of the location of the
smallest travel pole q_1 (BC/q1_hand.tex, Lemma `lem:q1hand`).

Standalone: Lean 4 core v4.13.0, no Mathlib, no Std/Batteries. Every theorem is `by decide`
(kernel evaluation of closed Nat arithmetic; Nat literals are GMP-accelerated in the kernel).
No `native_decide`, no `sorry`; `#print axioms` reports no axioms for every theorem.

Rationals are pairs (numerator, denominator) of natural numbers, denominator > 0; every quantity
compared below is non-negative, so no signs are needed. For q = n/d with 0 < n < d,

    t k q = 2^k (1-q)^k q^(k^2) / (q;q)_(2k)          (the k-th term of 1 - Sigma_1 = F(1,q))

is the exact rational 2^k (d-n)^k n^(k^2) d^(k(2k+1)) / ( d^(k + k^2) * prod_{m=1}^{2k} (d^m - n^m) ).

WHAT IS CHECKED:
  (R)  ratio bound:      2 b^3 < (21/100)(1-b^3)(1-b^4)                       at b = 9/20
  (M)  monotonicity:     t2(b0) * C < t1'(a0),  with a0 = 41/100, b0 = 9/20,
                         rho = 2 b0^5 / ((1-b0^5)(1-b0^6)) < 1,
                         C   = (4 - 3 rho + rho^2)/(a0 (1-rho)^3) + 1/((1-b0)^3 (1-rho)),
                         t1'(a0) = 2 (1+a0^2)/(1-a0^2)^2
  (S)  a0 < sqrt 2 - 1:  (100 + 41)^2 < 2 * 100^2
  (P1) 1 - t1 + t2 - t3 > 0                 at q = 4489/10000   (= 0.67^2)
  (P2) 1 - t1 + t2 - t3 + t4 < 0            at q = 9/20
  (P3) 1 - t1 + ... - t7 > 0                at q = 10^26 / 14916177871144^2
  (P4) 1 - t1 + ... + t8 < 0                at q = 10^26 / 14916177871143^2
  (P5) 1 - t1 + ... - t11 > 0               at q = 10^52 / 149161778711437422683671275^2
  (P6) 1 - t1 + ... + t12 < 0               at q = 10^52 / 149161778711437422683671274^2
  (B)  9/20 < (6709/10000)^2,  4/9 < 4489/10000,  3*(9/20)^2 < 1  (so 0.45 < 1/sqrt 3)
WHAT IS NOT CHECKED (hand proof in q1_hand.tex): the alternating-series bracketing, the
term-wise monotonicity in q, the derivative estimate that turns (M) into "F(1,.) is strictly
decreasing on [a0,b0]", and every analytic statement.
-/

-- only silences the elaborator warning for large `^`; the kernel evaluates Nat.pow by GMP anyway
set_option exponentiation.threshold 100000

abbrev Fr := Nat × Nat

def fadd (a b : Fr) : Fr := (a.1 * b.2 + b.1 * a.2, a.2 * b.2)
def fmul (a b : Fr) : Fr := (a.1 * b.1, a.2 * b.2)
def fdiv (a b : Fr) : Fr := (a.1 * b.2, a.2 * b.1)
def flt (a b : Fr) : Bool := Nat.blt (a.1 * b.2) (b.1 * a.2)
def fpos (a : Fr) : Bool := Nat.blt 0 a.1 && Nat.blt 0 a.2
def fone : Fr := (1, 1)
def fnat (k : Nat) : Fr := (k, 1)
/-- 1 - a, for 0 <= a <= 1 (checked separately where needed) -/
def fcompl (a : Fr) : Fr := (a.2 - a.1, a.2)
def fpow (a : Fr) (k : Nat) : Fr := (a.1 ^ k, a.2 ^ k)

/-- numerator of (q;q)_m * d^(m(m+1)/2), i.e. prod_{i=1}^m (d^i - n^i) -/
def pochNum (n d : Nat) : Nat → Nat
  | 0 => 1
  | m + 1 => pochNum n d m * (d ^ (m + 1) - n ^ (m + 1))

/-- t k (n/d) as an exact fraction -/
def tt (n d k : Nat) : Fr :=
  (2 ^ k * (d - n) ^ k * n ^ (k * k) * d ^ (k * (2 * k + 1)),
   d ^ (k + k * k) * pochNum n d (2 * k))

/-- sum of t_k over k in [lo, hi] with k ≡ lo mod 2, step 2 -/
def tsum (n d : Nat) : Nat → Nat → Fr
  | k, 0 => tt n d k
  | k, s + 1 => fadd (tt n d k) (tsum n d (k + 2) s)

/-- S_K(q) = sum_{k=0}^K (-1)^k t_k, compared as (even part) vs (odd part).
    `evenPart n d K` = sum of t_k, k even, k <= K ; `oddPart` likewise for k odd. -/
def evenPart (n d K : Nat) : Fr := tsum n d 0 (K / 2)
def oddPart (n d K : Nat) : Fr := tsum n d 1 ((K + 1) / 2 - 1)

/-- S_K(n/d) > 0 -/
def Spos (n d K : Nat) : Bool := flt (oddPart n d K) (evenPart n d K)
/-- S_K(n/d) < 0 -/
def Sneg (n d K : Nat) : Bool := flt (evenPart n d K) (oddPart n d K)

/-- sanity: t_0 = 1 -/
theorem t0_one : tt 3 7 0 = (1, 1) := by decide

-- (R) ratio bound at b = 9/20 : 2 b^3 < (21/100)(1-b^3)(1-b^4)  (in particular < 1)
def b : Fr := (9, 20)
def checkR : Bool := flt (fmul (fnat 2) (fpow b 3)) (fmul (21, 100) (fmul (fcompl (fpow b 3)) (fcompl (fpow b 4))))
theorem checkR_true : checkR = true := by decide

-- (M) monotonicity constants
def a0 : Fr := (41, 100)
def b0 : Fr := (9, 20)
def rho : Fr := fdiv (fmul (fnat 2) (fpow b0 5)) (fmul (fcompl (fpow b0 5)) (fcompl (fpow b0 6)))
def rhoLtOne : Bool := flt rho fone
/-- 4 - 3 rho + rho^2, written as (4 + rho^2) - 3 rho with Nat arithmetic on a common denominator:
    with rho = r/s this is (4 s^2 - 3 r s + r^2)/s^2, positive since r < s. -/
def quad : Fr := (4 * rho.2 * rho.2 + rho.1 * rho.1 - 3 * rho.1 * rho.2, rho.2 * rho.2)
def quadOK : Bool := Nat.ble (3 * rho.1 * rho.2) (4 * rho.2 * rho.2 + rho.1 * rho.1)
def oneMrho : Fr := fcompl rho
def Cconst : Fr :=
  fadd (fdiv quad (fmul a0 (fpow oneMrho 3)))
       (fdiv fone (fmul (fpow (fcompl b0) 3) oneMrho))
def t1prime : Fr := fdiv (fmul (fnat 2) (fadd fone (fpow a0 2))) (fpow (fcompl (fpow a0 2)) 2)
def t2b0 : Fr := tt 9 20 2
def checkM : Bool := rhoLtOne && quadOK && flt (fmul t2b0 Cconst) t1prime
theorem checkM_true : checkM = true := by decide

-- (S) a0 = 41/100 < sqrt 2 - 1  <=>  141^2 < 2 * 100^2
theorem checkS : 141 * 141 < 2 * 100 * 100 := by decide

-- (P1), (P2): the coarse bracket 0.4489 < q_1 < 0.45
def checkP1 : Bool := Spos 4489 10000 3
def checkP2 : Bool := Sneg 9 20 4
theorem checkP1_true : checkP1 = true := by decide
theorem checkP2_true : checkP2 = true := by decide

-- (P3), (P4): the fine bracket  1.4916177871143 < beta_2 = q_1^(-1/2) < 1.4916177871144
--   q_lo = 10^26 / 14916177871144^2 ,  q_hi = 10^26 / 14916177871143^2
def nlo : Nat := 10 ^ 26
def dlo : Nat := 14916177871144 ^ 2
def dhi : Nat := 14916177871143 ^ 2
def checkP3 : Bool := Spos nlo dlo 7
def checkP4 : Bool := Sneg nlo dhi 8
-- both points lie in [a0, b0] = [0.41, 0.45]
def checkRange : Bool := Nat.blt (41 * dlo) (100 * nlo) && Nat.blt (20 * nlo) (9 * dhi)
theorem checkP3_true : checkP3 = true := by decide
theorem checkP4_true : checkP4 = true := by decide
theorem checkRange_true : checkRange = true := by decide

-- (P5), (P6): the 26-decimal bracket printed in paper1 lem:beta2-pole,
--   1.49161778711437422683671274 < beta_2 < 1.49161778711437422683671275
def nlo2 : Nat := 10 ^ 52
def dlo2 : Nat := 149161778711437422683671275 ^ 2
def dhi2 : Nat := 149161778711437422683671274 ^ 2
def checkP5 : Bool := Spos nlo2 dlo2 11
def checkP6 : Bool := Sneg nlo2 dhi2 12
def checkRange2 : Bool := Nat.blt (41 * dlo2) (100 * nlo2) && Nat.blt (20 * nlo2) (9 * dhi2)
theorem checkP5_true : checkP5 = true := by decide
theorem checkP6_true : checkP6 = true := by decide
theorem checkRange2_true : checkRange2 = true := by decide

-- (B) bookkeeping: 0.45 < 0.6709^2 ; 4/9 < 0.4489 ; 3 * 0.45^2 < 1 (so 0.45 < 1/sqrt 3)
theorem checkB : 9 * 100000000 < 20 * 6709 * 6709 ∧ 4 * 10000 < 9 * 4489 ∧ 3 * 81 < 400 := by
  decide

#print axioms checkM_true
#print axioms checkP1_true
#print axioms checkP2_true
#print axioms checkP3_true
#print axioms checkP4_true
#print axioms checkP5_true
#print axioms checkP6_true
#print axioms checkR_true
#print axioms checkS
#print axioms checkB
#print axioms checkRange_true
#print axioms checkRange2_true
