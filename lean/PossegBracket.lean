/-
PossegBracket.lean -- the finite rational arithmetic behind the hand proof of the positivity
segment (paper2b, Lemma `lem:posseg`): for 0 < q <= 0.45,  S_e(q) >= 0.32  and
|s(q)| = q/(1-q) |P12| / S_e <= 0.78.

Standalone: Lean 4 core v4.13.0, no Mathlib, no Std/Batteries. Every theorem is `by decide`
(kernel evaluation of closed Nat arithmetic). No `native_decide`, no `sorry`; `#print axioms`
reports no axioms for every theorem. Modelled on Q1Bracket.lean.

Rationals are pairs (numerator, denominator) of natural numbers, denominator > 0; every quantity
compared below is non-negative. At the endpoint q = 9/20 (so 2(1-q) = 11/10) put

    T j = (11/10)^j (9/20)^(j^2+j)        (numerator of the j-th term of S_e, without (q;q)_(2j))
    Q k = (11/10)^k (9/20)^(k^2+k+1)      (numerator of the k-th term of P12, without
                                           (1-q^(2k))/(q;q)_(2k+1))

WHAT IS CHECKED:
  (E)   1 - 9/20 - (9/20)^2 = 3475/10000          (Euler bound: (q;q)_n >= 1-q-q^2 >= 0.3475)
  (Rt)  2 * (11/10) * (9/20)^10 <= 1              (ratio of consecutive terms <= 1/2 for j >= 4)
  (T)   T1 = 0.22275,  T2 < 0.010048,  T3 < 0.000092,  2 T4 < 4e-7,
        T1 + T2 + T3 + 2 T4 < 0.23290
  (Se)  0.23290 <= (1 - 0.32) * 0.3475            (so 1 - 0.23290/0.3475 >= 0.32)
  (Q)   Q1 = 0.1002375, Q2 < 0.0045215, Q3 < 0.0000413, 2 Q4 < 2e-7,
        Q1 + Q2 + Q3 + 2 Q4 < 0.1048005
  (P)   0.1048005 <= 0.3016 * 0.3475              (so |P12| <= 0.3016)
  (S)   0.45 * 0.3016 <= 0.78 * 0.55 * 0.32       (so |s| <= (0.45/0.55)(0.3016/0.32) <= 0.78)
  (Mon) 9/20 < 2/3 and 9/20 < 3/4                 (thresholds of the term-wise monotonicity)
WHAT IS NOT CHECKED (hand proof in paper2b lem:posseg): the positivity of the tail of Euler's
pentagonal series, the term-wise monotonicity in q, the geometric tail bound, and every analytic
statement.
-/

set_option exponentiation.threshold 100000

abbrev Fr := Nat × Nat

def fadd (a b : Fr) : Fr := (a.1 * b.2 + b.1 * a.2, a.2 * b.2)
def fmul (a b : Fr) : Fr := (a.1 * b.1, a.2 * b.2)
def flt (a b : Fr) : Bool := Nat.blt (a.1 * b.2) (b.1 * a.2)
def fle (a b : Fr) : Bool := Nat.ble (a.1 * b.2) (b.1 * a.2)
def feq (a b : Fr) : Bool := Nat.beq (a.1 * b.2) (b.1 * a.2)
def fpow (a : Fr) (k : Nat) : Fr := (a.1 ^ k, a.2 ^ k)

def qq : Fr := (9, 20)
def cc : Fr := (11, 10)

/-- T j = (11/10)^j (9/20)^(j^2+j) -/
def T (j : Nat) : Fr := fmul (fpow cc j) (fpow qq (j * j + j))
/-- Q k = (11/10)^k (9/20)^(k^2+k+1) -/
def Q (k : Nat) : Fr := fmul (fpow cc k) (fpow qq (k * k + k + 1))

-- (E) 1 - q - q^2 at q = 9/20 equals 3475/10000:  (400 - 180 - 81)/400 = 139/400
theorem checkE : 400 - 180 - 81 = 139 ∧ 139 * 10000 = 3475 * 400 := by decide

-- (Rt) the ratio 2(1-q) q^(2j+2) at j = 4, q = 9/20, is at most 1/2
def checkRt : Bool := fle (fmul (2, 1) (fmul cc (fpow qq 10))) (1, 1)
theorem checkRt_true : checkRt = true := by decide

-- (T) the S_e terms at q = 9/20
def sumT : Fr := fadd (fadd (fadd (T 1) (T 2)) (T 3)) (fmul (2, 1) (T 4))
def checkT : Bool :=
  feq (T 1) (22275, 100000) &&
  flt (T 2) (10048, 1000000) &&
  flt (T 3) (92, 1000000) &&
  flt (fmul (2, 1) (T 4)) (4, 10000000) &&
  flt sumT (23290, 100000)
theorem checkT_true : checkT = true := by decide

-- (Se) 0.23290 <= 0.68 * 0.3475
def checkSe : Bool := fle (23290, 100000) (fmul (68, 100) (3475, 10000))
theorem checkSe_true : checkSe = true := by decide

-- (Q) the P12 terms at q = 9/20
def sumQ : Fr := fadd (fadd (fadd (Q 1) (Q 2)) (Q 3)) (fmul (2, 1) (Q 4))
def checkQ : Bool :=
  feq (Q 1) (1002375, 10000000) &&
  flt (Q 2) (45215, 10000000) &&
  flt (Q 3) (413, 10000000) &&
  flt (fmul (2, 1) (Q 4)) (2, 10000000) &&
  flt sumQ (1048005, 10000000)
theorem checkQ_true : checkQ = true := by decide

-- (P) 0.1048005 <= 0.3016 * 0.3475
def checkP : Bool := fle (1048005, 10000000) (fmul (3016, 10000) (3475, 10000))
theorem checkP_true : checkP = true := by decide

-- (S) 0.45 * 0.3016 <= 0.78 * 0.55 * 0.32
def checkS : Bool := fle (fmul (45, 100) (3016, 10000)) (fmul (78, 100) (fmul (55, 100) (32, 100)))
theorem checkS_true : checkS = true := by decide

-- (Mon) monotonicity thresholds: 9/20 < 2/3 and 9/20 < 3/4
theorem checkMon : 9 * 3 < 2 * 20 ∧ 9 * 4 < 3 * 20 := by decide

#print axioms checkE
#print axioms checkRt_true
#print axioms checkT_true
#print axioms checkSe_true
#print axioms checkQ_true
#print axioms checkP_true
#print axioms checkS_true
#print axioms checkMon

