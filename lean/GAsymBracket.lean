/-
GAsymBracket.lean  --  finite arithmetic behind Lemma `lem:Gminus` and the ratio C_minus over C_plus
of Theorem `thm:Gasym` (paper2a.tex). Standalone, no Mathlib, kernel `decide` only.

WHAT IS CHECKED (exact integer/rational arithmetic, rationals as Int x Nat pairs):
  with xl = 67/100, xh = 671/1000, ql = xl^2, qh = xh^2, and for j >= 1, e >= 0,
    U j e = 2^j (1-ql)^j qh^e / (qh;qh)_{2j},   L j e = 2^j (1-qh)^j ql^e / (ql;ql)_{2j},
  (c1) 4 qh^8 < (1 - qh^9)^2                       (tail ratio <= 1/2 for j >= 4)
  (c2) Alow := 1 - U 1 2 + L 2 6 - U 3 12 - 2 U 4 20 > 0
  (c3) Blow := 1 - U 1 0 + L 2 2 - U 3 6 - 2 U 4 12 < 0
  (c4) (1+xl+2xl^2+xl^3) Alow + (xh+xh^2+xh^3) Blow > 0
  (p1),(p2) the two polynomial identities in Z[x] behind the closed form of the reduced pairing
       (Prop. Pitilde), and (p3),(p4) the substitutions x -> -x used for C_minus over C_plus.
WHAT IS NOT CHECKED: that A and B lie in [Alow, .] and [Blow, .] (the term-wise monotonicity
and tail argument of the paper), that x_1 lies in [xl, xh] (Corollary cor:beta), and every
analytic statement. Those are the hand proof in the paper.
-/

abbrev Q := Int × Nat   -- (numerator, positive denominator)

def qof (n : Int) (d : Nat) : Q := (n, d)
def one : Q := (1, 1)
def qadd (a b : Q) : Q := (a.1 * b.2 + b.1 * a.2, a.2 * b.2)
def qneg (a : Q) : Q := (-a.1, a.2)
def qsub (a b : Q) : Q := qadd a (qneg b)
def qmul (a b : Q) : Q := (a.1 * b.1, a.2 * b.2)
def qpow (a : Q) : Nat → Q
  | 0 => one
  | n + 1 => qmul (qpow a n) a
/-- division by a positive rational (positivity of `b` is checked separately) -/
def qdiv (a b : Q) : Q := (a.1 * (b.2 : Int), a.2 * b.1.toNat)
def qpos (a : Q) : Bool := decide (0 < a.1) && decide (0 < a.2)
def qneg? (a : Q) : Bool := decide (a.1 < 0) && decide (0 < a.2)
def qlt (a b : Q) : Bool := decide (a.1 * (b.2 : Int) < b.1 * (a.2 : Int))

def poch (q : Q) : Nat → Q
  | 0 => one
  | n + 1 => qmul (poch q n) (qsub one (qpow q (n + 1)))

def xl : Q := qof 67 100
def xh : Q := qof 671 1000
def ql : Q := qmul xl xl
def qh : Q := qmul xh xh

def two : Q := qof 2 1
def Ub (j e : Nat) : Q := qdiv (qmul (qmul (qpow two j) (qpow (qsub one ql) j)) (qpow qh e)) (poch qh (2 * j))
def Lb (j e : Nat) : Q := qdiv (qmul (qmul (qpow two j) (qpow (qsub one qh) j)) (qpow ql e)) (poch ql (2 * j))

def pochOK : Bool := qpos (poch qh 8) && qpos (poch ql 8) && qpos (poch qh 6) && qpos (poch ql 4)
  && qpos (poch qh 2) && qpos (poch ql 6) && qpos (poch qh 4)

def Alow : Q := qsub (qsub (qadd (qsub one (Ub 1 2)) (Lb 2 6)) (Ub 3 12)) (qmul two (Ub 4 20))
def Blow : Q := qsub (qsub (qadd (qsub one (Ub 1 0)) (Lb 2 2)) (Ub 3 6)) (qmul two (Ub 4 12))

def c1 : Bool := qlt (qmul (qof 4 1) (qpow qh 8)) (qpow (qsub one (qpow qh 9)) 2)
def c2 : Bool := qpos Alow
def c3 : Bool := qneg? Blow
def Pl : Q := qadd (qadd (qadd one xl) (qmul two (qpow xl 2))) (qpow xl 3)
def mh : Q := qadd (qadd xh (qpow xh 2)) (qpow xh 3)
def c4 : Bool := qpos (qadd (qmul Pl Alow) (qmul mh Blow))

theorem pochOK_true : pochOK = true := by decide
theorem c1_true : c1 = true := by decide
theorem c2_true : c2 = true := by decide
theorem c3_true : c3 = true := by decide
theorem c4_true : c4 = true := by decide

/- polynomials in Z[x] as coefficient lists, lowest degree first -/
def padd : List Int → List Int → List Int
  | [], b => b
  | a, [] => a
  | x :: xs, y :: ys => (x + y) :: padd xs ys
def pscale (c : Int) (p : List Int) : List Int := p.map (c * ·)
def pmul : List Int → List Int → List Int
  | [], _ => []
  | a :: as, b => padd (pscale a b) (0 :: pmul as b)
def ptrim (p : List Int) : List Int := (p.reverse.dropWhile (· == 0)).reverse
def peq (a b : List Int) : Bool := ptrim (padd a (pscale (-1) b)) == []
/-- p(-x) -/
def pneg (p : List Int) : List Int := (p.enum.map fun (i, c) => if i % 2 == 0 then c else -c)

def X : List Int := [0, 1]
def onePx : List Int := [1, 1]          -- 1+x
def onePx2 : List Int := [1, 0, 1]      -- 1+x^2
def oneMx2 : List Int := [1, 0, -1]     -- 1-x^2
def x2 : List Int := [0, 0, 1]
def x4 : List Int := [0, 0, 0, 0, 1]
def Pp : List Int := [1, -1, 2, -1]     -- 1-x+2x^2-x^3
def Qp : List Int := [1, -1, 1]         -- 1-x+x^2

-- coefficient of A:  (1+x)(1+x^2)(x(1+x)-x^2) + x^4(1-x^2) = x(1+x)^2 P(x)
def p1 : Bool := peq (padd (pmul (pmul onePx onePx2) (padd (pmul X onePx) (pscale (-1) x2))) (pmul x4 oneMx2))
                    (pmul (pmul X (pmul onePx onePx)) Pp)
-- coefficient of B:  -(1+x)(1+x^2)x^2 + x^4(1-x^2) = -x^2(1+x)^2 Q(x)
def p2 : Bool := peq (padd (pscale (-1) (pmul (pmul onePx onePx2) x2)) (pmul x4 oneMx2))
                    (pscale (-1) (pmul (pmul x2 (pmul onePx onePx)) Qp))
-- substitutions x -> -x:  P(-x) = 1+x+2x^2+x^3,  (-x) Q(-x) = -(x+x^2+x^3)
def p3 : Bool := peq (pneg Pp) [1, 1, 2, 1]
def p4 : Bool := peq (pneg (pmul X Qp)) [0, -1, -1, -1]

theorem p1_true : p1 = true := by decide
theorem p2_true : p2 = true := by decide
theorem p3_true : p3 = true := by decide
theorem p4_true : p4 = true := by decide

#print axioms c4_true
#print axioms p1_true
