/-
T2Convex.lean  --  core Lean 4 (v4.13.0), NO imports, no Mathlib, no native_decide.

Source: private/improve_2026-12-09/T2/SCOUT.md section 1.2 (remark on convexity) and 3.3, read
with T2/STEP4_REPORT.md section 7 (the sign condition is SUFFICIENT, not a boundary).

Setting (cp ≤ ct, the branch where `sigma(m,m') = A*max + B*min`, `A = ct/2`, `B = cp - ct/2`;
`cp = c_pass`, `ct = c_turn`, `ce = c_e`).  `sigma2 = 2*sigma` over `Int`.  The cost of the
edge `j` (crossing number `m`) together with its two adjacent sites is, doubled,
`cost2 ce l m r = 2*ce*m + sigma2 l m + sigma2 m r`.

Proved:
  * `sigma2_raise`      : sigma2 (m+2) m' - sigma2 m m' ≥ 2*(2*cp - ct)   (i.e. ≥ 2*(2B)).
  * `cost2_raise`       : raising one crossing number by 2 changes cost2 by at least
                           4*ce + 4*(2*cp - ct)    (= 2 * (2ce + 4B), real units 2ce+4cp-2ct).
  * `sign_iff`          : 0 ≤ 2ce+4cp-2ct  ↔  ct ≤ ce + 2*cp, and the exponent form
                           ct - cp ≤ ce + cp ↔ ct ≤ ce + 2*cp  (the condition rho ≥ t read on exponents).
  * `raise_not_cheaper` : SUFFICIENT: cp ≤ ct ≤ ce+2cp ⇒ raising never lowers the cost.
  * `rhoB_pos`, `rhoB_lt_one`: rho_B = (1-t)/(1+t-2*rho*t) with 0<t<1, 0<rho<1 satisfies
                           0 < rho_B < 1 (STRICT).  Stated for t = a/N, rho = b/N rational with
                           a common denominator N, as  0 < N*(N-a) < N*N + a*N - 2*a*b.

NOT covered (T2/LEAN_REPORT.md): `ct > ce+2cp` is NOT claimed to make anything fail; the sign
condition is only sufficient for the Lemma-T argument and is not a boundary of non-vanishing
(STEP4 sec. 7).  Not formalised: rho = x^(ct-cp), t = x^(ce+cp) as real powers, the monotonicity
x^a ≥ x^b for 0<x<1, real t, rho; the equivalence "rho ≥ t for all x" is only stated on exponents;
the link between local convexity and the min over crossing numbers of a whole walk (STEP4 caveat 4);
the branch ct < cp; the pairing, the poles.
-/

namespace T2Convex

/-- Doubled site cost `2*sigma(m,m') = ct*max + (2*cp - ct)*min` (Int). -/
def sigma2 (cp ct m m' : Nat) : Int :=
  (ct : Int) * ((max m m' : Nat) : Int) + (2 * (cp : Int) - ct) * ((min m m' : Nat) : Int)

/-- Doubled cost of one edge with crossing number `m` and its two adjacent sites. -/
def cost2 (ce cp ct l m r : Nat) : Int :=
  2 * (ce : Int) * (m : Int) + sigma2 cp ct l m + sigma2 cp ct m r

theorem sigma2_comm (cp ct m m' : Nat) : sigma2 cp ct m m' = sigma2 cp ct m' m := by
  unfold sigma2
  rw [Nat.max_comm, Nat.min_comm]

theorem sigma2_raise (cp ct m m' : Nat) (hle : cp ≤ ct) :
    sigma2 cp ct (m + 2) m' - sigma2 cp ct m m' ≥ 2 * (2 * (cp : Int) - ct) := by
  unfold sigma2
  rcases Nat.lt_or_ge (m + 1) m' with h | h
  · -- m' ≥ m+2 : max unchanged, min raised by 2
    have a1 : max (m + 2) m' = m' := by omega
    have a2 : min (m + 2) m' = m + 2 := by omega
    have b1 : max m m' = m' := by omega
    have b2 : min m m' = m := by omega
    rw [a1, a2, b1, b2]
    have : ((m + 2 : Nat) : Int) = (m : Int) + 2 := by omega
    rw [this, Int.mul_add]
    omega
  · rcases Nat.lt_or_ge m m' with h2 | h2
    · -- m' = m+1
      have a1 : max (m + 2) m' = m + 2 := by omega
      have a2 : min (m + 2) m' = m' := by omega
      have b1 : max m m' = m' := by omega
      have b2 : min m m' = m := by omega
      have hm' : m' = m + 1 := by omega
      rw [a1, a2, b1, b2, hm']
      have e1 : ((m + 2 : Nat) : Int) = (m : Int) + 2 := by omega
      have e2 : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
      rw [e1, e2]
      simp only [Int.mul_add]
      omega
    · -- m' ≤ m : max raised by 2, min unchanged
      have a1 : max (m + 2) m' = m + 2 := by omega
      have a2 : min (m + 2) m' = m' := by omega
      have b1 : max m m' = m := by omega
      have b2 : min m m' = m' := by omega
      rw [a1, a2, b1, b2]
      have : ((m + 2 : Nat) : Int) = (m : Int) + 2 := by omega
      rw [this, Int.mul_add]
      have hc : (cp : Int) ≤ ct := by omega
      omega

theorem cost2_raise (ce cp ct l m r : Nat) (hle : cp ≤ ct) :
    cost2 ce cp ct l (m + 2) r - cost2 ce cp ct l m r ≥ 4 * (ce : Int) + 4 * (2 * (cp : Int) - ct) := by
  unfold cost2
  have h1 := sigma2_raise cp ct m l hle
  have h2 := sigma2_raise cp ct m r hle
  rw [sigma2_comm cp ct l (m + 2), sigma2_comm cp ct l m]
  have e : ((m + 2 : Nat) : Int) = (m : Int) + 2 := by omega
  rw [e, Int.mul_add]
  omega

/-- The sign condition `0 ≤ 2ce + 4cp - 2ct` is `ct ≤ ce + 2cp`; and the exponent comparison
`ct - cp ≤ ce + cp` (rho = x^(ct-cp) ≥ t = x^(ce+cp) for all x in (0,1)) is the same. -/
theorem sign_iff (ce cp ct : Nat) :
    (0 ≤ 2 * (ce : Int) + 4 * (cp : Int) - 2 * (ct : Int)) ↔ ct ≤ ce + 2 * cp := by
  omega

theorem exponent_iff (ce cp ct : Nat) :
    ((ct : Int) - cp ≤ (ce : Int) + cp) ↔ ct ≤ ce + 2 * cp := by
  omega

/-- SUFFICIENT condition only: if `cp ≤ ct ≤ ce + 2cp`, raising one crossing number by 2 never
lowers the (doubled) cost.  No converse is claimed. -/
theorem raise_not_cheaper (ce cp ct l m r : Nat) (h1 : cp ≤ ct) (h2 : ct ≤ ce + 2 * cp) :
    cost2 ce cp ct l m r ≤ cost2 ce cp ct l (m + 2) r := by
  have := cost2_raise ce cp ct l m r h1
  omega

/-! ## rho_B strictly in (0,1)

`rho_B = (1-t)/(1+t-2*rho*t)` (STEP4 section 2).  With `t = a/N`, `rho = b/N`, `0<a<N`, `0<b<N`
(so 0<t<1, 0<rho<1), multiply numerator and denominator by `N^2`:
`num = N*(N-a) = N*N - a*N`, `den = N*N + a*N - 2*a*b`.  `0 < rho_B < 1` is `0 < num < den`
(then `den > 0` too). -/

theorem rhoB_pos (a b N : Nat) (ha : a < N) (hb : b < N) (ha0 : 0 < a) (hb0 : 0 < b) :
    (0 : Int) < (N : Int) * N - (a : Int) * N := by
  have : a * N < N * N := Nat.mul_lt_mul_of_pos_right ha (by omega)
  have h : ((a * N : Nat) : Int) < ((N * N : Nat) : Int) := by omega
  simp only [Int.natCast_mul] at h
  omega

theorem rhoB_lt_one (a b N : Nat) (ha : a < N) (hb : b < N) (ha0 : 0 < a) (hb0 : 0 < b) :
    (N : Int) * N - (a : Int) * N <
      (N : Int) * N + (a : Int) * N - 2 * ((a : Int) * b) := by
  have : a * b < a * N := Nat.mul_lt_mul_of_pos_left hb ha0
  have h : ((a * b : Nat) : Int) < ((a * N : Nat) : Int) := by omega
  simp only [Int.natCast_mul] at h
  omega

end T2Convex

#print axioms T2Convex.sigma2_raise
#print axioms T2Convex.cost2_raise
#print axioms T2Convex.sign_iff
#print axioms T2Convex.exponent_iff
#print axioms T2Convex.raise_not_cheaper
#print axioms T2Convex.rhoB_pos
#print axioms T2Convex.rhoB_lt_one
