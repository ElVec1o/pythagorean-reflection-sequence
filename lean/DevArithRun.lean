/-
DevArithRun.lean  --  Mathlib-free (Lean core v4.13.0).  Imports DevArithBase.

Lemma lem:arith of deviation_depth.tex, part 1: the polynomial μ = c t² − e t + c, the
product b = μ m (`muMul`), the rewriting b_j = c (m_j − 2 m_{j−1} + m_{j−2}) + d m_{j−1}
with d = 2c − e (`beta`, eq. (second) of the draft), and the "run" estimate behind (SL):
if m_0 = 1, m_1 = 2 then, J being the length of the run m_j = j + 1,
  J = 1  ⇒  |b_2| ≥ c − 2d,     J ≥ 2  ⇒  |b_J| + |b_{J+1}| ≥ c − d.
(The draft states the weaker consequence S_L ≥ c − 2d; only these two-term forms are used.)
-/
import DevArithBase

namespace Dev

/-- the coefficients of `b = μ m`, `μ = c t² − e t + c` -/
def muMul (c e : Int) (m : Int → Int) (j : Int) : Int := c * m j - e * m (j - 1) + c * m (j - 2)

/-- `c (x_j − 2x_{j−1} + x_{j−2}) + (2c − e) x_{j−1}` -/
def beta (c e : Int) (x : Int → Int) (j : Int) : Int :=
  c * (x j - 2 * x (j - 1) + x (j - 2)) + (2 * c - e) * x (j - 1)

theorem muMul_eq_beta (c e : Int) (m : Int → Int) (j : Int) : muMul c e m j = beta c e m j := by
  unfold muMul beta
  rw [Int.mul_add c, Int.mul_sub c, Int.sub_mul (2 * c) e, Int.mul_left_comm c 2,
    Int.mul_assoc 2 c]
  omega

theorem beta_rev (c e : Int) (m : Int → Int) (N j : Int) :
    beta c e (fun i => m (N - i)) j = beta c e m (N + 2 - j) := by
  unfold beta
  show c * (m (N - j) - 2 * m (N - (j - 1)) + m (N - (j - 2))) + (2 * c - e) * m (N - (j - 1)) = _
  rw [show N - (j - 1) = N + 2 - j - 1 by omega, show N - (j - 2) = N + 2 - j by omega,
    show N - j = N + 2 - j - 2 by omega]
  rw [show m (N + 2 - j - 2) - 2 * m (N + 2 - j - 1) + m (N + 2 - j) =
    m (N + 2 - j) - 2 * m (N + 2 - j - 1) + m (N + 2 - j - 2) by omega]

theorem beta_neg (c e : Int) (x : Int → Int) (j : Int) :
    beta c e (fun i => - x i) j = - beta c e x j := by
  unfold beta
  show c * (-x j - 2 * -x (j - 1) + -x (j - 2)) + (2 * c - e) * -x (j - 1) = _
  rw [show -x j - 2 * -x (j - 1) + -x (j - 2) = -(x j - 2 * x (j - 1) + x (j - 2)) by omega,
    Int.mul_neg, Int.mul_neg]
  omega

/-- the run estimate -/
theorem run_lemma {c e : Int} (hc : 0 < c) (hd : 0 ≤ 2 * c - e) (x : Int → Int) (K : Nat)
    (hK : 2 ≤ K) (h0 : x 0 = 1) (h1 : x 1 = 2) (hxK : x K ≠ K + 1) :
    ∃ J : Nat, 1 ≤ J ∧ J < K ∧ (∀ j : Nat, j ≤ J → x j = j + 1) ∧
      (J = 1 → c - 2 * (2 * c - e) ≤ iabs (beta c e x 2)) ∧
      (2 ≤ J → c - (2 * c - e) ≤ iabs (beta c e x J) + iabs (beta c e x (J + 1))) := by
  obtain ⟨j0, hj0, hlo, hmin⟩ := exists_least (fun j => x j ≠ j + 1) 0 K
    ⟨K, hxK, by omega, by omega⟩
  have hj2 : 2 ≤ j0 := by
    refine Classical.byContradiction fun h => ?_
    rcases (show j0 = 0 ∨ j0 = 1 by omega) with h' | h' <;> subst h'
    · exact hj0 (by rw [h0]; rfl)
    · exact hj0 (by rw [h1]; rfl)
  have hjK : j0 ≤ K := by
    refine Classical.byContradiction fun h => hmin K (by omega) (by omega) hxK
  have hrun : ∀ j : Nat, (j : Int) < j0 → x j = j + 1 := fun j hj =>
    Classical.byContradiction fun h => hmin j (by omega) hj h
  refine ⟨(j0 - 1).toNat, by omega, by omega, fun j hj => hrun j (by omega), ?_, ?_⟩
  · intro hJ
    have hj02 : j0 = 2 := by omega
    have hx2 : x 2 ≠ 3 := by
      have h := hj0; rw [hj02] at h; exact h
    have hb : beta c e x 2 = c * (x 2 - 2 * 2 + 1) + (2 * c - e) * 2 := by
      unfold beta
      rw [show (2 : Int) - 1 = 1 by decide, show (2 : Int) - 2 = 0 by decide, h0, h1]
    rw [hb]
    have h3 := c_le_iabs_mul hc (y := x 2 - 2 * 2 + 1) (by omega)
    have := iabs_def (c * (x 2 - 2 * 2 + 1) + (2 * c - e) * 2)
    have := iabs_def (c * (x 2 - 2 * 2 + 1))
    omega
  · intro hJ
    have eJ : (((j0 - 1).toNat : Nat) : Int) = j0 - 1 := by omega
    rw [eJ]
    have a0 : x (j0 - 1) = j0 := by
      have := hrun (j0 - 1).toNat (by omega); rw [eJ] at this; rw [this]; omega
    have a1 : x (j0 - 1 - 1) = j0 - 1 := by
      have := hrun (j0 - 2).toNat (by omega)
      rw [show (((j0 - 2).toNat : Nat) : Int) = j0 - 1 - 1 by omega] at this; rw [this]; omega
    have a2 : x (j0 - 1 - 2) = j0 - 2 := by
      have := hrun (j0 - 3).toNat (by omega)
      rw [show (((j0 - 3).toNat : Nat) : Int) = j0 - 1 - 2 by omega] at this; rw [this]; omega
    have hbJ : beta c e x (j0 - 1) = (2 * c - e) * (j0 - 1) := by
      unfold beta
      rw [a0, a1, a2, show (j0 : Int) - 2 * (j0 - 1) + (j0 - 2) = 0 by omega, Int.mul_zero,
        Int.zero_add]
    have hbJ1 : beta c e x (j0 - 1 + 1) =
        c * (x j0 - 2 * j0 + (j0 - 1)) + ((2 * c - e) * (j0 - 1) + (2 * c - e)) := by
      unfold beta
      rw [show (j0 : Int) - 1 + 1 = j0 by omega,
        show (j0 : Int) - 2 = j0 - 1 - 1 by omega, a0, a1]
      have hm : (2 * c - e) * ((j0 : Int) - 1 + 1) = (2 * c - e) * (j0 - 1) + (2 * c - e) := by
        rw [Int.mul_add, Int.mul_one]
      rw [show (j0 : Int) - 1 + 1 = j0 by omega] at hm
      rw [hm]
    rw [hbJ, hbJ1]
    have hy : x j0 - 2 * j0 + (j0 - 1) ≠ 0 := by
      intro h; exact hj0 (by omega)
    have h3 := c_le_iabs_mul hc hy
    have h4 : 0 ≤ (2 * c - e) * (j0 - 1) := Int.mul_nonneg hd (by omega)
    have := iabs_def ((2 * c - e) * (j0 - 1))
    have := iabs_def (c * (x j0 - 2 * j0 + (j0 - 1)) + ((2 * c - e) * (j0 - 1) + (2 * c - e)))
    have := iabs_def (c * (x j0 - 2 * j0 + (j0 - 1)))
    omega

end Dev
