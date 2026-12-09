/-
DevArithEnds.lean  --  Mathlib-free (Lean core v4.13.0).  Imports DevArithRun.

Lemma lem:arith of deviation_depth.tex, part 2: the sums S_L, S_R of the draft, bounded on
explicit windows of [2, k] (k = n + 1 = deg m), and the case J + J' ≥ k of (B).
Notation: b = μ m (`muMul c e m`), profile b̃ = `prof (muMul c e m) 0 (n + 3)`,
d = 2c − e.
-/
import DevArithRun

namespace Dev

/-- left end not good (m₀ = 1, m₁ = 2): the window [2, J+1] carries at least c − 2d -/
theorem left_S {c e : Int} (hc0 : 0 < c) (hd : 0 ≤ 2 * c - e) (m : Int → Int) (n : Nat)
    (hn : 1 ≤ n) (hm0 : m 0 = 1) (hL : m 1 = 2) (hmN : iabs (m (n + 1)) = 1) :
    ∃ J : Nat, 1 ≤ J ∧ J < n + 1 ∧ (∀ j : Nat, j ≤ J → m j = j + 1) ∧
      c - 2 * (2 * c - e) ≤ sumI (prof (muMul c e m) 0 (n + 3)) 2 J := by
  have hxK : m ((n + 1 : Nat) : Int) ≠ ((n + 1 : Nat) : Int) + 1 := by
    rw [show ((n + 1 : Nat) : Int) = (n : Int) + 1 by push_cast; rfl]
    have := iabs_def (m (n + 1)); omega
  obtain ⟨J, hJ1, hJK, hrun, hb1, hb2⟩ := run_lemma hc0 hd m (n + 1) (by omega) hm0 hL hxK
  refine ⟨J, hJ1, hJK, hrun, ?_⟩
  have hnn : ∀ k, 0 ≤ prof (muMul c e m) 0 (n + 3) k := prof_nonneg _ _ _
  by_cases hJ : J = 1
  · have h1 := hb1 hJ
    rw [← muMul_eq_beta] at h1
    have h2 := prof_ge_abs (b := muMul c e m) (p := 0) (s := n + 3) (k := 2) (by omega) (by omega)
    have h3 := sumI_ge_termZ (f := prof (muMul c e m) 0 (n + 3)) (a := 2) (n := J) hnn 2
      (by omega) (by omega)
    omega
  · have h1 := hb2 (by omega)
    rw [← muMul_eq_beta, ← muMul_eq_beta] at h1
    have h2 := prof_ge_abs (b := muMul c e m) (p := 0) (s := n + 3) (k := J) (by omega) (by omega)
    have h2' := prof_ge_abs (b := muMul c e m) (p := 0) (s := n + 3) (k := J + 1) (by omega)
      (by omega)
    have h3 := sumI_ge_twoZ (f := prof (muMul c e m) 0 (n + 3)) (a := 2) (n := J) hnn J (J + 1)
      (by omega) (by omega) (by omega)
    omega

/-- right end not good, in terms of the reversed sequence `x` (x_i = ± m_{k−i}):
the window [n+2−J', n+1] carries at least c − 2d -/
theorem right_S {c e : Int} (hc0 : 0 < c) (hd : 0 ≤ 2 * c - e) (m : Int → Int) (n : Nat)
    (hn : 1 ≤ n) (x : Int → Int)
    (hxb : ∀ j, iabs (beta c e x j) = iabs (muMul c e m ((n : Int) + 3 - j)))
    (hx0 : x 0 = 1) (hx1 : x 1 = 2) (hxN : iabs (x (n + 1)) = 1) :
    ∃ J : Nat, 1 ≤ J ∧ J < n + 1 ∧ (∀ j : Nat, j ≤ J → x j = j + 1) ∧
      c - 2 * (2 * c - e) ≤ sumI (prof (muMul c e m) 0 (n + 3)) ((n : Int) + 2 - J) J := by
  have hxK : x ((n + 1 : Nat) : Int) ≠ ((n + 1 : Nat) : Int) + 1 := by
    rw [show ((n + 1 : Nat) : Int) = (n : Int) + 1 by push_cast; rfl]
    have := iabs_def (x (n + 1)); omega
  obtain ⟨J, hJ1, hJK, hrun, hb1, hb2⟩ := run_lemma hc0 hd x (n + 1) (by omega) hx0 hx1 hxK
  refine ⟨J, hJ1, hJK, hrun, ?_⟩
  have hnn : ∀ k, 0 ≤ prof (muMul c e m) 0 (n + 3) k := prof_nonneg _ _ _
  by_cases hJ : J = 1
  · have h1 := hb1 hJ
    rw [hxb] at h1
    have h2 := prof_ge_abs (b := muMul c e m) (p := 0) (s := n + 3) (k := (n : Int) + 3 - 2)
      (by omega) (by omega)
    have h3 := sumI_ge_termZ (f := prof (muMul c e m) 0 (n + 3)) (a := (n : Int) + 2 - J) (n := J)
      hnn ((n : Int) + 3 - 2) (by omega) (by omega)
    omega
  · have h1 := hb2 (by omega)
    rw [hxb, hxb] at h1
    have h2 := prof_ge_abs (b := muMul c e m) (p := 0) (s := n + 3) (k := (n : Int) + 3 - J)
      (by omega) (by omega)
    have h2' := prof_ge_abs (b := muMul c e m) (p := 0) (s := n + 3)
      (k := (n : Int) + 3 - (J + 1)) (by omega) (by omega)
    have h3 := sumI_ge_twoZ (f := prof (muMul c e m) 0 (n + 3)) (a := (n : Int) + 2 - J) (n := J)
      hnn ((n : Int) + 3 - (J + 1)) ((n : Int) + 3 - J) (by omega) (by omega) (by omega)
    omega

/-- case (B) with overlapping runs: then m_j = min(j, k−j) + 1 and Σ_{j=2}^{k} |b_j| ≥ 2c − 2d -/
theorem overlap_S {c e : Int} (hc0 : 0 < c) (hd : 0 ≤ 2 * c - e) (m : Int → Int)
    (n J J' : Nat) (hJ1 : 1 ≤ J) (hJ'1 : 1 ≤ J') (hJn : J < n + 1) (hJ'n : J' < n + 1)
    (hov : n + 1 ≤ J + J') (hl : ∀ j : Nat, j ≤ J → m j = j + 1)
    (hr : ∀ j : Nat, j ≤ J' → m ((n : Int) + 1 - j) = j + 1) :
    2 * c - 2 * (2 * c - e) ≤ sumI (prof (muMul c e m) 0 (n + 3)) 2 n := by
  -- the two runs meet in the middle
  have e1 : (n : Int) + 1 = 2 * J' := by
    have a := hl (n + 1 - J') (by omega)
    have b := hr J' (Nat.le_refl _)
    rw [show ((n + 1 - J' : Nat) : Int) = (n : Int) + 1 - J' by omega] at a
    rw [a] at b; omega
  have e2 : (n : Int) + 1 = 2 * J := by
    have a := hl J (Nat.le_refl _)
    have b := hr (n + 1 - J) (by omega)
    rw [show (n : Int) + 1 - ((n + 1 - J : Nat) : Int) = J by omega] at b
    rw [a] at b; omega
  have hnn : ∀ k, 0 ≤ prof (muMul c e m) 0 (n + 3) k := prof_nonneg _ _ _
  have mJ : m J = J + 1 := hl J (Nat.le_refl _)
  have mJm1 : m ((J : Int) - 1) = J := by
    have := hl (J - 1) (by omega)
    rw [show ((J - 1 : Nat) : Int) = (J : Int) - 1 by omega] at this; rw [this]; omega
  have mJp1 : m ((J : Int) + 1) = J := by
    have := hr (J - 1) (by omega)
    rw [show (n : Int) + 1 - ((J - 1 : Nat) : Int) = (J : Int) + 1 by omega] at this
    rw [this]; omega
  -- b_{J+1} = −2c + d (J+1)
  have bJ1 : muMul c e m ((J : Int) + 1) = c * (-2) + ((2 * c - e) * J + (2 * c - e)) := by
    rw [muMul_eq_beta]; unfold beta
    rw [show (J : Int) + 1 - 1 = J by omega, show (J : Int) + 1 - 2 = J - 1 by omega, mJp1, mJ,
      mJm1, show (J : Int) - 2 * (J + 1) + J = -2 by omega, Int.mul_add, Int.mul_one]
  have hbJ1 := prof_ge_abs (b := muMul c e m) (p := 0) (s := n + 3) (k := (J : Int) + 1)
    (by omega) (by omega)
  rw [bJ1] at hbJ1
  have := iabs_def (c * (-2) + ((2 * c - e) * J + (2 * c - e)))
  by_cases hJ : J = 1
  · -- k = 2
    subst hJ
    have h3 := sumI_ge_termZ (f := prof (muMul c e m) 0 (n + 3)) (a := 2) (n := n) hnn
      (((1 : Nat) : Int) + 1) (by omega) (by omega)
    have : (2 * c - e) * ((1 : Nat) : Int) = 2 * c - e := by simp
    omega
  · have mJm2 : m ((J : Int) - 2) = (J : Int) - 1 := by
      have := hl (J - 2) (by omega)
      rw [show ((J - 2 : Nat) : Int) = (J : Int) - 2 by omega] at this; rw [this]; omega
    have mJp2 : m ((J : Int) + 2) = (J : Int) - 1 := by
      have := hr (J - 2) (by omega)
      rw [show (n : Int) + 1 - ((J - 2 : Nat) : Int) = (J : Int) + 2 by omega] at this
      rw [this]; omega
    have bJ : muMul c e m J = (2 * c - e) * J := by
      rw [muMul_eq_beta]; unfold beta
      rw [mJ, mJm1, mJm2, show (J : Int) + 1 - 2 * J + (J - 1) = 0 by omega, Int.mul_zero,
        Int.zero_add]
    have bJ2 : muMul c e m ((J : Int) + 2) = (2 * c - e) * J := by
      rw [muMul_eq_beta]; unfold beta
      rw [show (J : Int) + 2 - 1 = J + 1 by omega, show (J : Int) + 2 - 2 = J by omega, mJp2,
        mJp1, mJ, show (J : Int) - 1 - 2 * J + (J + 1) = 0 by omega, Int.mul_zero, Int.zero_add]
    have hbJ := prof_ge_abs (b := muMul c e m) (p := 0) (s := n + 3) (k := (J : Int))
      (by omega) (by omega)
    have hbJ2 := prof_ge_abs (b := muMul c e m) (p := 0) (s := n + 3) (k := (J : Int) + 2)
      (by omega) (by omega)
    rw [bJ] at hbJ; rw [bJ2] at hbJ2
    have h4 : 0 ≤ (2 * c - e) * (J : Int) := Int.mul_nonneg hd (by omega)
    have := iabs_def ((2 * c - e) * (J : Int))
    have h3 := sumI_ge_threeZ (f := prof (muMul c e m) 0 (n + 3)) (a := 2) (n := n) hnn
      (J : Int) ((J : Int) + 1) ((J : Int) + 2) (by omega) (by omega) (by omega) (by omega)
    omega

end Dev
