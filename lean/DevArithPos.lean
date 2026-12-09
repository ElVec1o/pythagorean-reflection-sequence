/-
DevArithPos.lean  --  Mathlib-free (Lean core v4.13.0).  Imports DevArithK0.
Lemma lem:arith of deviation_depth.tex, part 4: deg m ≥ 1, the decomposition (basic), the case
U + V ≥ 3, the end values, and the reversed sequence for the right end.
-/
import DevArithK0

namespace Dev

/-! ## the case deg m = n + 1 ≥ 1 -/

/-- the window decomposition of Φ(μ m) for deg m = n + 1, with the end values inserted -/
theorem pos_facts {c e : Int} {m : Int → Int} {n : Nat} (hc0 : 0 < c)
    (hm : IsSpan m 0 (n + 1)) (hm0 : 0 < m 0) :
    PhiW (muMul c e m) 0 (n + 3) =
      4 * (c * m 0 + prof (muMul c e m) 0 (n + 3) 1 + sumI (prof (muMul c e m) 0 (n + 3)) 2 n +
        prof (muMul c e m) 0 (n + 3) ((n : Int) + 2) + c * iabs (m ((n : Int) + 1))) +
      c * m 0 + iabs (prof (muMul c e m) 0 (n + 3) 1 - c * m 0) +
      tvI (prof (muMul c e m) 0 (n + 3)) 1 (n + 1) +
      iabs (c * iabs (m ((n : Int) + 1)) - prof (muMul c e m) 0 (n + 3) ((n : Int) + 2)) +
      c * iabs (m ((n : Int) + 1)) ∧
    iabs (prof (muMul c e m) 0 (n + 3) ((n : Int) + 2) - prof (muMul c e m) 0 (n + 3) 1) ≤
      tvI (prof (muMul c e m) 0 (n + 3)) 1 (n + 1) ∧
    0 ≤ sumI (prof (muMul c e m) 0 (n + 3)) 2 n ∧
    1 ≤ prof (muMul c e m) 0 (n + 3) 1 ∧ 1 ≤ prof (muMul c e m) 0 (n + 3) ((n : Int) + 2) ∧
    prof (muMul c e m) 0 (n + 3) 1 = mx1 (iabs (c * m 1 - e * m 0)) ∧
    prof (muMul c e m) 0 (n + 3) ((n : Int) + 2) =
      mx1 (iabs (c * m n - e * m ((n : Int) + 1))) := by
  have hz : ∀ j : Int, (j < 0 ∨ (n : Int) + 1 < j) → m j = 0 := fun j hj =>
    Classical.byContradiction fun h => by have := hm.2.2 j h; omega
  have hmN : m ((n : Int) + 1) ≠ 0 := by
    have := hm.2.1; rwa [show (0 : Int) + ((n + 1 : Nat) : Int) = n + 1 by omega] at this
  have hnn : ∀ k, 0 ≤ prof (muMul c e m) 0 (n + 3) k := prof_nonneg _ _ _
  have hdec : PhiW (muMul c e m) 0 (n + 3) = _ := decN (prof (muMul c e m) 0 (n + 3)) n
  have hPm1 : prof (muMul c e m) 0 (n + 3) (-1) = 0 := prof_out (by omega)
  have hPn4 : prof (muMul c e m) 0 (n + 3) ((n : Int) + 4) = 0 := prof_out (by omega)
  have hT := tvI_ge_ends (prof (muMul c e m) 0 (n + 3)) 1 (n + 1)
  rw [show (1 : Int) + ((n + 1 : Nat) : Int) = n + 2 by omega] at hT
  have hS0 : 0 ≤ sumI (prof (muMul c e m) 0 (n + 3)) 2 n := sumI_nonneg (fun _ _ => hnn _)
  have hb0 : muMul c e m 0 = c * m 0 := by
    unfold muMul; rw [hz (0 - 1) (by omega), hz (0 - 2) (by omega)]; simp
  have hcm : 0 < c * m 0 := Int.mul_pos hc0 hm0
  have hP0 : prof (muMul c e m) 0 (n + 3) 0 = c * m 0 := by
    rw [prof_eq_abs (by omega) (by omega) (by rw [hb0]; omega), hb0, iabs_of_nonneg (by omega)]
  have hbN : muMul c e m ((n : Int) + 3) = c * m ((n : Int) + 1) := by
    unfold muMul
    rw [hz ((n : Int) + 3) (by omega), show (n : Int) + 3 - 1 = n + 2 by omega,
      hz ((n : Int) + 2) (by omega), show (n : Int) + 3 - 2 = n + 1 by omega]
    simp
  have hV : 1 ≤ iabs (m ((n : Int) + 1)) := by have := iabs_def (m ((n : Int) + 1)); omega
  have hcV : c ≤ c * iabs (m ((n : Int) + 1)) := by
    have := Int.mul_le_mul_of_nonneg_left hV (by omega : 0 ≤ c); rwa [Int.mul_one] at this
  have hPN : prof (muMul c e m) 0 (n + 3) ((n : Int) + 3) = c * iabs (m ((n : Int) + 1)) := by
    rw [prof_in (by omega) (by omega), hbN, iabs_mul_of_pos hc0]
    have := mx1_def (c * iabs (m ((n : Int) + 1))); omega
  have hb1 : muMul c e m 1 = c * m 1 - e * m 0 := by
    unfold muMul
    rw [show (1 : Int) - 1 = 0 by decide, show (1 : Int) - 2 = -1 by decide, hz (-1) (by omega)]
    simp
  have hbN1 : muMul c e m ((n : Int) + 2) = c * m n - e * m ((n : Int) + 1) := by
    unfold muMul
    rw [hz ((n : Int) + 2) (by omega), show (n : Int) + 2 - 1 = n + 1 by omega,
      show (n : Int) + 2 - 2 = n by omega]
    simp <;> omega
  have hP1 := prof_ge_one (b := muMul c e m) (p := 0) (s := n + 3) (k := 1) (by omega) (by omega)
  have hP2 := prof_ge_one (b := muMul c e m) (p := 0) (s := n + 3) (k := (n : Int) + 2) (by omega)
    (by omega)
  refine ⟨?_, hT, hS0, hP1, hP2, by rw [prof_in (by omega) (by omega), hb1],
    by rw [prof_in (by omega) (by omega), hbN1]⟩
  rw [hdec, hP0, hPN, hPm1, hPn4, show c * m 0 - 0 = c * m 0 by omega,
    iabs_of_nonneg (show (0 : Int) ≤ c * m 0 by omega),
    show 0 - c * iabs (m ((n : Int) + 1)) = -(c * iabs (m ((n : Int) + 1))) by omega, iabs_neg,
    iabs_of_nonneg (show (0 : Int) ≤ c * iabs (m ((n : Int) + 1)) by omega)]

/-- U + V ≥ 3 -/
theorem pos_big {c e : Int} (hc : 2 ≤ c) (he : 0 < e) (he2 : e < 2 * c)
    {m : Int → Int} {n : Nat} (hm : IsSpan m 0 (n + 1)) (hm0 : 0 < m 0)
    (hUV : ¬ (m 0 = 1 ∧ iabs (m ((n : Int) + 1)) = 1)) :
    lam c e ≤ PhiW (muMul c e m) 0 (n + 3) := by
  have hc0 : 0 < c := by omega
  obtain ⟨hΦ, hT, hS0, h1, h2, -, -⟩ := pos_facts (e := e) hc0 hm hm0
  have hV : 1 ≤ iabs (m ((n : Int) + 1)) := by
    have := hm.2.1; rw [show (0 : Int) + ((n + 1 : Nat) : Int) = n + 1 by omega] at this
    have := iabs_def (m ((n : Int) + 1)); omega
  have hcU : c ≤ c * m 0 := by
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ m 0 by omega) (by omega : 0 ≤ c)
    rwa [Int.mul_one] at this
  have hcV : c ≤ c * iabs (m ((n : Int) + 1)) := by
    have := Int.mul_le_mul_of_nonneg_left hV (by omega : 0 ≤ c); rwa [Int.mul_one] at this
  have h3 : 3 * c ≤ c * m 0 + c * iabs (m ((n : Int) + 1)) := by
    by_cases hU : m 0 = 1
    · have hV2 : 2 ≤ iabs (m ((n : Int) + 1)) := by omega
      have := Int.mul_le_mul_of_nonneg_left hV2 (by omega : 0 ≤ c)
      rw [Int.mul_comm c 2] at this; omega
    · have hU2 : 2 ≤ m 0 := by omega
      have := Int.mul_le_mul_of_nonneg_left hU2 (by omega : 0 ≤ c)
      rw [Int.mul_comm c 2] at this; omega
  have := lam_spec c e
  have := tvI_nonneg (prof (muMul c e m) 0 (n + 3)) 1 (n + 1)
  have := iabs_def (prof (muMul c e m) 0 (n + 3) 1 - c * m 0)
  have := iabs_def (c * iabs (m ((n : Int) + 1)) - prof (muMul c e m) 0 (n + 3) ((n : Int) + 2))
  omega

/-- the value at the end of a span: |c z − e| (as it enters b̃) -/
theorem endpt {c e : Int} (hc0 : 0 < c) (he : 0 < e) (he2 : e < 2 * c) (z : Int) :
    (e < c → (e ≤ mx1 (iabs (c * z - e)) ∨ c - e ≤ mx1 (iabs (c * z - e)))) ∧
    (c < e → (z = 2 ∧ mx1 (iabs (c * z - e)) = 2 * c - e) ∨
      (z ≠ 2 ∧ e - c ≤ mx1 (iabs (c * z - e)))) := by
  have := mul_cases hc0 z; have := iabs_def (c * z - e); have := mx1_def (iabs (c * z - e))
  exact ⟨fun h => by omega, fun h => by omega⟩

/-- the right end, read through the reversed sequence x_i = ± m_{n+1−i} -/
theorem right_end {c e : Int} {m : Int → Int} {n : Nat} (hU : m 0 = 1)
    (hV1 : iabs (m ((n : Int) + 1)) = 1) :
    ∃ y : Int, ∃ x : Int → Int,
      mx1 (iabs (c * m n - e * m ((n : Int) + 1))) = mx1 (iabs (c * y - e)) ∧
      x 0 = 1 ∧ x 1 = y ∧ iabs (x ((n : Int) + 1)) = 1 ∧
      (∀ j, iabs (beta c e x j) = iabs (muMul c e m ((n : Int) + 3 - j))) ∧
      ((∀ j, x j = m ((n : Int) + 1 - j)) ∨ (∀ j, x j = - m ((n : Int) + 1 - j))) := by
  have := iabs_def (m ((n : Int) + 1))
  by_cases hs : m ((n : Int) + 1) = 1
  · refine ⟨m n, fun i => m ((n : Int) + 1 - i), ?_, ?_, ?_, ?_, ?_, Or.inl fun _ => rfl⟩
    · rw [hs, Int.mul_one]
    · show m ((n : Int) + 1 - 0) = 1; rw [show (n : Int) + 1 - 0 = n + 1 by omega, hs]
    · show m ((n : Int) + 1 - 1) = m n; rw [show (n : Int) + 1 - 1 = n by omega]
    · show iabs (m ((n : Int) + 1 - ((n : Int) + 1))) = 1
      rw [show (n : Int) + 1 - ((n : Int) + 1) = 0 by omega, hU]; decide
    · intro j; rw [beta_rev, ← muMul_eq_beta, show (n : Int) + 1 + 2 - j = n + 3 - j by omega]
  · have hs' : m ((n : Int) + 1) = -1 := by omega
    refine ⟨-m n, fun i => - m ((n : Int) + 1 - i), ?_, ?_, ?_, ?_, ?_, Or.inr fun _ => rfl⟩
    · rw [hs', Int.mul_neg, Int.mul_neg, Int.mul_one,
        show c * m n - -e = -(-(c * m n) - e) by omega, iabs_neg]
    · show -m ((n : Int) + 1 - 0) = 1; rw [show (n : Int) + 1 - 0 = n + 1 by omega, hs']; rfl
    · show -m ((n : Int) + 1 - 1) = -m n; rw [show (n : Int) + 1 - 1 = n by omega]
    · show iabs (-m ((n : Int) + 1 - ((n : Int) + 1))) = 1
      rw [show (n : Int) + 1 - ((n : Int) + 1) = 0 by omega, hU]; decide
    · intro j
      rw [beta_neg (c := c) (e := e) (fun i => m ((n : Int) + 1 - i)) j, iabs_neg, beta_rev,
        ← muMul_eq_beta, show (n : Int) + 1 + 2 - j = n + 3 - j by omega]

end Dev
