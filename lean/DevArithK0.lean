/-
DevArithK0.lean  --  Mathlib-free (Lean core v4.13.0).  Imports DevArithEnds.
Lemma lem:arith of deviation_depth.tex, part 3: λ(c, e), window inclusions, the span of μ m,
and the case deg m = 0.
-/
import DevArithEnds

namespace Dev

/-- λ(c, e) -/
def lam (c e : Int) : Int :=
  if e < c then (if 2 * e ≤ 6 * (c - e) then 12 * c + 2 * e else 12 * c + 6 * (c - e))
  else 6 * c + 6 * e

theorem lam_spec (c e : Int) :
    (e < c ∧ 2 * e ≤ 6 * (c - e) ∧ lam c e = 12 * c + 2 * e) ∨
    (e < c ∧ 6 * (c - e) < 2 * e ∧ lam c e = 12 * c + 6 * (c - e)) ∨
    (c ≤ e ∧ lam c e = 6 * c + 6 * e) := by
  unfold lam
  by_cases h1 : e < c
  · by_cases h2 : 2 * e ≤ 6 * (c - e)
    · rw [if_pos h1, if_pos h2]; exact Or.inl ⟨h1, h2, rfl⟩
    · rw [if_pos h1, if_neg h2]; exact Or.inr (Or.inl ⟨h1, by omega, rfl⟩)
  · rw [if_neg h1]; exact Or.inr (Or.inr ⟨by omega, rfl⟩)

/-! ## windows -/

theorem sumI_window {f : Int → Int} (hnn : ∀ k, 0 ≤ f k) (a a' : Int) (n n' : Nat)
    (h1 : a ≤ a') (h2 : a' + n' ≤ a + n) : sumI f a' n' ≤ sumI f a n := by
  have e : n = (a' - a).toNat + n' + (n - (a' - a).toNat - n') := by omega
  rw [e, sumI_append, sumI_append]
  have h3 : 0 ≤ sumI f a (a' - a).toNat := sumI_nonneg (fun _ _ => hnn _)
  have h4 : 0 ≤ sumI f (a + (((a' - a).toNat + n' : Nat) : Int)) (n - (a' - a).toNat - n') :=
    sumI_nonneg (fun _ _ => hnn _)
  rw [show a + ((a' - a).toNat : Int) = a' by omega]; omega

theorem sumI_two_windows {f : Int → Int} (hnn : ∀ k, 0 ≤ f k) (a a1 a2 : Int) (n n1 n2 : Nat)
    (h1 : a ≤ a1) (h2 : a1 + n1 ≤ a2) (h3 : a2 + n2 ≤ a + n) :
    sumI f a1 n1 + sumI f a2 n2 ≤ sumI f a n := by
  have e : n = (a2 - a).toNat + (n - (a2 - a).toNat) := by omega
  rw [e, sumI_append]
  have := sumI_window hnn a a1 (a2 - a).toNat n1 h1 (by omega)
  have := sumI_window hnn (a + ((a2 - a).toNat : Int)) a2 (n - (a2 - a).toNat) n2 (by omega)
    (by omega)
  omega

/-! ## the span of μ m -/

theorem muMul_span {c e : Int} (hc : c ≠ 0) {m : Int → Int} {p0 : Int} {k : Nat}
    (hm : IsSpan m p0 k) : IsSpan (muMul c e m) p0 (k + 2) := by
  have hz : ∀ j : Int, (j < p0 ∨ p0 + k < j) → m j = 0 := fun j hj =>
    Classical.byContradiction fun h => by have := hm.2.2 j h; omega
  refine ⟨?_, ?_, ?_⟩
  · unfold muMul
    rw [hz (p0 - 1) (by omega), hz (p0 - 2) (by omega), Int.mul_zero, Int.mul_zero,
      Int.sub_zero, Int.add_zero]
    intro h; rcases Int.mul_eq_zero.mp h with h | h
    · exact hc h
    · exact hm.1 h
  · unfold muMul
    rw [hz (p0 + ((k + 2 : Nat) : Int)) (by omega), hz (p0 + ((k + 2 : Nat) : Int) - 1) (by omega),
      show p0 + ((k + 2 : Nat) : Int) - 2 = p0 + k by omega, Int.mul_zero, Int.mul_zero,
      Int.sub_zero, Int.zero_add]
    intro h; rcases Int.mul_eq_zero.mp h with h | h
    · exact hc h
    · exact hm.2.1 h
  · intro j hj
    refine Classical.byContradiction fun hout => hj ?_
    unfold muMul
    rw [hz j (by omega), hz (j - 1) (by omega), hz (j - 2) (by omega)]
    simp

/-! ## the case deg m = 0 -/

theorem core_k0 {c e : Int} (hc : 2 ≤ c) (he : 0 < e) (he2 : e < 2 * c)
    (m : Int → Int) (hm : IsSpan m 0 0) (hm0 : 0 < m 0) :
    lam c e ≤ PhiW (muMul c e m) 0 2 := by
  have hc0 : 0 < c := by omega
  have hz : ∀ j : Int, j ≠ 0 → m j = 0 := fun j hj =>
    Classical.byContradiction fun h => by have := hm.2.2 j h; omega
  have hdec : PhiW (muMul c e m) 0 2 = _ := dec0 (prof (muMul c e m) 0 2)
  have hb0 : muMul c e m 0 = c * m 0 := by
    unfold muMul; rw [hz (0 - 1) (by decide), hz (0 - 2) (by decide)]; simp
  have hb1 : muMul c e m 1 = -(e * m 0) := by
    unfold muMul; rw [hz 1 (by decide), show (1 : Int) - 1 = 0 by decide, hz (1 - 2) (by decide)]
    simp <;> omega
  have hb2 : muMul c e m 2 = c * m 0 := by
    unfold muMul; rw [hz 2 (by decide), hz (2 - 1) (by decide), show (2 : Int) - 2 = 0 by decide]
    simp
  have hcm : 0 < c * m 0 := Int.mul_pos hc0 hm0
  have hem : 0 < e * m 0 := Int.mul_pos he hm0
  have hP0 : prof (muMul c e m) 0 2 0 = c * m 0 := by
    rw [prof_eq_abs (by omega) (by omega) (by rw [hb0]; omega), hb0, iabs_of_nonneg (by omega)]
  have hP1 : prof (muMul c e m) 0 2 1 = e * m 0 := by
    rw [prof_eq_abs (by omega) (by omega) (by rw [hb1]; omega), hb1, iabs_neg,
      iabs_of_nonneg (by omega)]
  have hP2 : prof (muMul c e m) 0 2 2 = c * m 0 := by
    rw [prof_eq_abs (by omega) (by omega) (by rw [hb2]; omega), hb2, iabs_of_nonneg (by omega)]
  have hPm : prof (muMul c e m) 0 2 (-1) = 0 := prof_out (by omega)
  have hP3 : prof (muMul c e m) 0 2 3 = 0 := prof_out (by omega)
  rw [hdec, hP0, hP1, hP2, hPm, hP3]
  have := lam_spec c e
  by_cases h1 : m 0 = 1
  · rw [h1, Int.mul_one, Int.mul_one]
    have := iabs_def (e - c); have := iabs_def (c - e); have := iabs_def (c - 0)
    have := iabs_def (0 - c)
    omega
  · have : c * 2 ≤ c * m 0 := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    have := iabs_def (e * m 0 - c * m 0)
    have := iabs_def (c * m 0 - e * m 0)
    have := iabs_def (c * m 0 - 0)
    have := iabs_def (0 - c * m 0)
    omega

end Dev
