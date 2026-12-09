/-
DevArithBase.lean  --  Mathlib-free (Lean core v4.13.0).  Imports DevPhi.

Integer helper lemmas and the window decompositions of Φ used in DevArith (Lemma lem:arith of
deviation_depth.tex).
-/
import DevPhi

namespace Dev

theorem iabs_of_nonneg {x : Int} (h : 0 ≤ x) : iabs x = x := by have := iabs_def x; omega

theorem iabs_mul_of_pos {c : Int} (hc : 0 < c) (x : Int) : iabs (c * x) = c * iabs x := by
  rcases iabs_def x with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h2]; exact iabs_of_nonneg (Int.mul_nonneg (by omega) h1)
  · rw [h2, Int.mul_neg]
    have h3 : 0 < c * (-x) := Int.mul_pos hc (by omega)
    rw [Int.mul_neg] at h3
    have := iabs_def (c * x); omega

theorem c_le_iabs_mul {c y : Int} (hc : 0 < c) (hy : y ≠ 0) : c ≤ iabs (c * y) := by
  rw [iabs_mul_of_pos hc]
  have h1 : 1 ≤ iabs y := by have := iabs_def y; omega
  have := Int.mul_le_mul_of_nonneg_left h1 (by omega : 0 ≤ c)
  rw [Int.mul_one] at this; exact this

theorem mul_le_mul_left' {c x y : Int} (hc : 0 ≤ c) (h : x ≤ y) : c * x ≤ c * y :=
  Int.mul_le_mul_of_nonneg_left h hc

/-- where `c * y` lies, for an integer `y` -/
theorem mul_cases {c : Int} (hc : 0 < c) (y : Int) :
    (y ≤ 0 ∧ c * y ≤ 0) ∨ (y = 1 ∧ c * y = c) ∨ (y = 2 ∧ c * y = 2 * c) ∨ (3 ≤ y ∧ 3 * c ≤ c * y) := by
  by_cases h0 : y ≤ 0
  · left; refine ⟨h0, ?_⟩
    have := mul_le_mul_left' (Int.le_of_lt hc) h0; rw [Int.mul_zero] at this; exact this
  by_cases h1 : y = 1
  · right; left; subst h1; exact ⟨rfl, Int.mul_one c⟩
  by_cases h2 : y = 2
  · right; right; left; subst h2; exact ⟨rfl, Int.mul_comm c 2⟩
  right; right; right
  refine ⟨by omega, ?_⟩
  have := mul_le_mul_left' (Int.le_of_lt hc) (show (3 : Int) ≤ y by omega)
  rw [Int.mul_comm c 3] at this; exact this

/-! ## index-form term bounds -/

theorem sumI_ge_termZ {f : Int → Int} {a : Int} {n : Nat}
    (h : ∀ k, 0 ≤ f k) (j : Int) (h1 : a ≤ j) (h2 : j < a + n) : f j ≤ sumI f a n := by
  have := sumI_ge_term (f := f) (a := a) (n := n) (fun i _ => h _) (j - a).toNat (by omega)
  rwa [show a + ((j - a).toNat : Int) = j by omega] at this

theorem sumI_ge_twoZ {f : Int → Int} {a : Int} {n : Nat}
    (h : ∀ k, 0 ≤ f k) (j l : Int) (h1 : a ≤ j) (hjl : j < l) (h2 : l < a + n) :
    f j + f l ≤ sumI f a n := by
  have := sumI_ge_two (f := f) (a := a) (n := n) (fun i _ => h _) (j - a).toNat (l - a).toNat
    (by omega) (by omega)
  rwa [show a + ((j - a).toNat : Int) = j by omega, show a + ((l - a).toNat : Int) = l by omega]
    at this

theorem sumI_ge_threeZ {f : Int → Int} {a : Int} {n : Nat}
    (h : ∀ k, 0 ≤ f k) (j l r : Int) (h1 : a ≤ j) (hjl : j < l) (hlr : l < r) (h2 : r < a + n) :
    f j + f l + f r ≤ sumI f a n := by
  have := sumI_ge_three (f := f) (a := a) (n := n) (fun i _ => h _) (j - a).toNat (l - a).toNat
    (r - a).toNat (by omega) (by omega) (by omega)
  rwa [show a + ((j - a).toNat : Int) = j by omega, show a + ((l - a).toNat : Int) = l by omega,
    show a + ((r - a).toNat : Int) = r by omega] at this

/-! ## small sums -/

theorem sumI_two (f : Int → Int) (a : Int) : sumI f a 2 = f a + f (a + 1) := by
  show (0 + f (a + ((0 : Nat) : Int))) + f (a + ((1 : Nat) : Int)) = _
  simp

theorem sumI_three (f : Int → Int) (a : Int) : sumI f a 3 = f a + f (a + 1) + f (a + 2) := by
  show ((0 + f (a + ((0 : Nat) : Int))) + f (a + ((1 : Nat) : Int))) + f (a + ((2 : Nat) : Int)) = _
  simp

theorem tvI_two (f : Int → Int) (a : Int) :
    tvI f a 2 = iabs (f (a + 1) - f a) + iabs (f (a + 2) - f (a + 1)) := by
  unfold tvI; rw [sumI_two]
  rw [show a + 1 + 1 = a + 2 by omega]

/-- Φ-window decomposition, span of length 2 (`b = m₀ μ`) -/
theorem dec0 (f : Int → Int) :
    4 * sumI f 0 3 + tvI f (0 - 1) 4 =
      4 * (f 0 + f 1 + f 2) + iabs (f 0 - f (-1)) + iabs (f 1 - f 0) + iabs (f 2 - f 1) +
        iabs (f 3 - f 2) := by
  rw [sumI_three, show (4 : Nat) = 2 + 2 from rfl, tvI_append, tvI_two, tvI_two]
  have e1 : (0 : Int) - 1 + ((2 : Nat) : Int) = 1 := by decide
  rw [e1]
  simp only [show (0 : Int) - 1 + 1 = 0 by decide, show (0 : Int) - 1 + 2 = 1 by decide,
    show (1 : Int) + 1 = 2 by decide, show (1 : Int) + 2 = 3 by decide,
    show (0 : Int) - 1 = -1 by decide, show (0 : Int) + 1 = 1 by decide,
    show (0 : Int) + 2 = 2 by decide, show (-1 : Int) + 1 = 0 by decide,
    show (-1 : Int) + 2 = 1 by decide]
  omega

/-- Φ-window decomposition, span of length n + 3 -/
theorem decN (f : Int → Int) (n : Nat) :
    4 * sumI f 0 (n + 4) + tvI f (0 - 1) (n + 5) =
      4 * (f 0 + f 1 + sumI f 2 n + f (n + 2) + f (n + 3)) + iabs (f 0 - f (-1)) +
        iabs (f 1 - f 0) + tvI f 1 (n + 1) + iabs (f (n + 3) - f (n + 2)) +
        iabs (f (n + 4) - f (n + 3)) := by
  have hs : sumI f 0 (n + 4) = f 0 + f 1 + sumI f 2 n + f (n + 2) + f (n + 3) := by
    rw [show n + 4 = 2 + n + 2 by omega, sumI_append f 0 (2 + n) 2, sumI_append f 0 2 n,
      sumI_two, sumI_two]
    have e1 : (0 : Int) + ((2 : Nat) : Int) = 2 := by decide
    have e2 : (0 : Int) + (((2 + n) : Nat) : Int) = n + 2 := by push_cast; omega
    rw [e1, e2, show (0 : Int) + 1 = 1 by decide, show (n : Int) + 2 + 1 = n + 3 by omega]
    omega
  have ht : tvI f (0 - 1) (n + 5) = iabs (f 0 - f (-1)) + iabs (f 1 - f 0) + tvI f 1 (n + 1) +
      iabs (f (n + 3) - f (n + 2)) + iabs (f (n + 4) - f (n + 3)) := by
    rw [show n + 5 = 2 + (n + 1) + 2 by omega, tvI_append f (0 - 1) (2 + (n + 1)) 2,
      tvI_append f (0 - 1) 2 (n + 1), tvI_two, tvI_two]
    have e1 : (0 : Int) - 1 + ((2 : Nat) : Int) = 1 := by decide
    have e2 : (0 : Int) - 1 + (((2 + (n + 1)) : Nat) : Int) = n + 2 := by push_cast; omega
    rw [e1, e2, show (0 : Int) - 1 + 1 = 0 by decide, show (0 : Int) - 1 + 2 = 1 by decide,
      show (0 : Int) - 1 = -1 by decide, show (n : Int) + 2 + 1 = n + 3 by omega,
      show (n : Int) + 2 + 2 = n + 4 by omega]
    omega
  rw [hs, ht]; omega

end Dev
