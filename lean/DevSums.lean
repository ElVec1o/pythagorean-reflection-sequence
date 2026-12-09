/-
DevSums.lean  --  Mathlib-free (Lean core v4.13.0).  No imports.

Helpers for the Dev* files (deviation_depth.tex, "The exact deviation depth of every right
triangle"): absolute value on Int, finite sums over integer windows [a, a+n), and the total
variation of a function Int → Int on a window.
-/
namespace Dev

/-! ## absolute value and max(·,1) -/

def iabs (x : Int) : Int := if x < 0 then -x else x

theorem iabs_def (x : Int) : (0 ≤ x ∧ iabs x = x) ∨ (x < 0 ∧ iabs x = -x) := by
  unfold iabs; by_cases h : x < 0
  · right; simp [h]
  · left; simp [h]; omega

/-- max(x, 1) -/
def mx1 (x : Int) : Int := if x < 1 then 1 else x

theorem mx1_def (x : Int) : (1 ≤ x ∧ mx1 x = x) ∨ (x < 1 ∧ mx1 x = 1) := by
  unfold mx1; by_cases h : x < 1
  · right; simp [h]
  · left; simp [h]; omega

theorem iabs_neg (x : Int) : iabs (-x) = iabs x := by
  have := iabs_def x; have := iabs_def (-x); omega

theorem iabs_nonneg (x : Int) : 0 ≤ iabs x := by have := iabs_def x; omega

theorem iabs_mul_pm (s x : Int) (hs : s = 1 ∨ s = -1) : iabs (s * x) = iabs x := by
  rcases hs with h | h <;> subst h
  · simp
  · rw [show (-1 : Int) * x = -x by omega]; exact iabs_neg x

/-! ## sums over windows -/

/-- `sumI f a n = f a + f (a+1) + … + f (a+n-1)` -/
def sumI (f : Int → Int) (a : Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumI f a n + f (a + n)

theorem sumI_zero (f : Int → Int) (a : Int) : sumI f a 0 = 0 := rfl
theorem sumI_succ (f : Int → Int) (a : Int) (n : Nat) :
    sumI f a (n + 1) = sumI f a n + f (a + n) := rfl

theorem sumI_congr {f g : Int → Int} {a : Int} :
    ∀ {n : Nat}, (∀ i : Nat, i < n → f (a + i) = g (a + i)) → sumI f a n = sumI g a n
  | 0, _ => rfl
  | n + 1, h => by
    rw [sumI_succ, sumI_succ, sumI_congr (fun i hi => h i (by omega)), h n (by omega)]

theorem sumI_le {f g : Int → Int} {a : Int} :
    ∀ {n : Nat}, (∀ i : Nat, i < n → f (a + i) ≤ g (a + i)) → sumI f a n ≤ sumI g a n
  | 0, _ => Int.le_refl _
  | n + 1, h => by
    rw [sumI_succ, sumI_succ]
    have := sumI_le (f := f) (g := g) (a := a) (n := n) (fun i hi => h i (by omega))
    have := h n (by omega); omega

theorem sumI_const_zero (a : Int) : ∀ n, sumI (fun _ => (0:Int)) a n = 0
  | 0 => rfl
  | n + 1 => by rw [sumI_succ, sumI_const_zero a n]; rfl

theorem sumI_nonneg {f : Int → Int} {a : Int} {n : Nat}
    (h : ∀ i : Nat, i < n → 0 ≤ f (a + i)) : 0 ≤ sumI f a n := by
  have : sumI (fun _ => 0) a n ≤ sumI f a n := sumI_le h
  rw [sumI_const_zero] at this; exact this

theorem sumI_add (f g : Int → Int) (a : Int) :
    ∀ n, sumI (fun k => f k + g k) a n = sumI f a n + sumI g a n
  | 0 => rfl
  | n + 1 => by rw [sumI_succ, sumI_succ, sumI_succ, sumI_add f g a n]; omega

theorem sumI_sub (f g : Int → Int) (a : Int) :
    ∀ n, sumI (fun k => f k - g k) a n = sumI f a n - sumI g a n
  | 0 => rfl
  | n + 1 => by rw [sumI_succ, sumI_succ, sumI_succ, sumI_sub f g a n]; omega

theorem sumI_neg (f : Int → Int) (a : Int) :
    ∀ n, sumI (fun k => - f k) a n = - sumI f a n
  | 0 => rfl
  | n + 1 => by rw [sumI_succ, sumI_succ, sumI_neg f a n]; omega

theorem sumI_append (f : Int → Int) (a : Int) (n : Nat) :
    ∀ m, sumI f a (n + m) = sumI f a n + sumI f (a + n) m
  | 0 => by simp [sumI_zero]
  | m + 1 => by
    rw [show n + (m + 1) = (n + m) + 1 by omega, sumI_succ, sumI_append f a n m, sumI_succ]
    have : a + ((n + m : Nat) : Int) = a + (n : Int) + (m : Int) := by omega
    rw [this]; omega

theorem sumI_succ_left (f : Int → Int) (a : Int) (n : Nat) :
    sumI f a (n + 1) = f a + sumI f (a + 1) n := by
  rw [show n + 1 = 1 + n by omega, sumI_append]
  simp [sumI_succ, sumI_zero]

/-- reindexing by a shift -/
theorem sumI_shift (f : Int → Int) (a s : Int) :
    ∀ n, sumI (fun k => f (k + s)) a n = sumI f (a + s) n
  | 0 => rfl
  | n + 1 => by
    rw [sumI_succ, sumI_succ, sumI_shift f a s n]
    show _ + f (a + n + s) = _
    rw [show a + (n : Int) + s = a + s + n by omega]

/-- reflecting a window -/
theorem sumI_rev (f g : Int → Int) :
    ∀ (n : Nat) (a b : Int), (∀ i : Nat, i < n → g (b + i) = f (a + ((n : Int) - 1 - i))) →
      sumI g b n = sumI f a n
  | 0, _, _, _ => rfl
  | n + 1, a, b, h => by
    rw [sumI_succ, sumI_succ_left]
    have h1 : sumI g b n = sumI f (a + 1) n := by
      apply sumI_rev f g n (a + 1) b
      intro i hi
      rw [h i (by omega)]
      congr 1; push_cast; omega
    rw [h1, h n (by omega)]
    have : a + (((n + 1 : Nat) : Int) - 1 - (n : Int)) = a := by push_cast; omega
    rw [this]; omega

theorem sumI_ge_term {f : Int → Int} {a : Int} {n : Nat}
    (h : ∀ i : Nat, i < n → 0 ≤ f (a + i)) (j : Nat) (hj : j < n) : f (a + j) ≤ sumI f a n := by
  have e : n = j + (1 + (n - j - 1)) := by omega
  rw [e, sumI_append, sumI_append]
  have h1 : 0 ≤ sumI f a j := sumI_nonneg (fun i hi => h i (by omega))
  have h2 : 0 ≤ sumI f (a + (j : Int) + ((1 : Nat) : Int)) (n - j - 1) :=
    sumI_nonneg (fun i hi => by
      have := h (j + 1 + i) (by omega)
      rw [show a + (j : Int) + ((1 : Nat) : Int) + (i : Int) = a + ((j + 1 + i : Nat) : Int) by
        push_cast; omega]; exact this)
  have h3 : sumI f (a + j) 1 = f (a + j) := by simp [sumI_succ, sumI_zero]
  rw [h3]; omega

/-- two terms of a nonnegative sum -/
theorem sumI_ge_two {f : Int → Int} {a : Int} {n : Nat}
    (h : ∀ i : Nat, i < n → 0 ≤ f (a + i)) (j l : Nat) (hjl : j < l) (hl : l < n) :
    f (a + j) + f (a + l) ≤ sumI f a n := by
  have e : n = (j + 1) + (n - j - 1) := by omega
  rw [e, sumI_append]
  have h1 : f (a + j) ≤ sumI f a (j + 1) :=
    sumI_ge_term (fun i hi => h i (by omega)) j (by omega)
  have h2 : f (a + ((j + 1 : Nat) : Int) + ((l - j - 1 : Nat) : Int)) ≤
      sumI f (a + ((j + 1 : Nat) : Int)) (n - j - 1) :=
    sumI_ge_term (fun i hi => by
      have := h (j + 1 + i) (by omega)
      rw [show a + ((j + 1 : Nat) : Int) + (i : Int) = a + ((j + 1 + i : Nat) : Int) by
        push_cast; omega]; exact this) (l - j - 1) (by omega)
  have : a + ((j + 1 : Nat) : Int) + ((l - j - 1 : Nat) : Int) = a + l := by
    have : j + 1 + (l - j - 1) = l := by omega
    push_cast; omega
  rw [this] at h2; omega

/-- three terms of a nonnegative sum -/
theorem sumI_ge_three {f : Int → Int} {a : Int} {n : Nat}
    (h : ∀ i : Nat, i < n → 0 ≤ f (a + i)) (j l r : Nat) (hjl : j < l) (hlr : l < r)
    (hr : r < n) : f (a + j) + f (a + l) + f (a + r) ≤ sumI f a n := by
  have e : n = (j + 1) + (n - j - 1) := by omega
  rw [e, sumI_append]
  have h1 : f (a + j) ≤ sumI f a (j + 1) :=
    sumI_ge_term (fun i hi => h i (by omega)) j (by omega)
  have h2 := sumI_ge_two (f := f) (a := a + ((j + 1 : Nat) : Int)) (n := n - j - 1)
    (fun i hi => by
      have := h (j + 1 + i) (by omega)
      rw [show a + ((j + 1 : Nat) : Int) + (i : Int) = a + ((j + 1 + i : Nat) : Int) by
        push_cast; omega]; exact this) (l - j - 1) (r - j - 1) (by omega) (by omega)
  have e1 : a + ((j + 1 : Nat) : Int) + ((l - j - 1 : Nat) : Int) = a + l := by
    have : j + 1 + (l - j - 1) = l := by omega
    push_cast; omega
  have e2 : a + ((j + 1 : Nat) : Int) + ((r - j - 1 : Nat) : Int) = a + r := by
    have : j + 1 + (r - j - 1) = r := by omega
    push_cast; omega
  rw [e1, e2] at h2; omega

/-- a sum of a function that is a single spike -/
theorem sumI_single (k0 v : Int) (a : Int) :
    ∀ n : Nat, sumI (fun k => if k = k0 then v else 0) a n =
      if a ≤ k0 ∧ k0 < a + n then v else 0
  | 0 => by rw [sumI_zero, if_neg (by omega)]
  | n + 1 => by
    rw [sumI_succ, sumI_single k0 v a n]
    show _ + (if a + (n : Int) = k0 then v else 0) = _
    by_cases h2 : a + (n : Int) = k0
    · rw [if_pos h2, if_neg (by omega), if_pos (by omega)]; omega
    · rw [if_neg h2]
      by_cases h1 : a ≤ k0 ∧ k0 < a + n
      · rw [if_pos h1, if_pos (by omega)]; omega
      · rw [if_neg h1, if_neg (by omega)]; omega

/-- constant multiple -/
theorem sumI_mul (c : Int) (f : Int → Int) (a : Int) :
    ∀ n, sumI (fun k => c * f k) a n = c * sumI f a n
  | 0 => by simp [sumI_zero]
  | n + 1 => by rw [sumI_succ, sumI_succ, sumI_mul c f a n, Int.mul_add]

/-! ## total variation on a window -/

/-- `tvI f a n = Σ_{a ≤ k < a+n} |f (k+1) - f k|` -/
def tvI (f : Int → Int) (a : Int) (n : Nat) : Int := sumI (fun k => iabs (f (k + 1) - f k)) a n

theorem tvI_nonneg (f : Int → Int) (a : Int) (n : Nat) : 0 ≤ tvI f a n :=
  sumI_nonneg (fun i _ => iabs_nonneg _)

/-- the total variation dominates the difference of the end values -/
theorem tvI_ge_ends (f : Int → Int) (a : Int) :
    ∀ n : Nat, iabs (f (a + n) - f a) ≤ tvI f a n
  | 0 => by simp [tvI, sumI_zero]; have := iabs_def 0; omega
  | n + 1 => by
    unfold tvI; rw [sumI_succ]
    have ih := tvI_ge_ends f a n
    unfold tvI at ih
    have e : a + ((n + 1 : Nat) : Int) = a + n + 1 := by push_cast; omega
    rw [e]
    have := iabs_def (f (a + n + 1) - f a)
    have := iabs_def (f (a + n) - f a)
    have := iabs_def (f (a + n + 1) - f (a + n))
    omega

theorem tvI_append (f : Int → Int) (a : Int) (n m : Nat) :
    tvI f a (n + m) = tvI f a n + tvI f (a + n) m := by
  unfold tvI; rw [sumI_append]

theorem tvI_succ_left (f : Int → Int) (a : Int) (n : Nat) :
    tvI f a (n + 1) = iabs (f (a + 1) - f a) + tvI f (a + 1) n := by
  unfold tvI; rw [sumI_succ_left]

theorem tvI_succ (f : Int → Int) (a : Int) (n : Nat) :
    tvI f a (n + 1) = tvI f a n + iabs (f (a + n + 1) - f (a + n)) := by
  unfold tvI; rw [sumI_succ]

theorem tvI_congr {f g : Int → Int} {a : Int} {n : Nat}
    (h : ∀ i : Nat, i ≤ n → f (a + i) = g (a + i)) : tvI f a n = tvI g a n := by
  unfold tvI
  apply sumI_congr
  intro i hi
  have h1 := h i (by omega)
  have h2 := h (i + 1) (by omega)
  rw [show a + ((i + 1 : Nat) : Int) = a + i + 1 by push_cast; omega] at h2
  rw [h1, h2]

/-- sub-additivity of the total variation -/
theorem tvI_add_le (f g : Int → Int) (a : Int) (n : Nat) :
    tvI (fun k => f k + g k) a n ≤ tvI f a n + tvI g a n := by
  unfold tvI
  rw [← sumI_add]
  apply sumI_le
  intro i _
  have := iabs_def (f (a + i + 1) + g (a + i + 1) - (f (a + i) + g (a + i)))
  have := iabs_def (f (a + i + 1) - f (a + i))
  have := iabs_def (g (a + i + 1) - g (a + i))
  show iabs (f (a + i + 1) + g (a + i + 1) - (f (a + i) + g (a + i))) ≤
    iabs (f (a + i + 1) - f (a + i)) + iabs (g (a + i + 1) - g (a + i))
  omega

end Dev
