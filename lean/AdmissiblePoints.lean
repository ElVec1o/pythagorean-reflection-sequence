/-!
# Admissible points for the path (embedding theorem, "admissible points" lemma)

`D x 0 = D x 1 = 1`, `D x (k+2) = D x (k+1) - x (k+1) * D x k`; `D x (n+1)` is the determinant
attached to `x = (x_1, …, x_n)`.  We check, for every `n ≥ 3` in each residue class mod 3, that
the stated integer point with all `x_i ≥ 1` kills `D x (n+1)`, and that for `n = 2` no point with
`x_1, x_2 ≥ 1` does.  Nothing else from the paper is formalised here.  No Mathlib.
-/
namespace Admissible

def D (x : Nat → Int) : Nat → Int
  | 0 => 1
  | 1 => 1
  | k+2 => D x (k+1) - x (k+1) * D x k

theorem D_step (x : Nat → Int) (k : Nat) : D x (k+2) = D x (k+1) - x (k+1) * D x k := rfl

/-- `D x j` only involves `x i` with `i < j`. -/
theorem D_congr (x y : Nat → Int) (k : Nat) (h : ∀ i, i < k → x i = y i) :
    ∀ j, j ≤ k → D x j = D y j
  | 0, _ => rfl
  | 1, _ => rfl
  | j+2, hj => by
    rw [D_step, D_step, D_congr x y k h (j+1) (by omega), D_congr x y k h j (by omega),
      h (j+1) (by omega)]

/-- Where `x = 1` the recursion has period six. -/
theorem period (x : Nat → Int) (s : Nat) (h : ∀ i, s < i → x i = 1) (k : Nat) (hk : s ≤ k) :
    D x (k+6) = D x k := by
  have e : ∀ j, s ≤ j → D x (j+2) = D x (j+1) - D x j := by
    intro j hj
    rw [D_step, h (j+1) (by omega), Int.one_mul]
  have a := e k hk
  have b := e (k+1) (by omega)
  have c := e (k+2) (by omega)
  have d := e (k+3) (by omega)
  have f := e (k+4) (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at a b c d f ⊢
  omega

theorem periodN (x : Nat → Int) (s : Nat) (h : ∀ i, s < i → x i = 1) (k : Nat) (hk : s ≤ k) :
    ∀ m, D x (k + 6*m) = D x k := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    have : k + 6*(m+1) = (k + 6*m) + 6 := by omega
    rw [this, period x s h _ (by omega), ih]

/-- Setting the last coordinate `x_n = v`. -/
def last (y : Nat → Int) (n : Nat) (v : Int) : Nat → Int := fun i => if i = n then v else y i

theorem D_last (y : Nat → Int) (m : Nat) (v : Int) :
    D (last y (m+1) v) (m+2) = D y (m+1) - v * D y m := by
  have h : ∀ i, i < m+1 → last y (m+1) v i = y i := by
    intro i hi; simp [last, show i ≠ m+1 by omega]
  rw [D_step, D_congr _ y (m+1) h m (by omega), D_congr _ y (m+1) h (m+1) (by omega)]
  simp [last]

def y1 : Nat → Int := fun _ => 1
def y0 : Nat → Int := fun i => if i = 1 then 2 else 1
def y2 : Nat → Int := fun i => if i = 1 then 2 else if i = 3 then 3 else 1

theorem h1 : ∀ i, 0 < i → y1 i = 1 := fun _ _ => rfl
theorem h0 : ∀ i, 1 < i → y0 i = 1 := fun i hi => by simp [y0, show i ≠ 1 by omega]
theorem h2 : ∀ i, 3 < i → y2 i = 1 := fun i hi => by
  simp [y2, show i ≠ 1 by omega, show i ≠ 3 by omega]

/-- `n = 3m+1`: the all-ones point. -/
theorem class1 (m : Nat) : D y1 (3*m+2) = 0 := by
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · have e : 3*m+2 = 2 + 6*(m/2) := by omega
    rw [e, periodN y1 0 h1 2 (by omega)]; decide
  · have e : 3*m+2 = 5 + 6*(m/2) := by omega
    rw [e, periodN y1 0 h1 5 (by omega)]; decide

/-- `n = 3m+3`: `x = (2,1,…,1,2)`. -/
theorem class0 (m : Nat) : D (last y0 (3*m+3) 2) (3*m+4) = 0 := by
  have e := D_last y0 (3*m+2) 2
  simp only [Nat.add_assoc, Nat.reduceAdd] at e ⊢
  rw [e]
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · have a : 3*m+3 = 3 + 6*(m/2) := by omega
    have b : 3*m+2 = 2 + 6*(m/2) := by omega
    rw [a, b, periodN y0 1 h0 3 (by omega), periodN y0 1 h0 2 (by omega)]; decide
  · have a : 3*m+3 = 6 + 6*(m/2) := by omega
    have b : 3*m+2 = 5 + 6*(m/2) := by omega
    rw [a, b, periodN y0 1 h0 6 (by omega), periodN y0 1 h0 5 (by omega)]; decide

/-- `n = 3m+5`: `x = (2,1,3,1,…,1,3)`. -/
theorem class2 (m : Nat) : D (last y2 (3*m+5) 3) (3*m+6) = 0 := by
  have e := D_last y2 (3*m+4) 3
  simp only [Nat.add_assoc, Nat.reduceAdd] at e ⊢
  rw [e]
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · have a : 3*m+5 = 5 + 6*(m/2) := by omega
    have b : 3*m+4 = 4 + 6*(m/2) := by omega
    rw [a, b, periodN y2 3 h2 5 (by omega), periodN y2 3 h2 4 (by omega)]; decide
  · have a : 3*m+5 = 8 + 6*(m/2) := by omega
    have b : 3*m+4 = 7 + 6*(m/2) := by omega
    rw [a, b, periodN y2 3 h2 8 (by omega), periodN y2 3 h2 7 (by omega)]; decide

theorem none_for_two (x : Nat → Int) (a : 1 ≤ x 1) (b : 1 ≤ x 2) : D x 3 < 0 := by
  have e : D x 3 = (1 - x 1 * 1) - x 2 * 1 := rfl
  rw [e]
  omega

end Admissible

#print axioms Admissible.class0
#print axioms Admissible.class1
#print axioms Admissible.class2
#print axioms Admissible.none_for_two
