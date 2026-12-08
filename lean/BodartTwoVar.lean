/-
  BodartTwoVar.lean  (standalone, no Mathlib, no sorry, no native_decide)

  Combinatorial core of the two-variable converse for Bodart's groups G_I
  (arXiv:2507.13203v2, Question 3.5): the coefficient of y^2 in the
  letter-refined rigid series R_I(u,y) reads off the indicator chi of I.

  Model (Definition "rigid" of lamplighter_q35.tex).  chi : Int -> Bool is the
  indicator of I, evaluated only at positive differences.  A lamplighter element
  is (A,p), A a list of distinct integers, p an integer.  With
  lambda = min(0,p), rho = max(0,p):
    (1) c_L(i) even for every i in A with i <= lambda,
    (2) c_R(i) even for every i in A with i >= rho,
    (3) if p = 0 then e(A) even,
  where c_L(i) = #{j in A : j < i, chi(i-j)}, c_R(i) = #{j in A : j > i, chi(j-i)},
  e(A) = #{(i,j) in A^2 : i < j, chi(j-i)}.

  Checked here:
  * `two_rigid_iff` (all chi, all i < j, all p): (A,p) with A = {i,j} is NOT
    rigid iff chi(j-i) and (j <= min(0,p) or i >= max(0,p) or p = 0).
  * `count_check`: for I = {d} (chi = indicator of d), 1 <= d <= 4 and every
    t-length n <= 12, the number of non-rigid (A,p) with A = {i, i+d} and
    t-length 2(R'-L') - |p| = n equals the coefficient of u^n in
      u^(2d) (2/(1-u^2) + d - 1) + 4 u^(2d+1) / ((1-u)(1-u^2)),
    i.e. [n >= 2d, n even] (2 + (d-1)[n = 2d]) + [n > 2d] 4(floor((n-2d-1)/2) + 1).
    (Kernel `decide`, finite range.)
  Not checked: the generating-function algebra, the decomposition of R_I(u,y),
  or the theorem that the refined growth series is rational iff I is
  eventually periodic.
-/

namespace BodartTwoVar

def cnt (q : Int → Bool) : List Int → Nat
  | [] => 0
  | x :: xs => (if q x then 1 else 0) + cnt q xs

def cL (chi : Int → Bool) (A : List Int) (i : Int) : Nat :=
  cnt (fun j => decide (j < i) && chi (i - j)) A

def cR (chi : Int → Bool) (A : List Int) (i : Int) : Nat :=
  cnt (fun j => decide (i < j) && chi (j - i)) A

def sumN (f : Int → Nat) : List Int → Nat
  | [] => 0
  | x :: xs => f x + sumN f xs

def e (chi : Int → Bool) (A : List Int) : Nat := sumN (fun i => cR chi A i) A

/-- Rigidity of (A,p); `i ≤ min 0 p` is written `i ≤ 0 ∧ i ≤ p`, `i ≥ max 0 p`
    is written `0 ≤ i ∧ p ≤ i`. -/
def Rigid (chi : Int → Bool) (A : List Int) (p : Int) : Prop :=
  (∀ i ∈ A, i ≤ 0 → i ≤ p → cL chi A i % 2 = 0) ∧
  (∀ i ∈ A, 0 ≤ i → p ≤ i → cR chi A i % 2 = 0) ∧
  (p = 0 → e chi A % 2 = 0)

instance (chi : Int → Bool) (A : List Int) (p : Int) : Decidable (Rigid chi A p) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem cL_i (chi : Int → Bool) {i j : Int} (h : i < j) : cL chi [i, j] i = 0 := by
  have h1 : ¬ (i < i) := Int.lt_irrefl i
  have h2 : ¬ (j < i) := fun h' => Int.lt_irrefl i (Int.lt_trans h h')
  simp [cL, cnt, h1, h2]

theorem cL_j (chi : Int → Bool) {i j : Int} (h : i < j) :
    cL chi [i, j] j = if chi (j - i) then 1 else 0 := by
  have h2 : ¬ (j < j) := Int.lt_irrefl j
  simp [cL, cnt, h, h2]

theorem cR_i (chi : Int → Bool) {i j : Int} (h : i < j) :
    cR chi [i, j] i = if chi (j - i) then 1 else 0 := by
  have h1 : ¬ (i < i) := Int.lt_irrefl i
  simp [cR, cnt, h, h1]

theorem cR_j (chi : Int → Bool) {i j : Int} (h : i < j) : cR chi [i, j] j = 0 := by
  have h1 : ¬ (j < i) := fun h' => Int.lt_irrefl i (Int.lt_trans h h')
  have h2 : ¬ (j < j) := Int.lt_irrefl j
  simp [cR, cnt, h1, h2]

theorem e_two (chi : Int → Bool) {i j : Int} (h : i < j) :
    e chi [i, j] = if chi (j - i) then 1 else 0 := by
  simp only [e, sumN, cR_i chi h, cR_j chi h]
  cases chi (j - i) <;> rfl

/-- Two-element rigidity: the combinatorial input of the y^2-coefficient formula. -/
theorem two_rigid_iff (chi : Int → Bool) (i j p : Int) (h : i < j) :
    ¬ Rigid chi [i, j] p ↔
      (chi (j - i) = true ∧ ((j ≤ 0 ∧ j ≤ p) ∨ (0 ≤ i ∧ p ≤ i) ∨ p = 0)) := by
  unfold Rigid
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, cL_i chi h, cL_j chi h, cR_i chi h, cR_j chi h,
    e_two chi h]
  cases chi (j - i)
  · simp
  · simp
    constructor
    · intro hh
      apply Classical.byContradiction
      intro hno
      exact hno (Or.inr (Or.inr (hh (fun h1 h2 => hno (Or.inl ⟨h1, h2⟩))
        (fun h1 h2 => hno (Or.inr (Or.inl ⟨h1, h2⟩))))))
    · intro hor hA hB
      rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h0
      · exact absurd h2 (hA h1)
      · exact absurd h2 (hB h1)
      · exact h0

/-! Finite check of the coefficient formula. -/

def iabs (x : Int) : Int := if x < 0 then -x else x
def imax3 (a b c : Int) : Int := max a (max b c)
def imin3 (a b c : Int) : Int := min a (min b c)

/-- t-letter count 2(R'-L') - |p| of (A,p), A = {i, j}, i < j. -/
def tlen (i j p : Int) : Int := 2 * (imax3 j 0 p - imin3 i 0 p) - iabs p

def ints (n : Nat) : List Int := (List.range (2 * n + 1)).map (fun k : Nat => (k : Int) - (n : Int))

def nonrigidCount (d n : Nat) : Nat :=
  let chi : Int → Bool := fun x => x == (d : Int)
  ((ints n).bind (fun i => (ints n).map (fun p => (i, p)))).foldl
    (fun acc ip =>
      if tlen ip.1 (ip.1 + d) ip.2 = (n : Int) ∧ ¬ Rigid chi [ip.1, ip.1 + d] ip.2
      then acc + 1 else acc) 0

def closedForm (d n : Nat) : Nat :=
  (if 2 * d ≤ n ∧ (n - 2 * d) % 2 = 0 then 2 + (if n = 2 * d then d - 1 else 0) else 0) +
  (if 2 * d + 1 ≤ n then 4 * ((n - 2 * d - 1) / 2 + 1) else 0)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem count_check :
    ((List.range 4).all fun d' => (List.range 13).all fun n =>
      nonrigidCount (d' + 1) n == closedForm (d' + 1) n) = true := by
  decide

end BodartTwoVar
