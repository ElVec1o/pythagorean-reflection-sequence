/-
GamSeries.lean  --  core Lean 4 (v4.13.0); imports `BodartRationalSeries` (Mathlib-free).

gamma.tex, Proposition `prop:rational`, step "Counting", the generating-function algebra:
from the four counting recurrences of the hull decomposition
  (R1) t  = 1 + nt                       (a side tail is empty or non-empty),
  (R2) nt = E'·t + z²·nt                 (first edge x ≠ 0 even: weight E' = Σ 2 z^{2j}, j ≥ 1;
                                           or x = 0: weight z², and then the tail is non-empty),
  (R3) P  = O·S                          (first edge a travel edge: O = Σ_{y odd} z^{|y|}),
  (R4) S  = t + P                        (a side = a tail, or a travel edge followed by a side),
it follows that  c = S·t + t·P  (the count of `GamCount`) satisfies  Den·c = Num  with
  Den = (1 - 4z² + z⁴)² (1 - 2z - z²),   Num = (1 - z²)⁴ (1 + 2z - z²),
i.e. c = σ_H = Num/Den, and (1+z)·c = σ_b has  Den·((1+z)c) = (1+z)·Num.
In the paper's notation t = Λ, S = Λ/(1-O), P = OΛ/(1-O), and c = Λ²(1+O)/(1-O).

Series are coefficient functions `Nat → Int`, products are `BodartRational.conv`; polynomials are
coefficient lists (`pc`).  Main results: `series_identity` (`IsRatDeg`-form `Den·c = Num`),
`isRatDeg_c`, `isRatDeg_one_plus_z`, and the numerical checks `bfsH_solves`, `bfsB_solves` with the
truncated uniqueness `agree_upto` (used in `GamCount` to pin the first 15 coefficients).
No `sorry`, no `native_decide`, no new axioms.
-/
import BodartRationalSeries

namespace GamSeries

open BodartRational

/-! ## polynomials as coefficient lists -/

def pc : List Int → Nat → Int
  | [], _ => 0
  | c :: _, 0 => c
  | _ :: cs, n + 1 => pc cs n

def padd : List Int → List Int → List Int
  | [], b => b
  | a, [] => a
  | x :: a, y :: b => (x + y) :: padd a b

def psmul (c : Int) (b : List Int) : List Int := b.map (fun y => c * y)

def pmul : List Int → List Int → List Int
  | [], _ => []
  | c :: a, b => padd (psmul c b) (0 :: pmul a b)

def psub (a b : List Int) : List Int := padd a (psmul (-1) b)

theorem pc_padd : ∀ (a b : List Int) (n : Nat), pc (padd a b) n = pc a n + pc b n
  | [], b, n => by simp [padd, pc]
  | x :: a, [], n => by cases n <;> simp [padd, pc]
  | x :: a, y :: b, 0 => rfl
  | x :: a, y :: b, n + 1 => by
    show pc (padd a b) n = pc a n + pc b n
    exact pc_padd a b n

theorem pc_psmul (c : Int) : ∀ (b : List Int) (n : Nat), pc (psmul c b) n = c * pc b n
  | [], n => by simp [psmul, pc]
  | y :: b, 0 => rfl
  | y :: b, n + 1 => by
    show pc (psmul c b) n = c * pc b n
    exact pc_psmul c b n

theorem pc_psub (a b : List Int) (n : Nat) : pc (psub a b) n = pc a n - pc b n := by
  unfold psub; rw [pc_padd, pc_psmul]; omega

/-! ## products -/

def cv (a b : Nat → Int) : Nat → Int := fun n => conv a b n
def fadd (f g : Nat → Int) : Nat → Int := fun n => f n + g n
def fsub (f g : Nat → Int) : Nat → Int := fun n => f n - g n

theorem cv_assoc (a b c : Nat → Int) : cv (cv a b) c = cv a (cv b c) :=
  funext (conv_assoc a b c)

theorem cv_comm (a b : Nat → Int) : cv a b = cv b a := funext (conv_comm a b)

theorem cv_sub_right (a f g : Nat → Int) : cv a (fsub f g) = fsub (cv a f) (cv a g) :=
  funext (conv_sub_right a f g)

theorem conv_add_right (a f g : Nat → Int) (n : Nat) :
    conv a (fun m => f m + g m) n = conv a f n + conv a g n := by
  unfold conv
  rw [← fsum_add]
  apply fsum_congr
  intro k _
  rw [Int.mul_add]

theorem cv_add_right (a f g : Nat → Int) : cv a (fadd f g) = fadd (cv a f) (cv a g) :=
  funext (conv_add_right a f g)

theorem cv_congr_left {a b : Nat → Int} (c : Nat → Int) (h : ∀ n, a n = b n) : cv a c = cv b c :=
  funext (conv_congr_left c h)

theorem conv_nil (f : Nat → Int) (n : Nat) : conv (pc []) f n = 0 :=
  fsum_zero _ _ (fun k _ => by simp [pc])

theorem conv_cons_zero (c : Int) (cs : List Int) (f : Nat → Int) :
    conv (pc (c :: cs)) f 0 = c * f 0 := by
  rw [conv_zero_at]; rfl

theorem conv_cons_succ (c : Int) (cs : List Int) (f : Nat → Int) (n : Nat) :
    conv (pc (c :: cs)) f (n + 1) = c * f (n + 1) + conv (pc cs) f n := by
  unfold conv
  rw [fsum_succ_left]
  show pc (c :: cs) 0 * f (n + 1 - 0) + _ = _
  rw [Nat.sub_zero]
  congr 1
  apply fsum_congr
  intro k _
  show pc cs k * f (n + 1 - (k + 1)) = pc cs k * f (n - k)
  rw [show n + 1 - (k + 1) = n - k by omega]

theorem cv_pc : ∀ (a b : List Int), cv (pc a) (pc b) = pc (pmul a b)
  | [], b => funext fun n => by
      show conv (pc []) (pc b) n = pc [] n
      rw [conv_nil]; rfl
  | c :: a, b => funext fun n => by
      show conv (pc (c :: a)) (pc b) n = pc (padd (psmul c b) (0 :: pmul a b)) n
      rw [pc_padd, pc_psmul]
      cases n with
      | zero => rw [conv_cons_zero]; show c * pc b 0 = c * pc b 0 + 0; omega
      | succ n =>
        rw [conv_cons_succ]
        show c * pc b (n + 1) + conv (pc a) (pc b) n = c * pc b (n + 1) + pc (pmul a b) n
        rw [← cv_pc a b]; rfl

theorem conv_single (c : Int) (f : Nat → Int) (n : Nat) : conv (pc [c]) f n = c * f n := by
  cases n with
  | zero => exact conv_cons_zero c [] f
  | succ n => rw [conv_cons_succ, conv_nil]; omega

/-- `(1 - z²)·f` -/
theorem conv_Q (f : Nat → Int) (n : Nat) :
    conv (pc [1, 0, -1]) f n = f n - (if 2 ≤ n then f (n - 2) else 0) := by
  match n with
  | 0 => rw [conv_cons_zero]; simp
  | 1 => rw [conv_cons_succ, conv_cons_zero]; simp
  | n + 2 =>
    rw [conv_cons_succ, conv_cons_succ, conv_single]
    rw [if_pos (by omega), show n + 2 - 2 = n by omega]
    have e : f (n + 1 + 1) = f (n + 2) := rfl
    omega

/-! ## the four counting series -/

/-- `E'(j) = 2` for even `j ≥ 2` (the values `±j` of a non-zero even lamp) -/
def Ep (j : Nat) : Int := if j % 2 = 0 ∧ 2 ≤ j then 2 else 0

/-- `O(j) = 2` for odd `j` (the values `±j` of an odd lamp) -/
def Od (j : Nat) : Int := if j % 2 = 1 then 2 else 0

theorem Q_Ep : cv (pc [1, 0, -1]) Ep = pc [0, 0, 2] := funext fun n => by
  show conv (pc [1, 0, -1]) Ep n = _
  rw [conv_Q]
  match n with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | n + 3 =>
    show Ep (n + 3) - (if 2 ≤ n + 3 then Ep (n + 3 - 2) else 0) = 0
    rw [if_pos (by omega), show n + 3 - 2 = n + 1 by omega]
    unfold Ep
    (repeat' split) <;> omega

theorem Q_Od : cv (pc [1, 0, -1]) Od = pc [0, 2] := funext fun n => by
  show conv (pc [1, 0, -1]) Od n = _
  rw [conv_Q]
  match n with
  | 0 => rfl
  | 1 => rfl
  | n + 2 =>
    show Od (n + 2) - (if 2 ≤ n + 2 then Od (n + 2 - 2) else 0) = 0
    rw [if_pos (by omega), show n + 2 - 2 = n by omega]
    unfold Od
    (repeat' split) <;> omega

/-! ## the identity -/

def Q : List Int := [1, 0, -1]
/-- `Λ`-numerator `(1 - z²)²` -/
def Lam : List Int := pmul Q Q
/-- `1 - 4z² + z⁴ = (1 - z²)² - 2z²` -/
def L1 : List Int := psub Lam [0, 0, 2]
/-- `1 - 2z - z² = (1 - z²) - 2z` -/
def M : List Int := psub Q [0, 2]

def Den : List Int := pmul (pmul L1 L1) M
def Num : List Int := psub (psmul 2 (pmul (pmul Q Lam) Lam)) (pmul (pmul M Lam) Lam)

/-- the closed forms, as coefficient lists -/
theorem L1_eq : L1 = [1, 0, -4, 0, 1] := by decide
theorem M_eq : M = [1, -2, -1] := by decide
theorem Den_eq : Den = pmul (pmul [1, 0, -4, 0, 1] [1, 0, -4, 0, 1]) [1, -2, -1] := by decide
theorem Num_eq : Num = pmul (pmul (pmul [1, 0, -1] [1, 0, -1]) (pmul [1, 0, -1] [1, 0, -1]))
    [1, 2, -1] := by decide
theorem Den_list : Den = [1, -2, -9, 16, 26, -36, -26, 16, 9, -2, -1] := by decide
theorem Num_list : Num = [1, 2, -5, -8, 10, 12, -10, -8, 5, 2, -1] := by decide

theorem shuffle (a b c d e : Nat → Int) :
    cv (cv (cv a b) c) (cv d e) = cv (cv a (cv c d)) (cv b e) := by
  calc cv (cv (cv a b) c) (cv d e) = cv a (cv b (cv c (cv d e))) := by simp only [cv_assoc]
    _ = cv a (cv c (cv d (cv b e))) := by
      rw [← cv_assoc b c, cv_comm b c, cv_assoc c b, ← cv_assoc b d, cv_comm b d, cv_assoc d b]
    _ = cv (cv a (cv c d)) (cv b e) := by simp only [cv_assoc]

theorem swap3 (a b c : Nat → Int) : cv a (cv b c) = cv b (cv a c) := by
  rw [← cv_assoc, cv_comm a b, cv_assoc]

theorem series_identity (t nt S P : Nat → Int)
    (h1 : ∀ n, t n = (if n = 0 then 1 else 0) + nt n)
    (h2 : ∀ n, nt n = conv Ep t n + (if 2 ≤ n then nt (n - 2) else 0))
    (h3 : ∀ n, P n = conv Od S n)
    (h4 : ∀ n, S n = t n + P n) :
    ∀ n, conv (pc Den) (fun m => conv S t m + conv t P m) n = pc Num n := by
  -- (1 - z²) nt = E' t
  have A1 : cv (pc Q) nt = cv Ep t := funext fun n => by
    show conv (pc [1, 0, -1]) nt n = conv Ep t n
    rw [conv_Q]; have := h2 n; omega
  have hnt : nt = fsub t (pc [1]) := funext fun n => by
    show nt n = t n - pc [1] n
    have := h1 n
    cases n with
    | zero => show nt 0 = t 0 - 1; simp at this; omega
    | succ n => show nt (n + 1) = t (n + 1) - 0; simp at this; omega
  -- (1 - 4z² + z⁴) t = (1 - z²)²
  have K1 : cv (pc Lam) nt = cv (pc [0, 0, 2]) t := by
    rw [Lam, ← cv_pc, cv_assoc, A1, ← cv_assoc, Q, Q_Ep]
  have K2 : cv (pc L1) t = pc Lam := funext fun n => by
    have e := congrFun K1 n
    rw [hnt, cv_sub_right, cv_pc] at e
    have e2 : pmul Lam [1] = Lam := by decide
    rw [e2] at e
    show conv (pc (psub Lam [0, 0, 2])) t n = pc Lam n
    have e3 : conv (pc (psub Lam [0, 0, 2])) t n = conv (pc Lam) t n - conv (pc [0, 0, 2]) t n := by
      rw [conv_comm, conv_comm (pc Lam), conv_comm (pc [0, 0, 2])]
      have : (fun k => pc (psub Lam [0, 0, 2]) k) = fun k => pc Lam k - pc [0, 0, 2] k :=
        funext (pc_psub Lam [0, 0, 2])
      show conv t (pc (psub Lam [0, 0, 2])) n = _
      rw [show pc (psub Lam [0, 0, 2]) = fun k => pc Lam k - pc [0, 0, 2] k from this,
        conv_sub_right]
    rw [e3]
    have e4 : fsub (cv (pc Lam) t) (pc Lam) n = cv (pc [0, 0, 2]) t n := e
    unfold fsub cv at e4
    omega
  -- (1 - 2z - z²) S = (1 - z²) t
  have hS : S = fadd t (cv Od S) := funext fun n => by
    show S n = t n + conv Od S n; rw [h4 n, h3 n]
  have K3 : cv (pc M) S = cv (pc Q) t := funext fun n => by
    have e : cv (pc Q) S = fadd (cv (pc Q) t) (cv (pc [0, 2]) S) := by
      conv => lhs; rw [hS]
      rw [cv_add_right, ← cv_assoc, Q, Q_Od]
    have e' := congrFun e n
    show conv (pc (psub Q [0, 2])) S n = conv (pc Q) t n
    have e3 : conv (pc (psub Q [0, 2])) S n = conv (pc Q) S n - conv (pc [0, 2]) S n := by
      rw [conv_comm, conv_comm (pc Q), conv_comm (pc [0, 2])]
      rw [show pc (psub Q [0, 2]) = fun k => pc Q k - pc [0, 2] k from funext (pc_psub Q [0, 2]),
        conv_sub_right]
    rw [e3]
    unfold fadd cv at e'
    omega
  have hP : P = fsub S t := funext fun n => by show P n = S n - t n; have := h4 n; omega
  -- assemble
  have T1 : cv (pc Den) (cv S t) = pc (pmul (pmul Q Lam) Lam) := by
    rw [Den, ← cv_pc, ← cv_pc, shuffle, K3, K2, swap3, K2, cv_pc, cv_pc]
  have T2 : cv (pc Den) (cv t t) = pc (pmul (pmul M Lam) Lam) := by
    rw [Den, ← cv_pc, ← cv_pc, shuffle, swap3 (pc L1) (pc M) t, K2, cv_pc, cv_pc]
  intro n
  have e1 := congrFun T1 n
  have e2 := congrFun T2 n
  have hc : (fun m => conv S t m + conv t P m) = fsub (fadd (cv S t) (cv S t)) (cv t t) := by
    funext m
    show conv S t m + conv t P m = conv S t m + conv S t m - conv t t m
    have := conv_sub_right t S t m
    rw [hP]
    show conv S t m + conv t (fun k => S k - t k) m = _
    rw [this, conv_comm t S]
    omega
  rw [hc]
  have e5 : cv (pc Den) (fsub (fadd (cv S t) (cv S t)) (cv t t)) n =
      cv (pc Den) (fadd (cv S t) (cv S t)) n - cv (pc Den) (cv t t) n :=
    congrFun (cv_sub_right _ _ _) n
  have e6 : cv (pc Den) (fadd (cv S t) (cv S t)) n =
      cv (pc Den) (cv S t) n + cv (pc Den) (cv S t) n :=
    congrFun (cv_add_right _ _ _) n
  show cv (pc Den) (fsub (fadd (cv S t) (cv S t)) (cv t t)) n = pc Num n
  rw [e5, e6, e1, e2, Num, pc_psub, pc_psmul]
  omega

/-! ## rationality in `IsRatDeg` form -/

theorem pc_deg (l : List Int) : ∀ k, l.length ≤ k → pc l k = 0 := by
  induction l with
  | nil => intro k _; rfl
  | cons c l ih =>
    intro k hk
    cases k with
    | zero => simp at hk
    | succ k => exact ih k (by simp at hk; omega)

theorem isRatDeg_c (t nt S P : Nat → Int)
    (h1 : ∀ n, t n = (if n = 0 then 1 else 0) + nt n)
    (h2 : ∀ n, nt n = conv Ep t n + (if 2 ≤ n then nt (n - 2) else 0))
    (h3 : ∀ n, P n = conv Od S n) (h4 : ∀ n, S n = t n + P n) :
    IsRatDeg (fun m => conv S t m + conv t P m) 10 := by
  refine ⟨pc Num, pc Den, by rw [Den_list]; decide, fun k hk => pc_deg _ k ?_,
    fun k hk => pc_deg _ k ?_, series_identity t nt S P h1 h2 h3 h4⟩
  · rw [Num_list]; simp; omega
  · rw [Den_list]; simp; omega

/-- `(1 + z)·c` -/
theorem one_plus_z (c : Nat → Int) (hc : ∀ n, conv (pc Den) c n = pc Num n) :
    ∀ n, conv (pc Den) (fun m => conv (pc [1, 1]) c m) n = pc (pmul [1, 1] Num) n := by
  intro n
  have e : cv (pc Den) (cv (pc [1, 1]) c) = cv (pc [1, 1]) (cv (pc Den) c) := swap3 _ _ _
  have hc' : cv (pc Den) c = pc Num := funext hc
  rw [hc', cv_pc] at e
  exact congrFun e n

theorem isRatDeg_one_plus_z (c : Nat → Int) (hc : ∀ n, conv (pc Den) c n = pc Num n) :
    IsRatDeg (fun m => conv (pc [1, 1]) c m) 11 := by
  refine ⟨pc (pmul [1, 1] Num), pc Den, by rw [Den_list]; decide, fun k hk => pc_deg _ k ?_,
    fun k hk => pc_deg _ k ?_, one_plus_z c hc⟩
  · rw [Num_list]; (simp [pmul, padd, psmul]) <;> omega
  · rw [Den_list]; simp; omega

/-- `(1+z)·c` at `n` is `c n + c (n-1)` -/
theorem conv_one_plus_z (c : Nat → Int) (n : Nat) :
    conv (pc [1, 1]) c n = c n + (if 1 ≤ n then c (n - 1) else 0) := by
  cases n with
  | zero => rw [conv_cons_zero]; simp
  | succ n => rw [conv_cons_succ, conv_single]; simp

/-! ## truncated uniqueness and the numbers -/

/-- if `W(0) = 1` and `W·f = W·g` up to `N`, then `f = g` up to `N` -/
theorem agree_upto (W f g : Nat → Int) (hW : W 0 = 1) (N : Nat)
    (H : ∀ n, n ≤ N → conv W f n = conv W g n) : ∀ n, n ≤ N → f n = g n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    have e := H n hn
    have hd : conv W (fun m => f m - g m) n = 0 := by rw [conv_sub_right]; omega
    unfold conv at hd
    rw [fsum_reflect] at hd
    simp only [fsum] at hd
    have hz : fsum (fun i => W (n - i) * (f (n - (n - i)) - g (n - (n - i)))) n = 0 := by
      apply fsum_zero
      intro k hk
      rw [ih (n - (n - k)) (by omega) (by omega), Int.sub_self, Int.mul_zero]
    rw [hz, Int.zero_add, Nat.sub_self, Nat.sub_zero, hW, Int.one_mul] at hd
    omega

/-- breadth-first-search values of `σ_H` (gamma.tex, after Prop. `prop:rational`) -/
def bfsH : List Int :=
  [1, 4, 12, 36, 100, 276, 724, 1908, 4856, 12436, 31084, 78132, 193068, 479236, 1175348]

/-- breadth-first-search values of `σ_b` -/
def bfsB : List Int :=
  [1, 5, 16, 48, 136, 376, 1000, 2632, 6764, 17292, 43520, 109216, 271200, 672304, 1654584]

/-- the BFS list of `σ_H` satisfies `Den·f = Num` through degree 14 (kernel `decide`) -/
theorem bfsH_solves : ∀ n, n < 15 → conv (pc Den) (pc bfsH) n = pc Num n := by decide

/-- the BFS list of `σ_b` satisfies `Den·f = (1+z)·Num` through degree 14 -/
theorem bfsB_solves : ∀ n, n < 15 → conv (pc Den) (pc bfsB) n = pc (pmul [1, 1] Num) n := by
  decide

end GamSeries

#print axioms GamSeries.series_identity
#print axioms GamSeries.isRatDeg_c
#print axioms GamSeries.isRatDeg_one_plus_z
#print axioms GamSeries.agree_upto
#print axioms GamSeries.Den_eq
#print axioms GamSeries.Num_eq
#print axioms GamSeries.bfsH_solves
#print axioms GamSeries.bfsB_solves
