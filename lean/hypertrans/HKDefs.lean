import HKSol
import HKCount
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The 27 matrices of size 82

Everything here is explicit and computable. `mat82 x`, `x : Dc`, are the matrices; block sums and tensor products are
indexed by `Fin` in the usual (lexicographic) order.
-/

namespace HK

open Matrix

abbrev Mt (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

/-- Block diagonal sum. -/
def dsum {m n : ℕ} (A : Mt m) (B : Mt n) : Mt (m + n) :=
  (fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

/-- Tensor product. -/
def tens {m n : ℕ} (A : Mt m) (B : Mt n) : Mt (m * n) :=
  (kroneckerMap (· * ·) A B).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

/-- A coefficient `g ↦ r ρ(g) c` of a representation, given on the generators. -/
structure Cf where
  n : ℕ
  rho : Fin 3 → Mt n
  r : Fin n → ℤ
  c : Fin n → ℤ

namespace Cf

/-- The entry `(i, j)` of a representation of dimension 2. -/
def ent (ρ : Fin 3 → Mt 2) (i j : Fin 2) : Cf := ⟨2, ρ, fun k => if k = i then 1 else 0, fun k => if k = j then 1 else 0⟩
/-- The constant 1. -/
def one : Cf := ⟨1, fun _ => 1, fun _ => 1, fun _ => 1⟩
/-- Product. -/
def mul (f g : Cf) : Cf := ⟨f.n * g.n, fun x => tens (f.rho x) (g.rho x),
  fun k => f.r (finProdFinEquiv.symm k).1 * g.r (finProdFinEquiv.symm k).2,
  fun k => f.c (finProdFinEquiv.symm k).1 * g.c (finProdFinEquiv.symm k).2⟩
/-- `f + t g`. -/
def add (f : Cf) (t : ℤ) (g : Cf) : Cf := ⟨f.n + g.n, fun x => dsum (f.rho x) (g.rho x),
  fun k => Sum.elim f.r (fun i => t * g.r i) (finSumFinEquiv.symm k),
  fun k => Sum.elim f.c g.c (finSumFinEquiv.symm k)⟩

end Cf

open Cf in
/-- The left sides of the five equations (E); dimensions 18, 4, 7, 11, 20. -/
def eqs : Fin 5 → Cf :=
  let E := ent rE 0 1
  let X := ent rX 0 1
  let Y := ent rY 0 1
  ![((((X.add (-4) (E.mul E)).add 8 (E.mul Y)).add (-4) (Y.mul Y)).add (-2) E).add 2 Y,
    (ent rmu 1 0).add 2 X,
    ((ent rmu 1 1).add (-1) one).add (-4) (X.mul Y),
    (((ent rmu 0 0).add (-1) one).add (-4) (E.mul X)).add 4 (X.mul Y),
    (((ent rmu 0 1).add 2 E).add 8 ((X.mul Y).mul E)).add (-8) ((X.mul Y).mul Y)]

/-- The block upper triangular matrix with diagonal `1, S, T` and entries `r, t, c` above it. -/
def tri {a b d : ℕ} (S : Mt b) (T : Mt d) (r : Matrix (Fin a) (Fin b) ℤ) (t : Matrix (Fin a) (Fin d) ℤ)
    (c : Matrix (Fin b) (Fin d) ℤ) : Matrix ((Fin a ⊕ Fin b) ⊕ Fin d) ((Fin a ⊕ Fin b) ⊕ Fin d) ℤ :=
  fromBlocks (fromBlocks 1 r 0 S) (Matrix.of (Sum.elim t c)) 0 T

/-- The block on which `a, b, c` act by `σ, τ`, the letter `P` has entries `r, t` and `Q` has the entry `c`. -/
def blk {a b d : ℕ} (σ : Fin 3 → Mt b) (τ : Fin 3 → Mt d) (r : Matrix (Fin a) (Fin b) ℤ)
    (t : Matrix (Fin a) (Fin d) ℤ) (c : Matrix (Fin b) (Fin d) ℤ) :
    Lt → Matrix ((Fin a ⊕ Fin b) ⊕ Fin d) ((Fin a ⊕ Fin b) ⊕ Fin d) ℤ
  | .inl i => tri (σ i) (τ i) 0 0 0
  | .inr (k, e) => if k = 0 then tri 1 1 (eps e • r) (eps e • t) 0 else if k = 1 then tri 1 1 0 0 (eps e • c) else 1

/-- The same with index set `Fin`. -/
def toFin {a b d : ℕ} (A : Matrix ((Fin a ⊕ Fin b) ⊕ Fin d) ((Fin a ⊕ Fin b) ⊕ Fin d) ℤ) : Mt (a + b + d) :=
  A.submatrix ((finSumFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv).symm
    ((finSumFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv).symm

/-- Block 1: one for each equation. -/
def eqBlk (f : Cf) : Lt → Matrix ((Fin 1 ⊕ Fin f.n) ⊕ Fin 1) ((Fin 1 ⊕ Fin f.n) ⊕ Fin 1) ℤ :=
  blk f.rho (fun _ => 1) (Matrix.of fun _ => f.r) 0 (Matrix.of fun i _ => f.c i)

/-- Block 2, of size `2 + 2 + 2`. -/
def sixBlk : Lt → Matrix ((Fin 2 ⊕ Fin 2) ⊕ Fin 2) ((Fin 2 ⊕ Fin 2) ⊕ Fin 2) ℤ := blk (fun _ => 1) rmu 0 1 1

/-- Block 3. -/
def heisBlk : Lt → Mt 3
  | .inl _ => 1
  | .inr (k, e) => if k = 0 then !![1, eps e, 0; 0, 1, 0; 0, 0, 1] else
    if k = 1 then !![1, 0, 0; 0, 1, eps e; 0, 0, 1] else !![1, 0, -eps e; 0, 1, 0; 0, 0, 1]

/-- Block 4. -/
def sgnBlk : Lt → Mt 1
  | .inl _ => !![-1]
  | .inr (k, _) => if k = 2 then !![1] else !![-1]

/-- Block 5. -/
def decBlk (h : HH) : Mt 2 := diagonal fun i => (h i : ℤ)

/-- The matrix of an undecorated letter in the first four blocks. -/
def mat80 (x : Lt) :=
  dsum (dsum (dsum (dsum (dsum (dsum (dsum (toFin (eqBlk (eqs 0) x)) (toFin (eqBlk (eqs 1) x)))
    (toFin (eqBlk (eqs 2) x))) (toFin (eqBlk (eqs 3) x))) (toFin (eqBlk (eqs 4) x))) (toFin (sixBlk x)))
    (heisBlk x)) (sgnBlk x)

/-- The matrix of a letter. -/
def mat (x : Dc) := dsum (mat80 (und x)) (decBlk (hpart x))

lemma size_eq : 1 + (eqs 0).n + 1 + (1 + (eqs 1).n + 1) + (1 + (eqs 2).n + 1) + (1 + (eqs 3).n + 1) +
    (1 + (eqs 4).n + 1) + (2 + 2 + 2) + 3 + 1 + 2 = 82 := rfl

/-- **The 27 matrices**, indexed by `Dc`. -/
def mat82 (x : Dc) : Matrix (Fin 82) (Fin 82) ℤ := (mat x).submatrix (Fin.cast size_eq.symm) (Fin.cast size_eq.symm)

/-- The inverse letter. -/
def dinv : Dc → Dc | .inl i => .inl i | .inr ((k, e), h) => .inr ((k, !e), h)

end HK
