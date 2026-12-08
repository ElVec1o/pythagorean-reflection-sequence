/-!
# Pairwise distinct legs do not imply faithfulness

For the orthoscheme with legs `(3,1,5)` (dimension 3) and `(1,2,3,4)` (dimension 4) there is an
explicit word `c` in the facet reflections which is the identity isometry although `c ≠ 1` in the
right-angled Coxeter group `W_n` (consecutive facets free, non-consecutive facets commuting).

Everything is integer arithmetic.  A facet reflection `x ↦ x - 2 (v·x - b) v / q`, `q = v·v`, is
stored as `q` times its homogeneous matrix; a word is trivial iff the product of these integer
matrices is (product of the `q`) times the identity.  Non-triviality in `W_n` is witnessed by the
Tits representation.  No Mathlib.
-/

set_option maxRecDepth 100000

namespace ClassC

abbrev Mat := List (List Int)

def dot (u v : List Int) : Int := (List.zipWith (· * ·) u v).foldl (· + ·) 0
def column (B : Mat) (j : Nat) : List Int := B.map (fun r => r.getD j 0)
def mul (A B : Mat) : Mat := A.map (fun r => (List.range r.length).map (fun j => dot r (column B j)))
def scalar (d : Nat) (s : Int) : Mat :=
  (List.range d).map (fun i => (List.range d).map (fun j => if i = j then s else 0))

/-- `q` times the homogeneous matrix of the reflection in the hyperplane `v·x = b`. -/
def refl (v : List Int) (b : Int) : Mat × Int :=
  let n := v.length
  let q := dot v v
  let top := (List.range n).map (fun i =>
    (List.range n).map (fun j => (if i = j then q else 0) - 2 * v.getD i 0 * v.getD j 0)
      ++ [2 * b * v.getD i 0])
  (top ++ [List.replicate n 0 ++ [q]], q)

/-- Facet `i` of the orthoscheme with vertices `V_0 = 0`, `V_k = V_{k-1} + a_k e_k`;
facet `i` is the one opposite `V_i`. -/
def facet (a : List Int) (i : Nat) : Mat × Int :=
  let n := a.length
  let v := (List.range n).map (fun k =>
    if i = 0 then (if k = 0 then 1 else 0)
    else if i = n then (if k + 1 = n then 1 else 0)
    else if k + 1 = i then a.getD i 0 else if k = i then - a.getD (i-1) 0 else 0)
  refl v (if i = 0 then a.getD 0 0 else 0)

def geom (a : List Int) (w : List Nat) : Mat × Int :=
  w.foldl (fun p i => (mul p.1 (facet a i).1, p.2 * (facet a i).2))
    (scalar (a.length + 1) 1, 1)

/-- Tits reflection `s_i` of `W_n` (`n + 1` generators). -/
def tits (t i : Nat) : Mat :=
  (List.range t).map (fun r => (List.range t).map (fun j =>
    if r = i then (if j = i then -1 else if i + 1 = j ∨ j + 1 = i then 2 else 0)
    else if r = j then 1 else 0))

def titsWord (t : Nat) (w : List Nat) : Mat := w.foldl (fun A i => mul A (tits t i)) (scalar t 1)

/-- `[u, s₁ u s₁]` with `u = w₁ w₂⁻¹`. -/
def commutatorWord (w1 w2 : List Nat) : List Nat :=
  let u := w1 ++ w2.reverse
  let ui := w2 ++ w1.reverse
  u ++ ([1] ++ u ++ [1]) ++ ui ++ ([1] ++ ui ++ [1])

/-- Both representations respect the defining relations of `W_n`. -/
def relationsHold (a : List Int) : Bool :=
  let t := a.length + 1
  (List.range t).all (fun i =>
    decide ((geom a [i, i]).1 = scalar t (geom a [i, i]).2) &&
    decide (titsWord t [i, i] = scalar t 1) &&
    (List.range t).all (fun j =>
      !(decide (i + 2 ≤ j)) ||
      (decide ((geom a [i, j]).1 = (geom a [j, i]).1) &&
       decide (titsWord t [i, j] = titsWord t [j, i]))))

def isKernelWitness (a : List Int) (w : List Nat) : Bool :=
  decide ((geom a w).1 = scalar (a.length + 1) (geom a w).2) &&
  decide ((geom a w).2 ≠ 0) &&
  decide (titsWord (a.length + 1) w ≠ scalar (a.length + 1) 1)

def c3 : List Nat := commutatorWord [1,0,1,2,1,0,1,2,1,0,1] [0,1,3,2,1,0,1,2,1,0,3]
def c4 : List Nat := commutatorWord [1,0,1,2,1,0,1,0,3,2,1,0] [0,3,2,1,0,1,4,3,2,1,3,4]

theorem not_faithful_315 : relationsHold [3,1,5] = true ∧ isKernelWitness [3,1,5] c3 = true := by
  decide

theorem not_faithful_1234 :
    relationsHold [1,2,3,4] = true ∧ isKernelWitness [1,2,3,4] c4 = true := by
  decide

end ClassC

#print axioms ClassC.not_faithful_315
#print axioms ClassC.not_faithful_1234
