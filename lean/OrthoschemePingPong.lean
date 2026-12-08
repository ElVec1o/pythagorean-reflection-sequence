/-!
# The mod-5 ping-pong behind the faithful tuples `(1,2,11)` and `(1,2,1)`

For the 3-dimensional orthoscheme with legs `a`, facet normals `m_0 = e_1`,
`m_1 = (a_2, -a_1, 0)`, `m_2 = (0, a_3, -a_2)`, `m_3 = e_3`, the linear reflection in `m^⊥`,
scaled by `q = m·m`, is the integer matrix `q I - 2 m mᵀ`.  This file checks, in the kernel and
without Mathlib:

1. `lin_A_1_2_11`, `lin_C_1_2_11`, `lin_A_1_2_1`, `lin_C_1_2_1`: the scaled linear parts of
   `A = R₀R₁` and `C = R₂R₃` are `Am` (= 5·𝒜, rotation about `e₃` with cos = 3/5) and
   `Bm³` (= 125·ℬ³) at `(1,2,11)`, resp. `Am` and `Bm` (= 5·ℬ) at `(1,2,1)`;
   `Am·Ai = Bm·Bi = 25·I`, so `Ai = 5·𝒜⁻¹`, `Bi = 5·ℬ⁻¹`.
2. `rank_one`: modulo 5 each of `Am, Ai, Bm, Bi` is the outer product `ℓ_X r_Xᵀ` with
   `ℓ = (1,3,0), (1,2,0), (0,1,3), (0,1,2)`.
3. `ping_pong`: over `𝔽₅`, for every word `x₁ x₂ … x_k` in the letters `0,1,2,3`
   (`Am, Ai, Bm, Bi`) with `x₁ ∈ {0,1}` and no letter followed by its inverse, applying the
   reduced matrices in the order `x₁, x₂, …` to `e₁` gives a nonzero vector.

What stays on paper: reduction mod 5 is a ring homomorphism on `ℤ`-matrices, so (3) says
`5^k w e₁ ≢ 0 (mod 5)` for the corresponding rotation word `w`, hence `w e₁ ≠ e₁`; the
cyclic-reduction step and the passage to `W_3` (Lemma `lem:W3`, Theorem `thm:faithful` of
`collision.tex`).
-/

set_option maxRecDepth 100000

namespace PingPong

abbrev Mat := List (List Int)

def dot (u v : List Int) : Int := (List.zipWith (· * ·) u v).foldl (· + ·) 0
def column (B : Mat) (j : Nat) : List Int := B.map (fun r => r.getD j 0)
def mul (A B : Mat) : Mat :=
  A.map (fun r => (List.range r.length).map (fun j => dot r (column B j)))
def scalar (d : Nat) (s : Int) : Mat :=
  (List.range d).map (fun i => (List.range d).map (fun j => if i = j then s else 0))

/-- `q I - 2 v vᵀ`, `q = v·v`: the scaled linear reflection in `v^⊥`. -/
def refl (v : List Int) : Mat :=
  let q := dot v v
  (List.range v.length).map (fun i => (List.range v.length).map (fun j =>
    (if i = j then q else 0) - 2 * v.getD i 0 * v.getD j 0))

/-- Facet normal `m_i` of the orthoscheme with legs `a` (same convention as `ClassCCounterexample`). -/
def normal (a : List Int) (i : Nat) : List Int :=
  let n := a.length
  (List.range n).map (fun k =>
    if i = 0 then (if k = 0 then 1 else 0)
    else if i = n then (if k + 1 = n then 1 else 0)
    else if k + 1 = i then a.getD i 0 else if k = i then - a.getD (i-1) 0 else 0)

def lin (a : List Int) (w : List Nat) : Mat :=
  w.foldl (fun M i => mul M (refl (normal a i))) (scalar a.length 1)

def Am : Mat := [[3, -4, 0], [4, 3, 0], [0, 0, 5]]
def Ai : Mat := [[3, 4, 0], [-4, 3, 0], [0, 0, 5]]
def Bm : Mat := [[5, 0, 0], [0, 3, -4], [0, 4, 3]]
def Bi : Mat := [[5, 0, 0], [0, 3, 4], [0, -4, 3]]

theorem lin_A_1_2_11 : lin [1, 2, 11] [0, 1] = Am := by decide
theorem lin_C_1_2_11 : lin [1, 2, 11] [2, 3] = mul (mul Bm Bm) Bm := by decide
theorem lin_A_1_2_1 : lin [1, 2, 1] [0, 1] = Am := by decide
theorem lin_C_1_2_1 : lin [1, 2, 1] [2, 3] = Bm := by decide
theorem inverses : mul Am Ai = scalar 3 25 ∧ mul Bm Bi = scalar 3 25 := by decide

/-! ### Reduction mod 5 -/

def letter (x : Nat) : Mat := if x = 0 then Am else if x = 1 then Ai else if x = 2 then Bm else Bi
def inv (x : Nat) : Nat := if x = 0 then 1 else if x = 1 then 0 else if x = 2 then 3 else 2

def red (M : Mat) : Mat := M.map (fun r => r.map (fun e => e % 5))

def ellI (x : Nat) : List Int :=
  if x = 0 then [1, 3, 0] else if x = 1 then [1, 2, 0] else if x = 2 then [0, 1, 3] else [0, 1, 2]
def rowI (x : Nat) : List Int :=
  if x = 0 then [3, 1, 0] else if x = 1 then [3, 4, 0] else if x = 2 then [0, 3, 1] else [0, 3, 4]
def outer (u v : List Int) : Mat := u.map (fun a => v.map (fun b => a * b))

theorem rank_one : ∀ x, x < 4 → red (letter x) = red (outer (ellI x) (rowI x)) := by decide

/-- Vectors of `𝔽₅³` as triples of naturals `< 5`. -/
abbrev V := Nat × Nat × Nat

def act (x : Nat) (v : V) : V :=
  let M := letter x
  let f (r : List Int) : Nat := ((r.getD 0 0 * v.1 + r.getD 1 0 * v.2.1 + r.getD 2 0 * v.2.2) % 5).toNat
  (f (M.getD 0 []), f (M.getD 1 []), f (M.getD 2 []))

def ell (x : Nat) : V :=
  if x = 0 then (1, 3, 0) else if x = 1 then (1, 2, 0) else if x = 2 then (0, 1, 3) else (0, 1, 2)
def scale (c : Nat) (v : V) : V := (c * v.1 % 5, c * v.2.1 % 5, c * v.2.2 % 5)
def e1 : V := (1, 0, 0)
def zero : V := (0, 0, 0)

/-- `k x y` with `X_y ℓ_x = k · ℓ_y` over `𝔽₅`. -/
def k (x y : Nat) : Nat := ((dot (rowI y) (ellI x)) % 5).toNat

theorem step : ∀ x, x < 4 → ∀ y, y < 4 → y ≠ inv x → ∀ c, c < 5 → c ≠ 0 →
    act y (scale c (ell x)) = scale (c * k x y % 5) (ell y) ∧ c * k x y % 5 ≠ 0 := by
  set_option synthInstance.maxSize 1000 in
  set_option synthInstance.maxHeartbeats 400000 in
  decide

theorem kills_inverse : ∀ x, x < 4 → ∀ c, c < 5 → act (inv x) (scale c (ell x)) = zero := by
  decide

theorem line_nonzero : ∀ x, x < 4 → ∀ c, c < 5 → c ≠ 0 → scale c (ell x) ≠ zero := by decide

theorem start : ∀ x, x < 2 → act x e1 = scale 3 (ell x) := by decide

def applyW : List Nat → V → V
  | [], v => v
  | y :: ys, v => applyW ys (act y v)

/-- `ok x ys`: every letter of `ys` is `< 4` and none follows its inverse (starting after `x`). -/
def ok : Nat → List Nat → Bool
  | _, [] => true
  | x, y :: ys => decide (y < 4) && decide (y ≠ inv x) && ok y ys

theorem chain : ∀ (ys : List Nat) (x c : Nat), x < 4 → c < 5 → c ≠ 0 → ok x ys = true →
    applyW ys (scale c (ell x)) ≠ zero
  | [], x, c, hx, hc, hc0, _ => line_nonzero x hx c hc hc0
  | y :: ys, x, c, hx, hc, hc0, h => by
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hy, hyx⟩, hrest⟩ := h
    have hs := step x hx y hy hyx c hc hc0
    show applyW ys (act y (scale c (ell x))) ≠ zero
    rw [hs.1]
    exact chain ys y (c * k x y % 5) hy (Nat.mod_lt _ (by decide)) hs.2 hrest

theorem ping_pong (x : Nat) (ys : List Nat) (hx : x < 2) (h : ok x ys = true) :
    applyW (x :: ys) e1 ≠ zero := by
  show applyW ys (act x e1) ≠ zero
  rw [start x hx]
  exact chain ys x 3 (by omega) (by decide) (by decide) h

end PingPong

#print axioms PingPong.lin_A_1_2_11
#print axioms PingPong.lin_C_1_2_11
#print axioms PingPong.lin_A_1_2_1
#print axioms PingPong.lin_C_1_2_1
#print axioms PingPong.inverses
#print axioms PingPong.rank_one
#print axioms PingPong.kills_inverse
#print axioms PingPong.ping_pong
