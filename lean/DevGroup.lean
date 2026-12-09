/-
DevGroup.lean  --  Mathlib-free (Lean core v4.13.0).  Imports DevPhi.

Section "The generic group and the ladder" of deviation_depth.tex.

* `LEl` is the group L = {ε t^k, ε t^k σ}: `⟨neg, k, refl⟩` stands for ε t^k σ^r with
  ε = -1 iff `neg`, r = 1 iff `refl`.  Product: σ t^k = t^{-k} σ, -1 central (`LEl.mul`).
* `act ℓ P` is the action of L on Λ = Z[t, t⁻¹] (coefficient functions Int → Int):
  t^k by multiplication, σ by P ↦ P̄ = P(t⁻¹), ε by sign.
* `GEl` is L ⋉ Λ with (ℓ, P)(ℓ', P') = (ℓℓ', P + ℓ·P') (`GEl.mul`).
* x = (σ, 0), y = (−σ, 0), h = (t⁻¹σ, 1 − t⁻¹) (`gen`), G = ⟨x, y, h⟩: an element is in G iff
  it is `eval w` for a word w (the generators are involutions, so words in x, y, h suffice).
* Word length: `IsLen g n`: n is the least length of a word representing g.

Proved: the charge lemma lem:charge (`evalFrom_spec`): a word w read from (ℓ₀, P₀) gives
(ℓ₀·ℓ_w, P₀ + (1 − t⁻¹)·A_w) with A_w = Σ_{letters h} γ(current vertex) (`charge`), the
L-part being the walk in the Cayley graph of L (`endV`); translations τ_A = (1, (1 − t⁻¹) A)
and uniqueness of A for finitely supported A (`Dop_inj`); associativity of the product.
-/
import DevPhi

namespace Dev

/-! ## the group L -/

structure LEl where
  neg : Bool
  k : Int
  refl : Bool
deriving DecidableEq

namespace LEl
def one : LEl := ⟨false, 0, false⟩
def mul (a b : LEl) : LEl :=
  ⟨xor a.neg b.neg, a.k + (if a.refl then -b.k else b.k), xor a.refl b.refl⟩
def inv (a : LEl) : LEl := ⟨a.neg, if a.refl then a.k else -a.k, a.refl⟩

theorem mul_assoc (a b c : LEl) : mul (mul a b) c = mul a (mul b c) := by
  rcases a with ⟨n1, k1, r1⟩; rcases b with ⟨n2, k2, r2⟩; rcases c with ⟨n3, k3, r3⟩
  simp only [mul, LEl.mk.injEq]
  refine ⟨by cases n1 <;> cases n2 <;> cases n3 <;> rfl, ?_, by cases r1 <;> cases r2 <;> cases r3 <;> rfl⟩
  cases r1 <;> cases r2 <;> simp <;> omega

theorem one_mul (a : LEl) : mul one a = a := by
  rcases a with ⟨n, k, r⟩; simp [mul, one]

theorem mul_one (a : LEl) : mul a one = a := by
  rcases a with ⟨n, k, r⟩; cases r <;> simp [mul, one]

theorem mul_inv (a : LEl) : mul a (inv a) = one := by
  rcases a with ⟨n, k, r⟩; cases n <;> cases r <;> simp [mul, inv, one] <;> omega

theorem inv_mul (a : LEl) : mul (inv a) a = one := by
  rcases a with ⟨n, k, r⟩; cases n <;> cases r <;> simp [mul, inv, one] <;> omega
end LEl

/-! ## the action on Λ and the semidirect product -/

/-- `ℓ · P` -/
def act (a : LEl) (P : Int → Int) (j : Int) : Int :=
  if a.neg then -(if a.refl then P (a.k - j) else P (j - a.k))
  else (if a.refl then P (a.k - j) else P (j - a.k))

theorem act_add (a : LEl) (P Q : Int → Int) (j : Int) :
    act a (fun i => P i + Q i) j = act a P j + act a Q j := by
  unfold act; cases a.neg <;> cases a.refl <;> simp <;> omega

theorem act_zero (a : LEl) (j : Int) : act a (fun _ => 0) j = 0 := by
  unfold act; cases a.neg <;> cases a.refl <;> simp

theorem act_mul (a b : LEl) (P : Int → Int) (j : Int) :
    act (LEl.mul a b) P j = act a (act b P) j := by
  rcases a with ⟨n1, k1, r1⟩; rcases b with ⟨n2, k2, r2⟩
  cases n1 <;> cases n2 <;> cases r1 <;> cases r2 <;> simp [act, LEl.mul] <;>
    first | rfl | (congr 1; omega) | (congr 2; omega) | skip

theorem act_one (P : Int → Int) (j : Int) : act LEl.one P j = P j := by
  simp [act, LEl.one]

structure GEl where
  l : LEl
  P : Int → Int

namespace GEl
def mul (g g' : GEl) : GEl := ⟨LEl.mul g.l g'.l, fun j => g.P j + act g.l g'.P j⟩
def one : GEl := ⟨LEl.one, fun _ => 0⟩
def inv (g : GEl) : GEl := ⟨LEl.inv g.l, fun j => - act (LEl.inv g.l) g.P j⟩

theorem ext' {g g' : GEl} (h1 : g.l = g'.l) (h2 : ∀ j, g.P j = g'.P j) : g = g' := by
  rcases g with ⟨l, P⟩; rcases g' with ⟨l', P'⟩
  simp only at h1 h2; subst h1
  have : P = P' := funext h2
  subst this; rfl

theorem mul_assoc (a b c : GEl) : mul (mul a b) c = mul a (mul b c) := by
  apply ext'
  · exact LEl.mul_assoc _ _ _
  · intro j; simp only [mul]; rw [act_add, act_mul]; omega

theorem one_mul (a : GEl) : mul one a = a := by
  apply ext'
  · exact LEl.one_mul _
  · intro j; simp only [mul, one]; rw [act_one]; omega

theorem mul_one (a : GEl) : mul a one = a := by
  apply ext'
  · exact LEl.mul_one _
  · intro j; simp only [mul, one]; rw [act_zero]; omega

theorem mul_inv (a : GEl) : mul a (inv a) = one := by
  apply ext'
  · exact LEl.mul_inv _
  · intro j; simp only [mul, inv, one]
    have : act a.l (fun j => -act (LEl.inv a.l) a.P j) j = - act (LEl.mul a.l (LEl.inv a.l)) a.P j := by
      rw [act_mul]; unfold act; cases a.l.neg <;> cases a.l.refl <;> simp
    rw [this, LEl.mul_inv, act_one]; omega

theorem inv_mul (a : GEl) : mul (inv a) a = one := by
  apply ext'
  · exact LEl.inv_mul _
  · intro j; simp only [mul, inv, one]; omega
end GEl

/-! ## generators, words, word length -/

inductive Gen
  | x | y | h
deriving DecidableEq

/-- 1 − t⁻¹ -/
def omt (j : Int) : Int := if j = 0 then 1 else if j = -1 then -1 else 0

def gen : Gen → GEl
  | .x => ⟨⟨false, 0, true⟩, fun _ => 0⟩
  | .y => ⟨⟨true, 0, true⟩, fun _ => 0⟩
  | .h => ⟨⟨false, -1, true⟩, omt⟩

theorem gen_inv (s : Gen) : GEl.mul (gen s) (gen s) = GEl.one := by
  apply GEl.ext'
  · cases s <;> rfl
  · intro j; cases s <;> simp [GEl.mul, gen, GEl.one, act, omt] <;>
      (by_cases h1 : j = 0 <;> by_cases h2 : j = -1 <;> simp [h1, h2] <;>
        (try split) <;> (try split) <;> omega)

/-- the product g · s₁ ⋯ sₙ -/
def evalFrom (g : GEl) : List Gen → GEl
  | [] => g
  | s :: w => evalFrom (GEl.mul g (gen s)) w

/-- the element of G represented by a word -/
def eval (w : List Gen) : GEl := evalFrom GEl.one w

/-- g ∈ G -/
def InG (g : GEl) : Prop := ∃ w, eval w = g

/-- the word length of g ∈ G is n -/
def IsLen (g : GEl) (n : Nat) : Prop :=
  (∃ w, eval w = g ∧ w.length = n) ∧ ∀ w, eval w = g → n ≤ w.length

theorem evalFrom_append (g : GEl) (u v : List Gen) :
    evalFrom g (u ++ v) = evalFrom (evalFrom g u) v := by
  induction u generalizing g with
  | nil => rfl
  | cons s u ih => exact ih _

theorem evalFrom_mul (g : GEl) (w : List Gen) : evalFrom g w = GEl.mul g (eval w) := by
  induction w generalizing g with
  | nil => simp [evalFrom, eval]; exact (GEl.mul_one g).symm
  | cons s w ih =>
    show evalFrom (GEl.mul g (gen s)) w = GEl.mul g (evalFrom (GEl.mul GEl.one (gen s)) w)
    rw [ih, ih (GEl.mul GEl.one (gen s)), GEl.one_mul, GEl.mul_assoc]

theorem eval_append (u v : List Gen) : eval (u ++ v) = GEl.mul (eval u) (eval v) := by
  unfold eval; rw [evalFrom_append, evalFrom_mul]; rfl

theorem eval_reverse (w : List Gen) : eval w.reverse = GEl.inv (eval w) := by
  -- the generators are involutions
  have key : ∀ w : List Gen, GEl.mul (eval w) (eval w.reverse) = GEl.one := by
    intro w
    induction w with
    | nil => exact GEl.one_mul _
    | cons s w ih =>
      rw [List.reverse_cons, show s :: w = [s] ++ w from rfl, eval_append, eval_append,
        GEl.mul_assoc, ← GEl.mul_assoc (eval w), ih, GEl.one_mul]
      show GEl.mul (GEl.mul GEl.one (gen s)) (GEl.mul GEl.one (gen s)) = GEl.one
      rw [GEl.one_mul, gen_inv]
  have h := key w
  calc eval w.reverse = GEl.mul GEl.one (eval w.reverse) := (GEl.one_mul _).symm
    _ = GEl.mul (GEl.mul (GEl.inv (eval w)) (eval w)) (eval w.reverse) := by rw [GEl.inv_mul]
    _ = GEl.inv (eval w) := by rw [GEl.mul_assoc, h, GEl.mul_one]

/-! ## the walk and the charge lemma -/

/-- one step of the walk: right multiplication by a generator in L -/
def step (v : LEl) (s : Gen) : LEl := LEl.mul v (gen s).l

/-- end vertex of the walk -/
def endV (v : LEl) : List Gen → LEl
  | [] => v
  | s :: w => endV (step v s) w

/-- γ(ℓ) as a coefficient function: γ(εt^k) = εt^k, γ(εt^{k-1}σ) = -εt^k -/
def gam (v : LEl) (j : Int) : Int :=
  if v.refl then (if j = v.k + 1 then (if v.neg then 1 else -1) else 0)
  else (if j = v.k then (if v.neg then -1 else 1) else 0)

/-- A_w read from the vertex v -/
def charge (v : LEl) : List Gen → Int → Int
  | [] => fun _ => 0
  | s :: w => fun j => (if s = .h then gam v j else 0) + charge (step v s) w j

theorem charge_cons (v : LEl) (s : Gen) (w : List Gen) (j : Int) :
    charge v (s :: w) j = (if s = .h then gam v j else 0) + charge (step v s) w j := rfl

/-- multiplication by 1 − t⁻¹ -/
def Dop (A : Int → Int) (j : Int) : Int := A j - A (j + 1)

theorem act_omt (v : LEl) (j : Int) : act v omt j = gam v j - gam v (j + 1) := by
  rcases v with ⟨n, k, r⟩
  cases n <;> cases r <;> simp only [act, gam, omt] <;>
    (by_cases h1 : j = k <;> by_cases h2 : j = k - 1 <;> by_cases h3 : j = k + 1 <;>
      simp [h1, h2, h3] <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega)

/-- **Lemma lem:charge** -/
theorem evalFrom_spec (g : GEl) (w : List Gen) :
    (evalFrom g w).l = endV g.l w ∧ ∀ j, (evalFrom g w).P j = g.P j + Dop (charge g.l w) j := by
  induction w generalizing g with
  | nil => exact ⟨rfl, fun j => by simp [evalFrom, charge, Dop]⟩
  | cons s w ih =>
    obtain ⟨h1, h2⟩ := ih (GEl.mul g (gen s))
    refine ⟨h1, fun j => ?_⟩
    rw [show evalFrom g (s :: w) = evalFrom (GEl.mul g (gen s)) w from rfl, h2]
    show g.P j + act g.l (gen s).P j + Dop (charge (step g.l s) w) j = _
    simp only [Dop, charge_cons]
    cases s with
    | h => rw [if_pos rfl, if_pos rfl, show (gen .h).P = omt from rfl, act_omt]; omega
    | x => simp only [show (Gen.x = Gen.h) = False by simp, if_false]
           rw [show (gen .x).P = fun _ => 0 from rfl, act_zero]; omega
    | y => simp only [show (Gen.y = Gen.h) = False by simp, if_false]
           rw [show (gen .y).P = fun _ => 0 from rfl, act_zero]; omega

/-! ## translations -/

/-- τ_A = (1, (1 − t⁻¹) A) -/
def tau (A : Int → Int) : GEl := ⟨LEl.one, Dop A⟩

theorem Dop_inj {A B : Int → Int} (hA : FinSupp A) (hB : FinSupp B)
    (h : ∀ j, Dop A j = Dop B j) : ∀ j, A j = B j := by
  obtain ⟨N, hN⟩ := hA; obtain ⟨M, hM⟩ := hB
  have hstep : ∀ j, A j - B j = A (j + 1) - B (j + 1) := fun j => by
    have := h j; unfold Dop at this; omega
  have hshift : ∀ (n : Nat) j, A j - B j = A (j + n) - B (j + n) := by
    intro n; induction n with
    | zero => intro j; simp
    | succ n ih => intro j; rw [ih j, hstep (j + n)]; congr 2 <;> push_cast <;> omega
  intro j
  have h1 := hshift (N + M + j.natAbs + 1) j
  have hA0 : A (j + ((N + M + j.natAbs + 1 : Nat) : Int)) = 0 := by
    refine Classical.byContradiction fun hne => ?_
    have := hN _ hne; omega
  have hB0 : B (j + ((N + M + j.natAbs + 1 : Nat) : Int)) = 0 := by
    refine Classical.byContradiction fun hne => ?_
    have := hM _ hne; omega
  omega

theorem charge_fin (v : LEl) (w : List Gen) : FinSupp (charge v w) := by
  induction w generalizing v with
  | nil => exact ⟨0, fun k hk => absurd rfl hk⟩
  | cons s w ih =>
    obtain ⟨N, hN⟩ := ih (step v s)
    have hk : (step v s).k = v.k + (if v.refl then -(gen s).l.k else (gen s).l.k) := rfl
    refine ⟨N + v.k.natAbs + 2 + (step v s).k.natAbs, fun j hj => ?_⟩
    simp only [charge] at hj
    by_cases h1 : charge (step v s) w j = 0
    · rw [h1] at hj
      have : gam v j ≠ 0 := by
        intro h0; split at hj
        · exact hj (by rw [h0]; rfl)
        · exact hj rfl
      unfold gam at this
      split at this
      · split at this
        · omega
        · exact absurd rfl this
      · split at this
        · omega
        · exact absurd rfl this
    · have := hN j h1; omega

/-- a word represents the translation τ_A (A finitely supported) iff its walk from 1 is closed
and collects A -/
theorem eval_eq_tau {w : List Gen} {A : Int → Int} (hA : FinSupp A) :
    eval w = tau A ↔ endV LEl.one w = LEl.one ∧ ∀ j, charge LEl.one w j = A j := by
  obtain ⟨h1, h2⟩ := evalFrom_spec GEl.one w
  have h1' : (eval w).l = endV LEl.one w := h1
  have h2' : ∀ j, (eval w).P j = Dop (charge LEl.one w) j := fun j => by
    have := h2 j; have e : GEl.one.P j = 0 := rfl
    rw [e, Int.zero_add] at this; exact this
  constructor
  · intro h
    have hl : (eval w).l = LEl.one := by rw [h]; rfl
    refine ⟨by rw [← h1', hl], ?_⟩
    apply Dop_inj (charge_fin _ _) hA
    intro j
    have hp : (eval w).P j = Dop A j := by rw [h]; rfl
    rw [← hp, h2']
  · rintro ⟨he, hc⟩
    apply GEl.ext'
    · rw [h1', he]; rfl
    · intro j
      rw [h2' j]
      show Dop (charge LEl.one w) j = Dop A j
      unfold Dop; rw [hc j, hc (j + 1)]

end Dev
