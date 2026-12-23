import HTLL16
import Mathlib.Computability.TuringMachine.Computable

/-!
# HTLL17: the two-stack Turing machine (Mathlib `Turing.FinTM2`) for the word problem of `F ≀ ℤ`

Stacks: `inp` (input, top = first letter), `left`, `right` (cells `(mark, lamp)`), `out` (one Boolean).
Labels: `main` (push the marked origin cell onto `right`), `loop` (one input letter per step),
`drR`, `drL` (drain the two cell stacks, checking all lamps are `1`, then output and halt).
This file: the machine and exact one-block step lemmas.  Nothing about running time yet (HTLL18).
-/

namespace LL

open Turing Turing.TM2

inductive MK | inp | left | right | out
  deriving DecidableEq

instance : Fintype MK := Fintype.ofList [MK.inp, MK.left, MK.right, MK.out]
  (by intro x; cases x <;> simp)

inductive ML | main | loop | drR | drL
  deriving DecidableEq

instance : Fintype ML := Fintype.ofList [ML.main, ML.loop, ML.drR, ML.drL]
  (by intro x; cases x <;> simp)

@[reducible] def MΓ (F : Type) : MK → Type
  | .inp => Bool × F
  | .left => Bool × F
  | .right => Bool × F
  | .out => Bool

/-- machine state: (current letter, popped cell, ok flag). -/
abbrev MS (F : Type) := Option (Bool × F) × Option (Bool × F) × Bool

section Machine

variable (F : Type) [Group F] [DecidableEq F]

def okUpd (ok : Bool) (c : Option (Bool × F)) : Bool :=
  ok && (c.map fun c => decide (c.2 = 1)).getD true

def mInit : MS F := (none, none, false)

open Turing.TM2.Stmt in
def mProg : ML → Stmt (MΓ F) ML (MS F)
  | .main => push MK.right (fun _ => ((true, 1) : Bool × F)) (goto fun _ => ML.loop)
  | .loop => pop MK.inp (fun s x => (x, s.2.1, s.2.2))
      (branch (fun s => s.1.isNone)
        (peek MK.right (fun s c => (s.1, s.2.1, (c.map Prod.fst).getD false)) (goto fun _ => ML.drR))
        (branch (fun s => (s.1.getD (false, 1)).1)
          (pop MK.right (fun s c => (s.1, c, s.2.2))
            (push MK.left
              (fun s => ((s.2.1.getD (false, 1)).1, (s.2.1.getD (false, 1)).2 * (s.1.getD (false, 1)).2))
              (goto fun _ => ML.loop)))
          (pop MK.left (fun s c => (s.1, c, s.2.2))
            (push MK.right
              (fun s => ((s.2.1.getD (false, 1)).1, (s.2.1.getD (false, 1)).2 * ((s.1.getD (false, 1)).2)⁻¹))
              (goto fun _ => ML.loop)))))
  | .drR => pop MK.right (fun s c => (s.1, c, okUpd F s.2.2 c))
      (branch (fun s => s.2.1.isNone) (goto fun _ => ML.drL) (goto fun _ => ML.drR))
  | .drL => pop MK.left (fun s c => (s.1, c, okUpd F s.2.2 c))
      (branch (fun s => s.2.1.isNone)
        (push MK.out (fun s => s.2.2) (load (fun _ => mInit F) halt))
        (goto fun _ => ML.drL))

variable [Fintype F]

def wpTM : FinTM2 where
  K := MK
  k₀ := MK.inp
  k₁ := MK.out
  Γ := MΓ F
  Λ := ML
  main := ML.main
  σ := MS F
  initialState := mInit F
  m := mProg F
  Γk₀Fin := inferInstanceAs (Fintype (Bool × F))

def mkStk (I L R : List (Bool × F)) (O : List Bool) : ∀ k : MK, List (MΓ F k)
  | .inp => I
  | .left => L
  | .right => R
  | .out => O

def mkCfg (l : Option ML) (s : MS F) (I L R : List (Bool × F)) (O : List Bool) : (wpTM F).Cfg :=
  ⟨l, s, mkStk F I L R O⟩

def Reach (k : ℕ) (a b : (wpTM F).Cfg) : Prop :=
  (flip bind (wpTM F).step)^[k] (some a) = some b

variable {F}

lemma Reach.refl (a : (wpTM F).Cfg) : Reach F 0 a a := rfl

lemma Reach.trans {k₁ k₂ : ℕ} {a b c : (wpTM F).Cfg} (h₁ : Reach F k₁ a b) (h₂ : Reach F k₂ b c) :
    Reach F (k₂ + k₁) a c := by
  unfold Reach at *
  rw [Function.iterate_add_apply, h₁, h₂]

lemma Reach.one {a b : (wpTM F).Cfg} (h : (wpTM F).step a = some b) : Reach F 1 a b := by
  unfold Reach
  rw [Function.iterate_one]
  simp only [flip, Option.bind_some]
  exact h

lemma upd_inp {_ : DecidableEq MK} (I L R O I') : Function.update (mkStk F I L R O) MK.inp I' = mkStk F I' L R O := by
  funext k; cases k <;> simp [mkStk, Function.update]
lemma upd_left {_ : DecidableEq MK} (I L R O L') : Function.update (mkStk F I L R O) MK.left L' = mkStk F I L' R O := by
  funext k; cases k <;> simp [mkStk, Function.update]
lemma upd_right {_ : DecidableEq MK} (I L R O R') : Function.update (mkStk F I L R O) MK.right R' = mkStk F I L R' O := by
  funext k; cases k <;> simp [mkStk, Function.update]
lemma upd_out {_ : DecidableEq MK} (I L R O O') : Function.update (mkStk F I L R O) MK.out O' = mkStk F I L R O' := by
  funext k; cases k <;> simp [mkStk, Function.update]

macro "mstep" : tactic =>
  `(tactic| (simp [mkCfg, wpTM, mProg, TM2.step, TM2.stepAux, upd_inp, upd_left, upd_right, upd_out,
      mkStk, okUpd, stepWP] <;> first | rfl | skip))

lemma step_main (s : MS F) (I L R O) :
    (wpTM F).step (mkCfg F (some ML.main) s I L R O) =
      some (mkCfg F (some ML.loop) s I L ((true, 1) :: R) O) := by
  mstep

lemma step_loop_end (s : MS F) (L R O) :
    (wpTM F).step (mkCfg F (some ML.loop) s [] L R O) =
      some (mkCfg F (some ML.drR) (none, s.2.1, (R.head?.map Prod.fst).getD false) [] L R O) := by
  mstep

lemma step_loop (s : MS F) (x : Bool × F) (I' L R O) :
    (wpTM F).step (mkCfg F (some ML.loop) s (x :: I') L R O) =
      some (mkCfg F (some ML.loop) (some x, (if x.1 then R.head? else L.head?), s.2.2) I'
        (stepWP x (L, R)).1 (stepWP x (L, R)).2 O) := by
  obtain ⟨b, f⟩ := x
  cases b <;> mstep

lemma step_drR_cons (s : MS F) (I L c R O) :
    (wpTM F).step (mkCfg F (some ML.drR) s I L (c :: R) O) =
      some (mkCfg F (some ML.drR) (s.1, some c, s.2.2 && decide (c.2 = 1)) I L R O) := by
  mstep

lemma step_drR_nil (s : MS F) (I L O) :
    (wpTM F).step (mkCfg F (some ML.drR) s I L [] O) =
      some (mkCfg F (some ML.drL) (s.1, none, s.2.2) I L [] O) := by
  mstep

lemma step_drL_cons (s : MS F) (I c L R O) :
    (wpTM F).step (mkCfg F (some ML.drL) s I (c :: L) R O) =
      some (mkCfg F (some ML.drL) (s.1, some c, s.2.2 && decide (c.2 = 1)) I L R O) := by
  mstep

lemma step_drL_nil (s : MS F) (I R O) :
    (wpTM F).step (mkCfg F (some ML.drL) s I [] R O) =
      some (mkCfg F none (mInit F) I [] R (s.2.2 :: O)) := by
  mstep

end Machine

end LL
