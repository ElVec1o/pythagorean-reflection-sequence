import HTLL19

/-!
# HTLL23: from blocks to elementary statements (12 n + 30)

A `TM2.step` executes a whole statement block (`TM2.stepAux`).  Here a generic operation counter is defined:
* `Turing.TM2.Stmt.ops q` : the longest path through `q`, every constructor (push, peek, pop, load, branch, goto, halt)
  counted once;
* `Turing.TM2.stepAuxOps q v S` : the constructors actually executed by `stepAux q v S` (same recursion as `stepAux`);
* `Turing.TM2.runOps M n c` : the total over the first `n` steps of the run of `M` from `c`.

`LL.wordProblem_elementaryOps` : the machine of HTLL17 decides `w` in at most `2 |w| + 5` steps, executing at most
`12 |w| + 30` elementary statements in total.  The counter is our cost model (not Mathlib's): a reader checks the
12-line definition `stepAuxOps` against `stepAux`.  It does NOT give a one-tape or a binary-alphabet bound, and the
sharper hand count `6n + 3(|L|+|R|) + 14 <= 9n + 17` is not formalised.
-/

namespace Turing.TM2

variable {K : Type*} {Γ : K → Type*} {Λ σ : Type*}

/-- longest path of a statement, every constructor counted. -/
def Stmt.ops : Stmt Γ Λ σ → ℕ
  | .push _ _ q => q.ops + 1
  | .peek _ _ q => q.ops + 1
  | .pop _ _ q => q.ops + 1
  | .load _ q => q.ops + 1
  | .branch _ q₁ q₂ => max q₁.ops q₂.ops + 1
  | .goto _ => 1
  | .halt => 1

variable [DecidableEq K]

/-- number of constructors executed by `stepAux`. -/
def stepAuxOps : Stmt Γ Λ σ → σ → (∀ k, List (Γ k)) → ℕ
  | .push k f q, v, S => stepAuxOps q v (Function.update S k (f v :: S k)) + 1
  | .peek k f q, v, S => stepAuxOps q (f v (S k).head?) S + 1
  | .pop k f q, v, S => stepAuxOps q (f v (S k).head?) (Function.update S k (S k).tail) + 1
  | .load a q, v, S => stepAuxOps q (a v) S + 1
  | .branch f q₁ q₂, v, S => cond (f v) (stepAuxOps q₁ v S) (stepAuxOps q₂ v S) + 1
  | .goto _, _, _ => 1
  | .halt, _, _ => 1

lemma stepAuxOps_le (q : Stmt Γ Λ σ) : ∀ (v : σ) (S : ∀ k, List (Γ k)), stepAuxOps q v S ≤ q.ops := by
  induction q with
  | push k f q ih => intro v S; simpa [stepAuxOps, Stmt.ops] using ih _ _
  | peek k f q ih => intro v S; simpa [stepAuxOps, Stmt.ops] using ih _ _
  | pop k f q ih => intro v S; simpa [stepAuxOps, Stmt.ops] using ih _ _
  | load a q ih => intro v S; simpa [stepAuxOps, Stmt.ops] using ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro v S
    simp only [stepAuxOps, Stmt.ops]
    cases f v
    · simp only [cond_false]; exact Nat.add_le_add_right (le_max_of_le_right (ih₂ v S)) 1
    · simp only [cond_true]; exact Nat.add_le_add_right (le_max_of_le_left (ih₁ v S)) 1
  | goto _ => intro v S; simp [stepAuxOps, Stmt.ops]
  | halt => intro v S; simp [stepAuxOps, Stmt.ops]

/-- total number of executed constructors over the first `n` steps from `c` (stops at the halt configuration). -/
def runOps (M : Λ → Stmt Γ Λ σ) : ℕ → Cfg Γ Λ σ → ℕ
  | 0, _ => 0
  | n + 1, ⟨none, _, _⟩ => 0
  | n + 1, ⟨some l, v, S⟩ => stepAuxOps (M l) v S + runOps M n (stepAux (M l) v S)

lemma runOps_le (M : Λ → Stmt Γ Λ σ) {B : ℕ} (hB : ∀ l, (M l).ops ≤ B) :
    ∀ (n : ℕ) (c : Cfg Γ Λ σ), runOps M n c ≤ n * B := by
  intro n
  induction n with
  | zero => intro c; simp [runOps]
  | succ n ih =>
    intro c
    rcases c with ⟨_ | l, v, S⟩
    · simp [runOps]
    · simp only [runOps]
      have h1 := (stepAuxOps_le (M l) v S).trans (hB l)
      have h2 := ih (stepAux (M l) v S)
      calc _ ≤ B + n * B := Nat.add_le_add h1 h2
        _ = (n + 1) * B := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

end Turing.TM2

namespace LL

open Turing Turing.TM2

variable {F : Type} [Group F] [DecidableEq F] [Fintype F]

lemma mProg_ops (l : ML) : (mProg F l).ops ≤ 6 := by
  cases l <;> simp [mProg, Stmt.ops]

theorem wordProblem_elementaryOps (w : List (Bool × F)) :
    ∃ k, Reach F k (mkCfg F (some ML.main) (mInit F) w [] [] [])
        (mkCfg F none (mInit F) [] [] [] [wordTrivial w]) ∧
      k ≤ 2 * w.length + 5 ∧
      runOps (mProg F) k (mkCfg F (some ML.main) (mInit F) w [] [] []) ≤ 12 * w.length + 30 := by
  have hr := run_exact w
  have hlen := runWP_len w ([], [(true, 1)])
  rw [wp_eq_wordTrivial] at hr
  simp only [List.length_cons, List.length_nil] at hlen
  refine ⟨_, hr, by omega, ?_⟩
  refine (runOps_le (mProg F) mProg_ops _ _).trans ?_
  have : (runWP w ([], [(true, 1)])).1.length + 1 + ((runWP w ([], [(true, 1)])).2.length + 1 +
      (1 + (w.length + 1))) ≤ 2 * w.length + 5 := by omega
  calc _ ≤ (2 * w.length + 5) * 6 := Nat.mul_le_mul_right 6 this
    _ = 12 * w.length + 30 := by omega

end LL

#print axioms LL.wordProblem_elementaryOps
#print axioms Turing.TM2.runOps_le
