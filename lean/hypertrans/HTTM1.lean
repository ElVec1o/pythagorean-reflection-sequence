import Mathlib.Computability.TuringMachine.PostTuringMachine

/-!
# HTTM1: counted steps, and the TM1 -> TM0 translation with a step count

`HTM.StepsTo f n a b`: exactly `n` applications of the partial step function `f` lead from `a` to `b`.
Mathlib's `TM1to0.tr_respects` only gives `TransGen`; here each TM1 step is shown to cost at most
`mw (M l) + 1` steps of the TM0 machine `TM1to0.tr M` (TM0: every step is ONE move or ONE write).
-/

namespace HTM

open Turing StateTransition

section Steps

variable {σ : Type*} (f : σ → Option σ)

/-- exactly `n` steps of `f` from `a` end in `b` (same shape as `LL.Reach`). -/
def StepsTo (n : ℕ) (a b : σ) : Prop := (flip bind f)^[n] (some a) = some b

variable {f}

theorem StepsTo.refl (a : σ) : StepsTo f 0 a a := rfl

theorem StepsTo.trans {m n : ℕ} {a b c : σ} (h₁ : StepsTo f m a b) (h₂ : StepsTo f n b c) :
    StepsTo f (n + m) a c := by
  unfold StepsTo at *
  rw [Function.iterate_add_apply, h₁, h₂]

theorem StepsTo.single {a b : σ} (h : f a = some b) : StepsTo f 1 a b := by
  unfold StepsTo
  rw [Function.iterate_one]
  simpa [flip] using h

theorem StepsTo.succ_left {n : ℕ} {a a' b : σ} (h : f a = some a') (h' : StepsTo f n a' b) :
    StepsTo f (n + 1) a b := by
  have := (StepsTo.single h).trans h'
  simpa [Nat.add_comm] using this

theorem iterate_none (n : ℕ) : (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; simpa [flip] using ih

theorem StepsTo.cases {n : ℕ} {a b : σ} (h : StepsTo f (n + 1) a b) :
    ∃ a', f a = some a' ∧ StepsTo f n a' b := by
  unfold StepsTo at h
  rw [Function.iterate_succ_apply] at h
  change (flip bind f)^[n] (f a) = some b at h
  cases e : f a with
  | none =>
    rw [e, iterate_none] at h
    exact absurd h (by simp)
  | some a' =>
    rw [e] at h
    exact ⟨a', rfl, h⟩

/-- the first step only depends on `f a`. -/
theorem StepsTo.congr_first {n : ℕ} {a a' b : σ} (hf : f a = f a') (hn : 1 ≤ n)
    (h : StepsTo f n a' b) : StepsTo f n a b := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨c, hc, h'⟩ := h.cases
  exact StepsTo.succ_left (hf.trans hc) h'

end Steps

section TM1toTM0

variable {Γ : Type*} {Λ : Type*} [Inhabited Λ] {σ : Type*} [Inhabited σ]

/-- maximal number of `move`/`write` statements executed on a path of a TM1 statement. -/
def mw : TM1.Stmt Γ Λ σ → ℕ
  | .move _ q => mw q + 1
  | .write _ q => mw q + 1
  | .load _ q => mw q
  | .branch _ q₁ q₂ => max (mw q₁) (mw q₂)
  | .goto _ => 0
  | .halt => 0

variable [Inhabited Γ] (M : Λ → TM1.Stmt Γ Λ σ)

/-- one TM1 statement body, run inside the TM0 machine `TM1to0.tr M`, costs at most `mw q + 1` steps. -/
theorem trAux_steps (q : TM1.Stmt Γ Λ σ) : ∀ (v : σ) (T : Tape Γ),
    ∃ m, 1 ≤ m ∧ m ≤ mw q + 1 ∧
      StepsTo (TM0.step (TM1to0.tr M)) m ⟨(some q, v), T⟩ (TM1to0.trCfg M (TM1.stepAux q v T)) := by
  induction q with
  | move d q ih =>
    intro v T
    obtain ⟨m, hm1, hm, h⟩ := ih v (T.move d)
    refine ⟨m + 1, by omega, by simp only [mw]; omega, StepsTo.succ_left ?_ h⟩
    simp [TM0.step, TM1to0.tr, TM1to0.trAux]
  | write a q ih =>
    intro v T
    obtain ⟨m, hm1, hm, h⟩ := ih v (T.write (a T.1 v))
    refine ⟨m + 1, by omega, by simp only [mw]; omega, StepsTo.succ_left ?_ h⟩
    simp [TM0.step, TM1to0.tr, TM1to0.trAux]
  | load a q ih =>
    intro v T
    obtain ⟨m, hm1, hm, h⟩ := ih (a T.1 v) T
    refine ⟨m, hm1, by simp only [mw]; omega, ?_⟩
    have hf : TM0.step (TM1to0.tr M) ⟨(some (TM1.Stmt.load a q), v), T⟩ =
        TM0.step (TM1to0.tr M) ⟨(some q, a T.1 v), T⟩ := by
      simp [TM0.step, TM1to0.tr, TM1to0.trAux]
    exact StepsTo.congr_first hf hm1 h
  | branch p q₁ q₂ ih₁ ih₂ =>
    intro v T
    cases e : p T.1 v
    · obtain ⟨m, hm1, hm, h⟩ := ih₂ v T
      refine ⟨m, hm1, by simp only [mw]; omega, ?_⟩
      have hf : TM0.step (TM1to0.tr M) ⟨(some (TM1.Stmt.branch p q₁ q₂), v), T⟩ =
          TM0.step (TM1to0.tr M) ⟨(some q₂, v), T⟩ := by
        simp [TM0.step, TM1to0.tr, TM1to0.trAux, e]
      exact StepsTo.congr_first hf hm1 (by simpa [TM1.stepAux, e] using h)
    · obtain ⟨m, hm1, hm, h⟩ := ih₁ v T
      refine ⟨m, hm1, by simp only [mw]; omega, ?_⟩
      have hf : TM0.step (TM1to0.tr M) ⟨(some (TM1.Stmt.branch p q₁ q₂), v), T⟩ =
          TM0.step (TM1to0.tr M) ⟨(some q₁, v), T⟩ := by
        simp [TM0.step, TM1to0.tr, TM1to0.trAux, e]
      exact StepsTo.congr_first hf hm1 (by simpa [TM1.stepAux, e] using h)
  | goto l =>
    intro v T
    refine ⟨1, le_rfl, by simp [mw], StepsTo.single ?_⟩
    simp [TM0.step, TM1to0.tr, TM1to0.trAux, TM1.stepAux, TM1to0.trCfg, Tape.write_self]
  | halt =>
    intro v T
    refine ⟨1, le_rfl, by simp [mw], StepsTo.single ?_⟩
    simp [TM0.step, TM1to0.tr, TM1to0.trAux, TM1.stepAux, TM1to0.trCfg, Tape.write_self]

/-- TM1 -> TM0 with time: `n` TM1 steps cost at most `n * (B + 1)` TM0 steps when every statement
has at most `B` moves/writes on any path. -/
theorem tm1_to_tm0_steps {B : ℕ} (hB : ∀ l, mw (M l) ≤ B) :
    ∀ (n : ℕ) (c d : TM1.Cfg Γ Λ σ), StepsTo (TM1.step M) n c d →
      ∃ m, m ≤ n * (B + 1) ∧
        StepsTo (TM0.step (TM1to0.tr M)) m (TM1to0.trCfg M c) (TM1to0.trCfg M d) := by
  intro n
  induction n with
  | zero =>
    intro c d h
    have : c = d := by
      have h' : (some c : Option _) = some d := h
      exact Option.some.inj h'
    subst this
    exact ⟨0, by simp, StepsTo.refl _⟩
  | succ n ih =>
    intro c d h
    obtain ⟨c', hc, h'⟩ := h.cases
    obtain ⟨l, v, T⟩ := c
    cases l with
    | none => simp [TM1.step] at hc
    | some l =>
      simp only [TM1.step, Option.some.injEq] at hc
      subst hc
      obtain ⟨m₁, -, hm₁, h₁⟩ := trAux_steps M (M l) v T
      obtain ⟨m₂, hm₂, h₂⟩ := ih _ _ h'
      refine ⟨m₂ + m₁, ?_, h₁.trans h₂⟩
      have := hB l
      calc m₂ + m₁ ≤ n * (B + 1) + (B + 1) := by omega
        _ = (n + 1) * (B + 1) := (Nat.succ_mul n (B + 1)).symm

end TM1toTM0

end HTM
