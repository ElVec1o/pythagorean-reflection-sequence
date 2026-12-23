import HTTM1
import Mathlib.Computability.TuringMachine.StackTuringMachine

/-!
# HTTM2: the TM2 -> TM1 simulation of Mathlib (`Turing.TM2to1`) with a step count

Mathlib proves `TM2to1.tr_respects` with `Reaches₁` (no count).  Here the hard tape lemma
`TM2to1.tr_respects_aux₂` is reused unchanged and the short counted lemmas are redone:
one TM2 block `M l` run on stacks of length at most `H` costs at most `1 + cost (M l) H` steps of the
one-tape machine `TM2to1.tr M`, where a stack action on stacks of length `<= H` costs `2 H + 3`
(go right `|S k| <= H` cells, 1 action step, back left `<= H + 1` cells, 1 step at the bottom).
-/

namespace HTM

open Turing Turing.TM2to1 StateTransition Function
open Turing.TM2to1.Λ'

theorem StepsTo.tail {σ : Type*} {f : σ → Option σ} {n : ℕ} {a b c : σ} (h : StepsTo f n a b)
    (h2 : f b = some c) : StepsTo f (n + 1) a c := by
  unfold StepsTo at *
  rw [Function.iterate_succ_apply', h]
  simpa [flip] using h2

section Defs

variable {K : Type*} {Γ : K → Type*} {Λ σ : Type*}

/-- maximal number of stack actions (`push`, `peek`, `pop`) on a path of a TM2 statement. -/
def acts : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => acts q + 1
  | .peek _ _ q => acts q + 1
  | .pop _ _ q => acts q + 1
  | .load _ q => acts q
  | .branch _ q₁ q₂ => max (acts q₁) (acts q₂)
  | .goto _ => 0
  | .halt => 0

/-- cost (in TM1 steps, dispatch step excluded) of a statement when every stack has length `<= H`
at its start; each stack action may lengthen a stack by 1. -/
def cost : TM2.Stmt Γ Λ σ → ℕ → ℕ
  | .push _ _ q, H => 2 * H + 3 + cost q (H + 1)
  | .peek _ _ q, H => 2 * H + 3 + cost q (H + 1)
  | .pop _ _ q, H => 2 * H + 3 + cost q (H + 1)
  | .load _ q, H => cost q H
  | .branch _ q₁ q₂, H => max (cost q₁ H) (cost q₂ H)
  | .goto _, _ => 0
  | .halt, _ => 0

theorem acts_run {k : K} (o : StAct K Γ σ k) (q : TM2.Stmt Γ Λ σ) :
    acts (stRun o q) = acts q + 1 := by cases o <;> rfl

theorem cost_run {k : K} (o : StAct K Γ σ k) (q : TM2.Stmt Γ Λ σ) (H : ℕ) :
    cost (stRun o q) H = 2 * H + 3 + cost q (H + 1) := by cases o <;> rfl

end Defs

section Sim

variable {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}

theorem stepAux_len (q : TM2.Stmt Γ Λ σ) : ∀ (v : σ) (S : ∀ k, List (Γ k)) (H : ℕ),
    (∀ k, (S k).length ≤ H) → ∀ k, ((TM2.stepAux q v S).stk k).length ≤ H + acts q := by
  induction q with
  | push k' f q ih =>
    intro v S H hH k
    have := ih v (update S k' (f v :: S k')) (H + 1) (by
      intro j
      by_cases h : j = k'
      · subst h; simpa using hH j
      · rw [update_of_ne h]; have := hH j; omega) k
    simp only [TM2.stepAux, acts]; omega
  | peek k' f q ih =>
    intro v S H hH k
    have := ih (f v (S k').head?) S H hH k
    simp only [TM2.stepAux, acts]; omega
  | pop k' f q ih =>
    intro v S H hH k
    have := ih (f v (S k').head?) (update S k' (S k').tail) H (by
      intro j
      by_cases h : j = k'
      · subst h; simp; have := hH j; omega
      · rw [update_of_ne h]; exact hH j) k
    simp only [TM2.stepAux, acts]; omega
  | load a q ih =>
    intro v S H hH k
    simpa [TM2.stepAux, acts] using ih (a v) S H hH k
  | branch p q₁ q₂ ih₁ ih₂ =>
    intro v S H hH k
    have h1 := ih₁ v S H hH k
    have h2 := ih₂ v S H hH k
    simp only [TM2.stepAux, acts]
    cases p v <;> simp <;> omega
  | goto l => intro v S H hH k; simpa [TM2.stepAux, acts] using hH k
  | halt => intro v S H hH k; simpa [TM2.stepAux, acts] using hH k

variable (M : Λ → TM2.Stmt Γ Λ σ)

theorem aux₁_steps {k} (o : StAct K Γ σ k) (q : TM2.Stmt Γ Λ σ) (v : σ) {S : List (Γ k)}
    {L : ListBlank (∀ k, Option (Γ k))}
    (hL : L.map (proj k) = ListBlank.mk (S.map some).reverse) (n : ℕ) (H : n ≤ S.length) :
    StepsTo (TM1.step (tr M)) n ⟨some (go k o q), v, Tape.mk' ∅ (addBottom L)⟩
      ⟨some (go k o q), v, (Tape.move Dir.right)^[n] (Tape.mk' ∅ (addBottom L))⟩ := by
  induction n with
  | zero => exact StepsTo.refl _
  | succ n IH =>
    apply (IH (le_of_lt H)).tail
    rw [iterate_succ_apply']
    apply Option.mem_def.1
    simp only [TM1.step, TM1.stepAux, tr, Tape.mk'_nth_nat, Tape.move_right_n_head,
      addBottom_nth_snd, Option.mem_def]
    rw [stk_nth_val _ hL, List.getElem?_eq_getElem]
    · rfl
    · rwa [List.length_reverse]

theorem aux₃_steps {q : TM2.Stmt Γ Λ σ} {v : σ} {L : ListBlank (∀ k, Option (Γ k))} (n : ℕ) :
    StepsTo (TM1.step (tr M)) n ⟨some (ret q), v, (Tape.move Dir.right)^[n] (Tape.mk' ∅ (addBottom L))⟩
      ⟨some (ret q), v, Tape.mk' ∅ (addBottom L)⟩ := by
  induction n with
  | zero => exact StepsTo.refl _
  | succ n IH =>
    refine StepsTo.succ_left ?_ IH
    apply Option.mem_def.1
    simp only [Option.mem_def, TM1.step]
    rw [Option.some_inj, tr, TM1.stepAux, Tape.move_right_n_head, Tape.mk'_nth_nat,
      addBottom_nth_succ_fst, TM1.stepAux, iterate_succ', Function.comp_apply, Tape.move_right_left]
    rfl

end Sim

section Main

variable {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*} (M : Λ → TM2.Stmt Γ Λ σ)

/-- the statement of the counted simulation for one statement `q`, all starting data universally
quantified (the induction hypothesis of `aux_steps` and the claim of `stmt_steps`). -/
def StmtSim (q : TM2.Stmt Γ Λ σ) : Prop :=
  ∀ (v : σ) (S : ∀ k, List (Γ k)) (T : ListBlank (∀ k, Option (Γ k))) (H : ℕ),
    (∀ k, (S k).length ≤ H) →
    (∀ k, ListBlank.map (proj k) T = ListBlank.mk ((S k).map some).reverse) →
    ∃ (b : TM1.Cfg (Γ' K Γ) (Λ' K Γ Λ σ) σ) (m : ℕ),
      TrCfg (TM2.stepAux q v S) b ∧ m ≤ cost q H ∧
      StepsTo (TM1.step (tr M)) m (TM1.stepAux (trNormal q) v (Tape.mk' ∅ (addBottom T))) b

theorem aux_steps {q : TM2.Stmt Γ Λ σ} {k} (o : StAct K Γ σ k) (IH : StmtSim M q) :
    StmtSim M (stRun o q) := by
  intro v S T H hH hT
  simp only [trNormal_run, step_run, cost_run]
  have hgo := aux₁_steps M o q v (hT k) (S k).length le_rfl
  obtain ⟨T', hT', hrun⟩ := tr_respects_aux₂ (Λ := Λ)
    (q := TM1.Stmt.goto fun _ _ => Λ'.ret q) hT o
  have hlen : ∀ k', ((update S k (stWrite v (S k) o)) k').length ≤ H + 1 := by
    intro k'
    by_cases h : k' = k
    · subst h
      have := hH k'
      cases o <;> simp [stWrite] <;> omega
    · rw [update_of_ne h]; have := hH k'; omega
  have hstep : TM1.step (tr M)
      ⟨some (go k o q), v, (Tape.move Dir.right)^[(S k).length] (Tape.mk' ∅ (addBottom T))⟩ =
      some ⟨some (ret q), stVar v (S k) o,
        (Tape.move Dir.right)^[(stWrite v (S k) o).length] (Tape.mk' ∅ (addBottom T'))⟩ := by
    simp only [TM1.step]
    rw [tr, TM1.stepAux, Tape.move_right_n_head, Tape.mk'_nth_nat, addBottom_nth_snd,
      stk_nth_val _ (hT k), List.getElem?_eq_none (le_of_eq List.length_reverse),
      Option.isNone, cond, hrun, TM1.stepAux]
    simp only [update_self]
  have hret := aux₃_steps M (q := q) (v := stVar v (S k) o) (L := T') (stWrite v (S k) o).length
  have hfin : TM1.step (tr M) ⟨some (ret q), stVar v (S k) o, Tape.mk' ∅ (addBottom T')⟩ =
      some (TM1.stepAux (trNormal q) (stVar v (S k) o) (Tape.mk' ∅ (addBottom T'))) := by
    simp only [TM1.step]
    rw [tr, TM1.stepAux, Tape.mk'_head, addBottom_head_fst]
    rfl
  obtain ⟨b, m', gc, hm', hb⟩ := IH (stVar v (S k) o) _ T' (H + 1) hlen hT'
  refine ⟨b, (S k).length + 1 + (stWrite v (S k) o).length + 1 + m', gc, ?_, ?_⟩
  · have h1 := hH k
    have h2 := hlen k
    simp only [update_self] at h2
    omega
  · have h12 := (hgo.tail hstep)
    have h123 := h12.trans hret
    have h1234 := h123.tail hfin
    have h5 := h1234.trans hb
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h5

theorem stmt_steps (N : TM2.Stmt Γ Λ σ) : StmtSim M N := by
  induction N using stmtStRec with
  | run k s q IH => exact aux_steps M s IH
  | load a q IH =>
    intro v S T H hH hT
    obtain ⟨b, m, h1, h2, h3⟩ := IH (a v) S T H hH hT
    exact ⟨b, m, h1, h2, h3⟩
  | branch p q₁ q₂ IH₁ IH₂ =>
    intro v S T H hH hT
    cases e : p v
    · obtain ⟨b, m, h1, h2, h3⟩ := IH₂ v S T H hH hT
      refine ⟨b, m, ?_, ?_, ?_⟩
      · simpa [TM2.stepAux, e] using h1
      · simp only [cost]; exact h2.trans (le_max_right _ _)
      · simpa [TM2.stepAux, trNormal, TM1.stepAux, e] using h3
    · obtain ⟨b, m, h1, h2, h3⟩ := IH₁ v S T H hH hT
      refine ⟨b, m, ?_, ?_, ?_⟩
      · simpa [TM2.stepAux, e] using h1
      · simp only [cost]; exact h2.trans (le_max_left _ _)
      · simpa [TM2.stepAux, trNormal, TM1.stepAux, e] using h3
  | goto l =>
    intro v S T H hH hT
    exact ⟨_, 0, ⟨T, hT⟩, by simp [cost], StepsTo.refl _⟩
  | halt =>
    intro v S T H hH hT
    exact ⟨_, 0, ⟨T, hT⟩, by simp [cost], StepsTo.refl _⟩

/-- one TM2 step of block `M l` on stacks of length `<= H` is simulated by at most
`1 + cost (M l) H` steps of the one-tape machine. -/
theorem tr_respects_steps {c₁ : TM2.Cfg Γ Λ σ} {c₂ : TM1.Cfg (Γ' K Γ) (Λ' K Γ Λ σ) σ}
    (h : TrCfg c₁ c₂) {H : ℕ} (hH : ∀ k, (c₁.stk k).length ≤ H) {b₁ : TM2.Cfg Γ Λ σ}
    (hb : TM2.step M c₁ = some b₁) :
    ∃ (b₂ : TM1.Cfg (Γ' K Γ) (Λ' K Γ Λ σ) σ) (m : ℕ) (l : Λ), c₁.l = some l ∧ TrCfg b₁ b₂ ∧
      m ≤ 1 + cost (M l) H ∧ StepsTo (TM1.step (tr M)) m c₂ b₂ := by
  obtain @⟨- | l, v, S, L, hT⟩ := h
  · simp [TM2.step] at hb
  · simp only [TM2.step, Option.some.injEq] at hb
    subst hb
    obtain ⟨b, m, h1, h2, h3⟩ := stmt_steps M (M l) v S L H hH hT
    refine ⟨b, m + 1, l, rfl, h1, by omega, StepsTo.succ_left ?_ h3⟩
    rfl

variable {A : ℕ} (Bc : ℕ → ℕ)

/-- `n` TM2 steps from a configuration with stacks of length `<= H` are simulated in
at most `n * (1 + Bc (H + n * A))` steps of the one-tape machine, provided `Bc` is monotone,
bounds the cost of every block and every block has at most `A` stack actions. -/
theorem tr_steps (hmono : Monotone Bc) (hc : ∀ l H, cost (M l) H ≤ Bc H)
    (hA : ∀ l, acts (M l) ≤ A) :
    ∀ (n : ℕ) {a b : TM2.Cfg Γ Λ σ} {a₂ : TM1.Cfg (Γ' K Γ) (Λ' K Γ Λ σ) σ} {H : ℕ},
      TrCfg a a₂ → (∀ k, (a.stk k).length ≤ H) → StepsTo (TM2.step M) n a b →
      ∃ (b₂ : TM1.Cfg (Γ' K Γ) (Λ' K Γ Λ σ) σ) (m : ℕ), TrCfg b b₂ ∧
        m ≤ n * (1 + Bc (H + n * A)) ∧ StepsTo (TM1.step (tr M)) m a₂ b₂ := by
  intro n
  induction n with
  | zero =>
    intro a b a₂ H ha hH h
    have : a = b := Option.some.inj h
    subst this
    exact ⟨a₂, 0, ha, by simp, StepsTo.refl _⟩
  | succ n ih =>
    intro a b a₂ H ha hH h
    obtain ⟨a', hs, h'⟩ := h.cases
    obtain ⟨b₂, m₁, l, hl, ha', hm₁, hst₁⟩ := tr_respects_steps M ha hH hs
    have hlen : ∀ k, (a'.stk k).length ≤ H + A := by
      obtain ⟨l₀, v, S⟩ := a
      cases l₀ with
      | none => simp [TM2.step] at hs
      | some l₀ =>
        simp only [TM2.step, Option.some.injEq] at hs
        subst hs
        intro k
        have := stepAux_len (M l₀) v S H hH k
        have := hA l₀
        simp only at hl
        simp only [Option.some.injEq] at hl
        omega
    obtain ⟨c₂, m₂, hc₂, hm₂, hst₂⟩ := ih ha' hlen h'
    refine ⟨c₂, m₂ + m₁, hc₂, ?_, hst₁.trans hst₂⟩
    have e : H + A + n * A = H + (n + 1) * A := by rw [Nat.succ_mul]; omega
    rw [e] at hm₂
    have h1 : m₁ ≤ 1 + Bc (H + (n + 1) * A) := by
      have := hc l H
      have := hmono (show H ≤ H + (n + 1) * A by omega)
      omega
    calc m₂ + m₁ ≤ n * (1 + Bc (H + (n + 1) * A)) + (1 + Bc (H + (n + 1) * A)) := by omega
      _ = (n + 1) * (1 + Bc (H + (n + 1) * A)) := (Nat.succ_mul _ _).symm

end Main

end HTM
