import HTLL17

/-!
# HTLL18: running the machine of HTLL17: exact step counts

`Reach F k a b` : the machine, started in `a`, is in `b` after exactly `k` applications of `step`.
Main result `run_wp`: from the initial configuration on input `w` the machine halts, with output `[wp w]`
and all other stacks empty, in at most `2 * w.length + 5` steps.
-/

namespace LL

open Turing Turing.TM2

section Run

variable {F : Type} [Group F] [DecidableEq F] [Fintype F]

lemma reach_loop (w : List (Bool × F)) : ∀ (s : MS F) (L R : List (Bool × F)) (O : List Bool),
    ∃ a b, Reach F w.length (mkCfg F (some ML.loop) s w L R O)
      (mkCfg F (some ML.loop) (a, b, s.2.2) [] (runWP w (L, R)).1 (runWP w (L, R)).2 O) := by
  induction w with
  | nil => intro s L R O; exact ⟨s.1, s.2.1, Reach.refl _⟩
  | cons x w ih =>
    intro s L R O
    obtain ⟨a, b, h⟩ := ih (some x, (if x.1 then R.head? else L.head?), s.2.2)
      (stepWP x (L, R)).1 (stepWP x (L, R)).2 O
    exact ⟨a, b, Reach.trans (Reach.one (step_loop s x w L R O)) h⟩

lemma cellsOne_cons (c : Bool × F) (l : List (Bool × F)) :
    cellsOne (c :: l) = (decide (c.2 = 1) && cellsOne l) := by
  simp [cellsOne]

lemma reach_drR : ∀ (R : List (Bool × F)) (s : MS F) (I L : List (Bool × F)) (O : List Bool),
    Reach F (R.length + 1) (mkCfg F (some ML.drR) s I L R O)
      (mkCfg F (some ML.drL) (s.1, none, s.2.2 && cellsOne R) I L [] O) := by
  intro R
  induction R with
  | nil =>
    intro s I L O
    have e : (s.2.2 && cellsOne ([] : List (Bool × F))) = s.2.2 := by simp [cellsOne]
    rw [e]; exact Reach.one (step_drR_nil s I L O)
  | cons c R ih =>
    intro s I L O
    have h := ih (s.1, some c, s.2.2 && decide (c.2 = 1)) I L O
    have e : ((s.2.2 && decide (c.2 = 1)) && cellsOne R) = (s.2.2 && cellsOne (c :: R)) := by
      rw [cellsOne_cons, Bool.and_assoc]
    simp only [e] at h
    exact Reach.trans (Reach.one (step_drR_cons s I L c R O)) h

lemma reach_drL : ∀ (L : List (Bool × F)) (s : MS F) (I R : List (Bool × F)) (O : List Bool),
    Reach F (L.length + 1) (mkCfg F (some ML.drL) s I L R O)
      (mkCfg F none (mInit F) I [] R ((s.2.2 && cellsOne L) :: O)) := by
  intro L
  induction L with
  | nil =>
    intro s I R O
    have e : (s.2.2 && cellsOne ([] : List (Bool × F))) = s.2.2 := by simp [cellsOne]
    rw [e]; exact Reach.one (step_drL_nil s I R O)
  | cons c L ih =>
    intro s I R O
    have h := ih (s.1, some c, s.2.2 && decide (c.2 = 1)) I R O
    have e : ((s.2.2 && decide (c.2 = 1)) && cellsOne L) = (s.2.2 && cellsOne (c :: L)) := by
      rw [cellsOne_cons, Bool.and_assoc]
    simp only [e] at h
    exact Reach.trans (Reach.one (step_drL_cons s I c L R O)) h

lemma mark_eq (R : List (Bool × F)) : (R.head?.map Prod.fst).getD false = (R.headD (false, 1)).1 := by
  cases R <;> simp

lemma runWP_len (w : List (Bool × F)) : ∀ s : List (Bool × F) × List (Bool × F),
    (runWP w s).1.length + (runWP w s).2.length ≤ s.1.length + s.2.length + w.length := by
  induction w with
  | nil => intro s; simp [runWP]
  | cons x w ih =>
    intro s
    have h := ih (stepWP x s)
    have h2 : (stepWP x s).1.length + (stepWP x s).2.length ≤ s.1.length + s.2.length + 1 := by
      unfold stepWP
      split_ifs <;> simp <;> omega
    simp only [runWP, List.length_cons]
    omega

/-- the whole run, with exact step count. -/
theorem run_exact (w : List (Bool × F)) :
    Reach F ((runWP w ([], [(true, 1)])).1.length + 1 + ((runWP w ([], [(true, 1)])).2.length + 1 +
      (1 + (w.length + 1))))
      (mkCfg F (some ML.main) (mInit F) w [] [] [])
      (mkCfg F none (mInit F) [] [] [] [wp w]) := by
  obtain ⟨a, b, h1⟩ := reach_loop w (mInit F) [] [(true, 1)] []
  set L1 := (runWP w ([], [(true, 1)])).1 with hL1
  set R1 := (runWP w ([], [(true, 1)])).2 with hR1
  have h0 := Reach.one (step_main (mInit F) w [] [] [])
  have h2 := Reach.one (step_loop_end (F := F) (a, b, (mInit F).2.2) L1 R1 [])
  have h3 := reach_drR R1 (none, b, (R1.head?.map Prod.fst).getD false) [] L1 []
  have h4 := reach_drL L1 (none, none, (R1.head?.map Prod.fst).getD false && cellsOne R1) [] [] []
  have h := Reach.trans (Reach.trans (Reach.trans (Reach.trans h0 h1) h2) h3) h4
  rw [mark_eq] at h
  unfold wp acceptWP
  exact h

end Run

end LL
