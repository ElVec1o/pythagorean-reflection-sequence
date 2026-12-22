import HTGeoOgden
import HTGeoWord
import Mathlib.Tactic.FinCases

/-!
# HTGeoAut: a finite automaton for the words `W r`

States `some (b, s)`: block `b < 7`, `s` tells whether an `x` is due; `none` is the dead state.
`cnt j q w` counts the letters `h` read in block `j`.
-/

namespace HTGeo

open M3Port.Cayley

/-- States. -/
abbrev Q := Option (Fin 7 × Bool)

/-- Transitions. -/
def stp : Q → G3 → Q
  | some (b, false), .h => some (b, true)
  | some (b, true), .x => some (b, false)
  | some (b, false), .y => if h : b.val < 6 then some (⟨b.val + 1, by omega⟩, false) else none
  | _, _ => none

/-- The automaton of the words `W r`. -/
def M : DFA G3 Q := ⟨stp, some (0, false), {some (6, false)}⟩

/-- One for each `h` read in block `j`. -/
def cw (j : ℕ) : Q → G3 → ℕ
  | some (b, false), .h => if b.val = j then 1 else 0
  | _, _ => 0

theorem cw_le (j : ℕ) (q : Q) (a : G3) : cw j q a ≤ 1 := by
  unfold cw; split <;> try split_ifs
  all_goals omega

/-- Number of letters `h` read in block `j`. -/
abbrev cnt (j : ℕ) (q : Q) (w : List G3) : ℕ := wgt M (cw j) q w

theorem eval_none (w : List G3) : M.evalFrom none w = none := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [DFA.evalFrom_cons]; exact ih

/-- Blocks only increase, and letters are counted between the first and the last block. -/
theorem block (w : List G3) : ∀ (b b' : Fin 7) (s s' : Bool), M.evalFrom (some (b, s)) w = some (b', s') →
    b.val ≤ b'.val ∧ ∀ j, cnt j (some (b, s)) w ≠ 0 → b.val ≤ j ∧ j ≤ b'.val := by
  induction w with
  | nil =>
    intro b b' s s' h
    simp only [DFA.evalFrom_nil, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨le_refl _, fun j h => absurd rfl h⟩
  | cons a w ih =>
    intro b b' s s' h
    rw [DFA.evalFrom_cons] at h
    simp only [cnt, wgt]
    have dead : M.step (some (b, s)) a = none → False := fun e => by rw [e, eval_none] at h; cases h
    cases s <;> cases a
    · exact (dead rfl).elim
    · by_cases hb : b.val < 6
      · have e : M.step (some (b, false)) .y = some (⟨b.val + 1, by omega⟩, false) := by simp [M, stp, hb]
        rw [e] at h ⊢
        obtain ⟨h1, h2⟩ := ih _ _ _ _ h
        simp only at h1 h2
        refine ⟨by omega, fun j hj => ?_⟩
        have := h2 j (by simpa [cw] using hj)
        omega
      · exact (dead (by simp [M, stp, hb])).elim
    · have e : M.step (some (b, false)) .h = some (b, true) := rfl
      rw [e] at h ⊢
      obtain ⟨h1, h2⟩ := ih _ _ _ _ h
      refine ⟨h1, fun j hj => ?_⟩
      by_cases hbj : b.val = j
      · omega
      · exact h2 j (by simpa [cw, hbj] using hj)
    · have e : M.step (some (b, true)) .x = some (b, false) := rfl
      rw [e] at h ⊢
      obtain ⟨h1, h2⟩ := ih _ _ _ _ h
      exact ⟨h1, fun j hj => h2 j (by simpa [cw] using hj)⟩
    · exact (dead rfl).elim
    · exact (dead rfl).elim

theorem tailW_congr (k : ℕ) : ∀ (b : ℕ) (f f' : ℕ → ℕ), (∀ j, b ≤ j → f j = f' j) → tailW k b f = tailW k b f' := by
  induction k with
  | zero => intro b f f' h; simp only [tailW, h b le_rfl]
  | succ k ih =>
    intro b f f' h
    simp only [tailW, h b le_rfl, ih (b + 1) f f' (fun j hj => h j (by omega))]

theorem tailW_succ (k b : ℕ) (f f' : ℕ → ℕ) (h0 : f b = f' b + 1) (h : ∀ j, b < j → f j = f' j) :
    tailW k b f = .h :: .x :: tailW k b f' := by
  cases k with
  | zero => simp only [tailW, h0, R]
  | succ k =>
    simp only [tailW, h0, R, List.cons_append, tailW_congr k (b + 1) f f' (fun j hj => h j (by omega))]

/-- An accepted word is a word `W r`, with `r` its block counts. -/
theorem shape (n : ℕ) : ∀ (w : List G3), w.length ≤ n → ∀ (k : ℕ) (b : Fin 7), b.val + k = 6 →
    M.evalFrom (some (b, false)) w = some (6, false) → w = tailW k b.val (fun j => cnt j (some (b, false)) w) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hw k b hb h
    match w, hw, h with
    | [], _, h =>
      simp only [DFA.evalFrom_nil, Option.some.injEq, Prod.mk.injEq, and_true] at h
      subst h
      obtain rfl : k = 0 := by simpa using hb
      rfl
    | .x :: w, _, h => rw [DFA.evalFrom_cons, show M.step (some (b, false)) .x = none from rfl, eval_none] at h; cases h
    | .y :: w, hw, h =>
      by_cases hb6 : b.val < 6
      · have e : M.step (some (b, false)) .y = some (⟨b.val + 1, by omega⟩, false) := by simp [M, stp, hb6]
        obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        rw [DFA.evalFrom_cons, e] at h
        simp only [List.length_cons] at hw
        have h1 := ih w.length (by omega) w le_rfl k _ (by simp only; omega) h
        have hc : ∀ j, cnt j (some (b, false)) (.y :: w) = cnt j (some (⟨b.val + 1, by omega⟩, false)) w := by
          intro j; simp only [cnt, wgt, e, cw, Nat.zero_add]
        have h0 : cnt b.val (some (⟨b.val + 1, by omega⟩, false)) w = 0 := by
          by_contra hne
          have := (block w _ _ _ _ h).2 _ hne
          simp only at this; omega
        simp only [hc, tailW, h0, R, List.nil_append]
        exact congrArg _ h1
      · rw [DFA.evalFrom_cons, show M.step (some (b, false)) .y = none by simp [M, stp, hb6], eval_none] at h; cases h
    | [.h], _, h =>
      rw [DFA.evalFrom_singleton, show M.step (some (b, false)) .h = some (b, true) from rfl] at h; simp at h
    | .h :: .y :: w, _, h =>
      rw [DFA.evalFrom_cons, DFA.evalFrom_cons, show M.step (M.step (some (b, false)) .h) .y = none from rfl, eval_none] at h
      cases h
    | .h :: .h :: w, _, h =>
      rw [DFA.evalFrom_cons, DFA.evalFrom_cons, show M.step (M.step (some (b, false)) .h) .h = none from rfl, eval_none] at h
      cases h
    | .h :: .x :: w, hw, h =>
      rw [DFA.evalFrom_cons, DFA.evalFrom_cons, show M.step (M.step (some (b, false)) .h) .x = some (b, false) from rfl] at h
      simp only [List.length_cons] at hw
      have h1 := ih w.length (by omega) w le_rfl k b hb h
      have hc : ∀ j, cnt j (some (b, false)) (.h :: .x :: w) = (if b.val = j then 1 else 0) + cnt j (some (b, false)) w := by
        intro j
        simp only [cnt, wgt, show M.step (some (b, false)) .h = some (b, true) from rfl,
          show M.step (some (b, true)) .x = some (b, false) from rfl, cw, Nat.zero_add]
      rw [tailW_succ k b.val _ (fun j => cnt j (some (b, false)) w) (by simp only [hc, if_true]; omega)
        (fun j hj => by simp only [hc, if_neg (show ¬ b.val = j by omega), Nat.zero_add])]
      rw [← h1]

theorem eval_R (b : Fin 7) (n : ℕ) (w : List G3) :
    M.evalFrom (some (b, false)) (R n ++ w) = M.evalFrom (some (b, false)) w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [R, List.cons_append, DFA.evalFrom_cons]; exact ih

theorem cnt_R (j : ℕ) (b : Fin 7) (n : ℕ) (w : List G3) :
    cnt j (some (b, false)) (R n ++ w) = (if b.val = j then n else 0) + cnt j (some (b, false)) w := by
  induction n with
  | zero => simp [R]
  | succ n ih =>
    have : cnt j (some (b, false)) (R (n + 1) ++ w) =
        (if b.val = j then 1 else 0) + (0 + cnt j (some (b, false)) (R n ++ w)) := rfl
    rw [this, ih]; split_ifs <;> omega

theorem tail_spec (r : ℕ → ℕ) (k : ℕ) : ∀ b : Fin 7, b.val + k = 6 →
    M.evalFrom (some (b, false)) (tailW k b.val r) = some (6, false) ∧
      ∀ j, b.val ≤ j → j < 7 → cnt j (some (b, false)) (tailW k b.val r) = r j := by
  induction k with
  | zero =>
    intro b hb
    obtain rfl : b = 6 := Fin.ext (by simpa using hb)
    have e := eval_R 6 (r 6) []
    rw [List.append_nil] at e
    refine ⟨e, fun j h1 h2 => ?_⟩
    obtain rfl : j = 6 := by simp at h1; omega
    have := cnt_R 6 6 (r 6) []
    rw [List.append_nil] at this
    simpa [cnt, wgt] using this
  | succ k ih =>
    intro b hb
    have e : M.step (some (b, false)) .y = some (⟨b.val + 1, by omega⟩, false) := by
      simp [M, stp, show b.val < 6 by omega]
    obtain ⟨h1, h2⟩ := ih ⟨b.val + 1, by omega⟩ (by simp only; omega)
    simp only at h1 h2
    refine ⟨by rw [tailW, eval_R, DFA.evalFrom_cons, e]; exact h1, fun j hj hj7 => ?_⟩
    have hy : cnt j (some (b, false)) (.y :: tailW k (b.val + 1) r) =
        cnt j (some (⟨b.val + 1, by omega⟩, false)) (tailW k (b.val + 1) r) := by
      simp only [cnt, wgt, e, cw, Nat.zero_add]
    rw [tailW, cnt_R, hy]
    by_cases hbj : b.val = j
    · have h0 : cnt j (some (⟨b.val + 1, by omega⟩, false)) (tailW k (b.val + 1) r) = 0 := by
        by_contra hne
        have := (block _ _ _ _ _ h1).2 _ hne
        simp only at this; omega
      rw [if_pos hbj, h0, hbj]; rfl
    · rw [if_neg hbj, h2 j (by omega) hj7, Nat.zero_add]

theorem eval_W (r : ℕ → ℕ) : M.eval (W r) = some (6, false) := (tail_spec r 6 0 rfl).1
theorem cnt_W (r : ℕ → ℕ) {j : ℕ} (hj : j < 7) : cnt j M.start (W r) = r j :=
  (tail_spec r 6 0 rfl).2 j (Nat.zero_le _) hj

theorem shape_W {w : List G3} (h : M.eval w = some (6, false)) : w = W (fun j => cnt j M.start w) :=
  shape _ w le_rfl 6 0 rfl h

/-- A loop on a live state counts in one block only. -/
theorem loop_block {b : Fin 7} {s : Bool} {v : List G3} (h : M.evalFrom (some (b, s)) v = some (b, s)) {j : ℕ}
    (hj : j ≠ b.val) : cnt j (some (b, s)) v = 0 := by
  by_contra hne
  have := (block v _ _ _ _ h).2 j hne
  omega

/-- **Pumping a word `W r` along loops of the automaton**: `r` moves on a line, in at most two directions `b₁`, `b₂`. -/
theorem pump_W (r : ℕ → ℕ) {u v x y z : List G3} (hw : W r = u ++ v ++ x ++ y ++ z)
    (hv : M.evalFrom (M.eval u) v = M.eval u)
    (hy : M.evalFrom (M.eval (u ++ v ++ x)) y = M.eval (u ++ v ++ x)) :
    ∃ (P : ℕ → ℕ) (b₁ b₂ : ℕ), (∀ j, j ≠ b₁ → j ≠ b₂ → P j = 0) ∧ (∀ j < 7, P j ≤ r j) ∧
      (∀ j, P j = cnt j (M.eval u) v + cnt j (M.eval (u ++ v ++ x)) y) ∧
      ∀ s, ∃ r', u ++ rep v (s + 1) ++ x ++ rep y (s + 1) ++ z = W r' ∧ ∀ j < 7, r' j = r j + s * P j := by
  have hz := eval_W r
  rw [hw] at hz
  have app : ∀ a b : List G3, M.eval (a ++ b) = M.evalFrom (M.eval a) b := fun a b => M.evalFrom_of_append _ a b
  have ez : M.evalFrom (M.eval (u ++ v ++ x)) z = some (6, false) := by
    rw [app, app, hy] at hz; exact hz
  have ex : M.eval (u ++ v ++ x) = M.evalFrom (M.eval u) x := by rw [app, app, hv]
  have eu : ∀ i, M.eval (u ++ rep v i) = M.eval u := fun i => by rw [app, evalFrom_rep M hv]
  have eux : ∀ i, M.eval (u ++ rep v i ++ x) = M.eval (u ++ v ++ x) := fun i => by rw [app, eu, ex]
  have euy : ∀ i, M.eval (u ++ rep v i ++ x ++ rep y i) = M.eval (u ++ v ++ x) := fun i => by
    rw [app, eux, evalFrom_rep M hy]
  have cntapp : ∀ j (a b : List G3), cnt j M.start (a ++ b) = cnt j M.start a + cnt j (M.eval a) b :=
    fun j a b => wgt_append _ _ _ _ _
  have total : ∀ i j, cnt j M.start (u ++ rep v i ++ x ++ rep y i ++ z) =
      cnt j M.start u + i * cnt j (M.eval u) v + cnt j (M.eval u) x + i * cnt j (M.eval (u ++ v ++ x)) y +
        cnt j (M.eval (u ++ v ++ x)) z := by
    intro i j
    rw [cntapp, cntapp, cntapp, cntapp, euy, eux, eu]
    simp only [cnt, wgt_rep M _ hv, wgt_rep M _ hy]
  have one : u ++ rep v 1 ++ x ++ rep y 1 ++ z = W r := by simp [rep, hw]
  have hr : ∀ j < 7, r j = cnt j M.start u + cnt j (M.eval u) v + cnt j (M.eval u) x + cnt j (M.eval (u ++ v ++ x)) y +
        cnt j (M.eval (u ++ v ++ x)) z := by
    intro j hj
    rw [← cnt_W r hj, ← one, total, one_mul, one_mul]
  obtain ⟨⟨b₂, s₂⟩, h2⟩ : ∃ q, M.eval (u ++ v ++ x) = some q := by
    cases h : M.eval (u ++ v ++ x) with
    | none => rw [h, eval_none] at ez; cases ez
    | some q => exact ⟨q, rfl⟩
  obtain ⟨⟨b₁, s₁⟩, h1⟩ : ∃ q, M.eval u = some q := by
    cases h : M.eval u with
    | none => rw [ex, h, eval_none] at h2; cases h2
    | some q => exact ⟨q, rfl⟩
  refine ⟨fun j => cnt j (M.eval u) v + cnt j (M.eval (u ++ v ++ x)) y, b₁.val, b₂.val, ?_, ?_, fun _ => rfl, ?_⟩
  · intro j hj1 hj2
    rw [h1] at hv; rw [h2] at hy
    simp only [h1, h2, loop_block hv hj1, loop_block hy hj2]
  · intro j hj
    simp only [hr j hj]; omega
  · intro s
    refine ⟨_, shape_W ?_, fun j hj => ?_⟩
    · rw [app, euy, ez]
    · simp only [total, hr j hj]; ring

end HTGeo

#print axioms HTGeo.pump_W
