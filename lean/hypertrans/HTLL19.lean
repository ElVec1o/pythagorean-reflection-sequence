import HTLL18

/-!
# HTLL19: the word problem of `F ≀ ℤ` is decided by a Mathlib `TM2ComputableInPolyTime` machine

Input: the word `w : List (Bool × F)` itself (generator labels, `(true, f) ↦ f t`, `(false, f) ↦ (f t)⁻¹`), one stack
symbol per letter.  Output: the one-element list `[b]`, `b = true` iff `(w.map gen).prod = 1`.
The step bound is `2 * |w| + 5`, where a step is one `Turing.TM2.step` (one whole statement block).
-/

namespace LL

open Turing Polynomial

/-- the word problem: is the word trivial in `F ≀ ℤ`? -/
noncomputable def wordTrivial {F : Type*} [Group F] (w : List (Bool × F)) : Bool :=
  open Classical in decide ((w.map gen).prod = 1)

section

variable {F : Type} [Group F] [DecidableEq F] [Fintype F]

lemma wp_eq_wordTrivial (w : List (Bool × F)) : wp w = wordTrivial w := by
  rw [Bool.eq_iff_iff]
  simp only [wordTrivial, decide_eq_true_eq]
  exact wp_correct w

lemma initList_eq (w : List (Bool × F)) :
    initList (wpTM F) w = mkCfg F (some ML.main) (mInit F) w [] [] [] := by
  unfold initList mkCfg
  congr 1
  funext k
  cases k <;> simp [mkStk, wpTM]

lemma haltList_eq (b : Bool) :
    haltList (wpTM F) [b] = mkCfg F none (mInit F) [] [] [] [b] := by
  unfold haltList mkCfg
  congr 1
  funext k
  cases k <;> simp [mkStk, wpTM]

/-- the machine: `TM2ComputableInPolyTime` with time polynomial `2 X + 5`. -/
noncomputable def wpComputable : TM2ComputableInPolyTime
    (fun w : List (Bool × F) => w) (fun b : Bool => [b]) (wordTrivial (F := F)) where
  tm := wpTM F
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := 2 * X + 5
  outputsFun w := by
    have hr := run_exact w
    have hlen := runWP_len w ([], [(true, 1)])
    rw [wp_eq_wordTrivial] at hr
    have e1 : List.map (Equiv.refl ((wpTM F).Γ (wpTM F).k₀)).invFun w = w := by simp
    have e2 : List.map (Equiv.refl ((wpTM F).Γ (wpTM F).k₁)).invFun [wordTrivial w] = [wordTrivial w] := rfl
    have hr' : (flip bind (wpTM F).step)^[(runWP w ([], [(true, 1)])).1.length + 1 +
        ((runWP w ([], [(true, 1)])).2.length + 1 + (1 + (w.length + 1)))] (some (initList (wpTM F) w)) =
        some (haltList (wpTM F) [wordTrivial w]) := by
      rw [initList_eq, haltList_eq]; exact hr
    unfold TM2OutputsInTime
    erw [e1, e2]
    simp only [Option.map_some]
    refine ⟨⟨_, hr'⟩, ?_⟩
    show _ ≤ _
    simp only [eval_add, eval_mul, eval_X, eval_ofNat]
    simp only [List.length_cons, List.length_nil] at hlen
    omega

end

end LL
