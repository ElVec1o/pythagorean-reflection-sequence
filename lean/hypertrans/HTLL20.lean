import HTLL19
import HTLL15

/-!
# HTLL20: capstone `LL.cogrowth_ht_polyTime`

For every finite group `F ≠ 1` (in `Type`): (1) the word problem of `F ≀ ℤ` in the generators `{f t}^{±1}` is decided by a
Mathlib `Turing.TM2ComputableInPolyTime` machine, in at most `2 n + 5` steps on words of length `n` (a step = one
`TM2.step`, one statement block); (2) the cogrowth numbers count exactly the words accepted by that predicate;
(3) the cogrowth series is hypertranscendental (`LL.cogrowth_ht`).
-/

namespace LL

open Turing Polynomial

theorem wordProblem_linearTime (F : Type) [Group F] [Fintype F] [DecidableEq F] :
    ∃ c : TM2ComputableInPolyTime (fun w : List (Bool × F) => w) (fun b : Bool => [b])
      (wordTrivial (F := F)), c.time = 2 * X + 5 :=
  ⟨wpComputable, rfl⟩

theorem wordProblem_polyTime (F : Type) [Group F] [Fintype F] [DecidableEq F] :
    Nonempty (TM2ComputableInPolyTime (fun w : List (Bool × F) => w) (fun b : Bool => [b])
      (wordTrivial (F := F))) :=
  ⟨wpComputable⟩

theorem cogrowth_eq_wordTrivial (F : Type) [Group F] [Fintype F] [DecidableEq F] [DecidableEq (Wr F)]
    (n : ℕ) :
    cogrowth (S F) n =
      (Finset.univ.filter fun w : Fin n → Bool × F => wordTrivial (List.ofFn w) = true).card := by
  rw [cogrowth_eq]
  unfold cnt
  apply congrArg Finset.card
  ext w
  simp [wordTrivial, List.map_ofFn, Function.comp_def]

theorem cogrowth_ht_polyTime (F : Type) [Group F] [Fintype F] [DecidableEq F] [DecidableEq (Wr F)]
    [Nontrivial F] :
    Nonempty (TM2ComputableInPolyTime (fun w : List (Bool × F) => w) (fun b : Bool => [b])
      (wordTrivial (F := F))) ∧
    (∀ n, cogrowth (S F) n =
      (Finset.univ.filter fun w : Fin n → Bool × F => wordTrivial (List.ofFn w) = true).card) ∧
    HT.Hypertranscendental (PowerSeries.mk fun n => ((cogrowth (S F) n : ℕ) : ℂ)) :=
  ⟨wordProblem_polyTime F, cogrowth_eq_wordTrivial F, cogrowth_ht⟩

end LL

#print axioms LL.wordProblem_linearTime
#print axioms LL.cogrowth_eq_wordTrivial
#print axioms LL.cogrowth_ht_polyTime
