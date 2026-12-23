import HTTM4

/-!
# HTTM5: reading the input from the head (input-convention corollary)

`TM2to1.trInit` writes the stack `w` reversed on the tape: starting at the head and going right, the
cells carry `w.reverse` (the first cell also carries the bottom mark).  So the word `u` read from the head
rightwards is `w = u.reverse`, and the machine decides `((u.reverse).map gen).prod = 1`, which is the word problem
of `u` with the two orientations of every letter exchanged (`flipL`).
-/

namespace LL

open Turing HTM

section

variable {F : Type} [Group F]

/-- exchange `f t` and `(f t)⁻¹` in a letter. -/
def flipL (x : Bool × F) : Bool × F := (!x.1, x.2)

lemma gen_flipL (x : Bool × F) : gen (flipL x) = (gen x)⁻¹ := by
  obtain ⟨b, f⟩ := x
  cases b <;> simp [gen, flipL]

theorem reverse_prod_eq (u : List (Bool × F)) :
    (u.reverse.map gen).prod = (((u.map flipL).map gen).prod)⁻¹ := by
  have h := List.prod_inv_reverse ((u.map flipL).map gen)
  simp only [List.map_map, Function.comp_def, gen_flipL, inv_inv, List.map_reverse] at h ⊢
  rw [h]

theorem wordTrivial_reverse (u : List (Bool × F)) :
    wordTrivial u.reverse = true ↔ ((u.map flipL).map gen).prod = 1 := by
  classical
  unfold wordTrivial
  rw [decide_eq_true_iff, reverse_prod_eq, inv_eq_one]

end

end LL

#print axioms LL.wordTrivial_reverse
