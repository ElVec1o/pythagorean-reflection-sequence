/-
BodartExamples.lean  --  Mathlib-free (Lean core v4.13.0).  Imports BodartBox.

lamplighter_q35.tex, Remark `rem:ex` (the combinatorial statements only):
  * `r_empty`  : for I = ∅ every (A,p) is rigid, so r_∅(n) = σ(n) (the lamplighter sphere):
                 R_∅ is the sphere series of C_2 ≀ Z;
  * `rigid_full_le_one` : for I = Z \ {0} a rigid set has at most one element.
The closed rational forms displayed in the remark are NOT formalised.
-/
import BodartBox

namespace BodartExamples
open BodartQ35 BodartBox

theorem r_empty (n : Nat) : r (fun _ => false) n = sphereL n := by
  unfold r sphereL
  apply List.countP_congr
  intro x _
  simp only [decide_eq_true_eq]
  exact ⟨fun h => h.1, fun h => ⟨h, example_rigid_empty x.1 x.2⟩⟩

/-- I = Z \ {0} -/
def Ifull : Int → Bool := fun d => d != 0

theorem CR_cons (I : Int → Bool) (x : Int) (xs : List Int) (i : Int) :
    CR I (x :: xs) i = ind (decide (i < x) && I (x - i)) + CR I xs i := rfl

/-- I = Z \ {0}: a rigid set has at most one element -/
theorem rigid_full_le_one : ∀ B : List Int, Sorted B → RigidSet Ifull B → B.length ≤ 1
  | [], _, _ => Nat.zero_le _
  | x :: xs, hs, hR => by
    have hs' := sorted_cons.1 hs
    -- xs is rigid: dropping the smallest element does not change c_R elsewhere
    have hR' : RigidSet Ifull xs := by
      intro i hi
      have := hR i (List.mem_cons_of_mem _ hi)
      have hxi := hs'.1 i hi
      have e : CR Ifull (x :: xs) i = CR Ifull xs i := by
        rw [CR_cons, ind_false (show ¬ i < x by omega), Nat.zero_add]
      rwa [e] at this
    have ih := rigid_full_le_one xs hs'.2 hR'
    -- c_R(x) = |xs| must be even
    have hx := hR x (List.mem_cons_self _ _)
    have e : CR Ifull (x :: xs) x = xs.length := by
      rw [CR_cons, ind_false (Int.lt_irrefl x), Nat.zero_add]
      unfold CR
      rw [ssum_congr (g := fun _ => 1) (fun j hj => by
        have := hs'.1 j hj
        have h1 : decide (x < j) = true := decide_eq_true this
        have h2 : Ifull (j - x) = true := by simp [Ifull]; omega
        rw [h1, h2]; rfl), ssum_one]
    rw [e] at hx
    simp only [List.length_cons]
    omega

end BodartExamples
