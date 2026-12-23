import HTGM5
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Finite.Sum

/-!
# HTGM6: Proposition 6.2 (`prop:label`) — the word metric of `P_F = Γ ×_ℤ (F ≀ ℤ)` for `S_lab`

Model.  An element of `P_F` is a pair `(g, h)`: `g : HTGM1.G` a triple `(s, k, φ)` of `Γ` and `h : ℤ → F` a finitely
supported labelling of the edges.  The generators `S_lab = {(a, f b)^{±1}} ∪ {(ν, 1)}` act as in the paper:
`up f = (a, f b)` crosses the edge `k` upwards and multiplies `h_k` by `f`; `dn f = (a, f b)⁻¹` crosses the edge `k - 1`
downwards and multiplies `h_{k-1}` by `f⁻¹`; `nu` flips the mode.  `F` is any group (finiteness is used only in
`ball_finite`).

* `label_metric`: every element is the value of a word of length `ellL`, and of no shorter word.
* `ellL_refl`: the reflection of the line preserves the length (by mapping words).
* `ball_finite`: balls are finite when `F` is finite.
-/

namespace HTGM6

open HTGM1 HTGM4 HTGM5 Classical

/-- `P_F`: a triple of `Γ` and a finitely supported labelling of the edges -/
structure PL (F : Type) [Group F] where
  g : G
  h : Int → F
  fin : ∃ N : Nat, ∀ j : Int, ((N : Int) ≤ j ∨ j < -(N : Int)) → h j = 1

/-- the generating set `S_lab` -/
inductive GenL (F : Type)
  | up (f : F)
  | dn (f : F)
  | nu

variable {F : Type} [Group F]

theorem PL.ext' {p q : PL F} (hg : p.g = q.g) (hh : ∀ j, p.h j = q.h j) : p = q := by
  cases p; cases q
  simp only [PL.mk.injEq]
  exact ⟨hg, funext hh⟩

def GenL.inv : GenL F → GenL F
  | .up f => .dn f
  | .dn f => .up f
  | .nu => .nu

def oneL : PL F := ⟨one, fun _ => 1, ⟨0, fun _ _ => rfl⟩⟩

/-- right multiplication by a generator -/
def actL (p : PL F) : GenL F → PL F
  | .up f => ⟨actA p.g, fun j => if j = p.g.k then p.h j * f else p.h j, by
      obtain ⟨N, hN⟩ := p.fin
      refine ⟨N + p.g.k.natAbs + 1, fun j hj => ?_⟩
      show (if j = p.g.k then p.h j * f else p.h j) = 1
      rw [if_neg (by omega)]; exact hN j (by omega)⟩
  | .dn f => ⟨actAi p.g, fun j => if j = p.g.k - 1 then p.h j * f⁻¹ else p.h j, by
      obtain ⟨N, hN⟩ := p.fin
      refine ⟨N + p.g.k.natAbs + 2, fun j hj => ?_⟩
      show (if j = p.g.k - 1 then p.h j * f⁻¹ else p.h j) = 1
      rw [if_neg (by omega)]; exact hN j (by omega)⟩
  | .nu => ⟨actNu p.g, p.h, p.fin⟩

/-- value of a word, read left to right from the identity -/
def evalL (w : List (GenL F)) : PL F := w.foldl actL oneL

/-- the labelled edges -/
def lab (p : PL F) : Int → Prop := fun j => p.h j ≠ 1

/-- the right side of Proposition 6.2: `Σ_{j ∈ hull(g,h)} w(x_j) + V(g)` -/
noncomputable def ellL (p : PL F) : Nat := ellE p.g (lab p)

theorem supp_lab (p : PL F) : ∃ N, SuppP (lab p) N := by
  obtain ⟨N, hN⟩ := p.fin
  exact ⟨N, fun j hj h => h (hN j hj)⟩

theorem actL_inv (p : PL F) (γ : GenL F) : actL (actL p γ) γ.inv = p := by
  cases γ with
  | up f =>
    refine PL.ext' (act_inv p.g .a) (fun j => ?_)
    show (if j = p.g.k + 1 - 1 then (if j = p.g.k then p.h j * f else p.h j) * f⁻¹
      else (if j = p.g.k then p.h j * f else p.h j)) = p.h j
    by_cases hj : j = p.g.k
    · rw [if_pos (by omega), if_pos hj, mul_inv_cancel_right]
    · rw [if_neg (by omega), if_neg hj]
  | dn f =>
    refine PL.ext' (act_inv p.g .ai) (fun j => ?_)
    show (if j = p.g.k - 1 then (if j = p.g.k - 1 then p.h j * f⁻¹ else p.h j) * f
      else (if j = p.g.k - 1 then p.h j * f⁻¹ else p.h j)) = p.h j
    by_cases hj : j = p.g.k - 1
    · rw [if_pos hj, if_pos hj, inv_mul_cancel_right]
    · rw [if_neg hj, if_neg hj]
  | nu => exact PL.ext' (act_inv p.g .nu) (fun _ => rfl)

theorem ellL_one : ellL (oneL : PL F) = 0 := ellE_one (fun _ h => h rfl)

theorem ellL_act_le (p : PL F) (γ : GenL F) : ellL (actL p γ) ≤ ellL p + 1 := by
  cases γ with
  | up f =>
    refine ellE_A_le p.g (supp_lab p) (fun j hj => ?_)
    show (if j = p.g.k then p.h j * f else p.h j) ≠ 1 ↔ p.h j ≠ 1
    rw [if_neg hj]
  | dn f =>
    refine ellE_Ai_le p.g (supp_lab p) (fun j hj => ?_)
    show (if j = p.g.k - 1 then p.h j * f⁻¹ else p.h j) ≠ 1 ↔ p.h j ≠ 1
    rw [if_neg hj]
  | nu => exact ellE_Nu_le p.g (lab p)

/-- every element other than `1` has a neighbour with `ellL` one smaller -/
theorem descentL (p : PL F) (hp : p ≠ oneL) : ∃ γ : GenL F, ellL (actL p γ) + 1 = ellL p := by
  have hne : p.g ≠ one ∨ ∃ j, lab p j := by
    by_cases hg : p.g = one
    · right
      by_contra hno
      apply hp
      exact PL.ext' hg (fun j => by
        by_contra hj
        exact hno ⟨j, hj⟩)
    · exact Or.inl hg
  rcases descentE p.g (supp_lab p) hne with h | h | h
  · exact ⟨.nu, h⟩
  · refine ⟨.up (p.h p.g.k)⁻¹, ?_⟩
    refine Eq.trans (congrArg (· + 1) ?_) h
    show ellE (actA p.g) (lab (actL p (.up (p.h p.g.k)⁻¹))) = ellE (actA p.g) (clear (lab p) p.g.k)
    apply ellE_congr
    intro j
    show (if j = p.g.k then p.h j * (p.h p.g.k)⁻¹ else p.h j) ≠ 1 ↔ (p.h j ≠ 1 ∧ j ≠ p.g.k)
    by_cases hj : j = p.g.k
    · rw [if_pos hj, hj, mul_inv_cancel]
      exact ⟨fun h => absurd rfl h, fun h => absurd rfl h.2⟩
    · rw [if_neg hj]
      exact ⟨fun h => ⟨h, hj⟩, fun h => h.1⟩
  · refine ⟨.dn (p.h (p.g.k - 1)), ?_⟩
    refine Eq.trans (congrArg (· + 1) ?_) h
    show ellE (actAi p.g) (lab (actL p (.dn (p.h (p.g.k - 1))))) =
      ellE (actAi p.g) (clear (lab p) (p.g.k - 1))
    apply ellE_congr
    intro j
    show (if j = p.g.k - 1 then p.h j * (p.h (p.g.k - 1))⁻¹ else p.h j) ≠ 1 ↔ (p.h j ≠ 1 ∧ j ≠ p.g.k - 1)
    by_cases hj : j = p.g.k - 1
    · rw [if_pos hj, hj, mul_inv_cancel]
      exact ⟨fun h => absurd rfl h, fun h => absurd rfl h.2⟩
    · rw [if_neg hj]
      exact ⟨fun h => ⟨h, hj⟩, fun h => h.1⟩

theorem evalL_append (w : List (GenL F)) (γ : GenL F) : evalL (w ++ [γ]) = actL (evalL w) γ := by
  simp [evalL, List.foldl_append]

theorem ellL_foldl (w : List (GenL F)) : ∀ p : PL F, ellL (w.foldl actL p) ≤ ellL p + w.length := by
  induction w with
  | nil => intro p; simp
  | cons γ w ih =>
    intro p
    have h1 := ih (actL p γ)
    have h2 := ellL_act_le p γ
    simp only [List.foldl, List.length_cons]
    omega

/-- lower bound: every word for `p` has length at least `ellL p` -/
theorem ellL_le_length (w : List (GenL F)) : ellL (evalL w) ≤ w.length := by
  have := ellL_foldl w (oneL : PL F)
  rw [ellL_one] at this
  unfold evalL
  omega

theorem upperL : ∀ n : Nat, ∀ p : PL F, ellL p = n → ∃ w : List (GenL F), evalL w = p ∧ w.length = n := by
  intro n
  induction n with
  | zero =>
    intro p hp
    by_cases h1 : p = oneL
    · exact ⟨[], by rw [h1]; rfl, rfl⟩
    · obtain ⟨γ, hγ⟩ := descentL p h1
      omega
  | succ n ih =>
    intro p hp
    by_cases h1 : p = oneL
    · rw [h1, ellL_one] at hp; omega
    · obtain ⟨γ, hγ⟩ := descentL p h1
      obtain ⟨w, hw, hl⟩ := ih (actL p γ) (by omega)
      refine ⟨w ++ [γ.inv], ?_, ?_⟩
      · rw [evalL_append, hw, actL_inv]
      · simp [hl]

/-- **Proposition 6.2 (`prop:label`).**  `S_lab` generates `P_F`, and the word length of `(g, h)` is
`Σ_{j ∈ hull(g,h)} w(x_j) + V(g)`: a word of that length exists and no shorter word exists. -/
theorem label_metric (p : PL F) :
    (∃ w : List (GenL F), evalL w = p ∧ w.length = ellL p) ∧
    ∀ w : List (GenL F), evalL w = p → ellL p ≤ w.length :=
  ⟨upperL (ellL p) p rfl, fun w hw => hw ▸ ellL_le_length w⟩

/-! ### Reflection of the line -/

def reflG (g : G) : G where
  s := g.s
  k := -g.k
  φ := fun j => -g.φ (-1 - j)
  fin := by
    obtain ⟨N, hN⟩ := g.fin
    refine ⟨N + 1, fun j hj => ?_⟩
    show -g.φ (-1 - j) = 0
    rw [hN _ (by omega)]; rfl

/-- `(s, k, φ_j, h_j) ↦ (s, -k, -φ_{-1-j}, h_{-1-j})` -/
def reflL (p : PL F) : PL F := ⟨reflG p.g, fun j => p.h (-1 - j), by
  obtain ⟨N, hN⟩ := p.fin
  refine ⟨N + 1, fun j hj => ?_⟩
  show p.h (-1 - j) = 1
  exact hN _ (by omega)⟩

def swapL : GenL F → GenL F
  | .up f => .dn f⁻¹
  | .dn f => .up f⁻¹
  | .nu => .nu

theorem reflL_act (p : PL F) (γ : GenL F) : reflL (actL p γ) = actL (reflL p) (swapL γ) := by
  cases γ with
  | up f =>
    refine PL.ext' (G.ext' rfl ?_ (fun j => ?_)) (fun j => ?_)
    · show -(p.g.k + 1) = -p.g.k - 1; omega
    · show -(p.g.φ (-1 - j) + (if -1 - j = p.g.k then (bif p.g.s then 1 else 0) else 0)) =
        -p.g.φ (-1 - j) - (if j = -p.g.k - 1 then (bif p.g.s then 1 else 0) else 0)
      cases p.g.s <;> simp only [cond_true, cond_false] <;> (repeat' split) <;> omega
    · show (if -1 - j = p.g.k then p.h (-1 - j) * f else p.h (-1 - j)) =
        (if j = -p.g.k - 1 then p.h (-1 - j) * f⁻¹⁻¹ else p.h (-1 - j))
      rw [inv_inv]
      by_cases hj : j = -p.g.k - 1
      · rw [if_pos hj, if_pos (by omega)]
      · rw [if_neg hj, if_neg (by omega)]
  | dn f =>
    refine PL.ext' (G.ext' rfl ?_ (fun j => ?_)) (fun j => ?_)
    · show -(p.g.k - 1) = -p.g.k + 1; omega
    · show -(p.g.φ (-1 - j) - (if -1 - j = p.g.k - 1 then (bif p.g.s then 1 else 0) else 0)) =
        -p.g.φ (-1 - j) + (if j = -p.g.k then (bif p.g.s then 1 else 0) else 0)
      cases p.g.s <;> simp only [cond_true, cond_false] <;> (repeat' split) <;> omega
    · show (if -1 - j = p.g.k - 1 then p.h (-1 - j) * f⁻¹ else p.h (-1 - j)) =
        (if j = -p.g.k then p.h (-1 - j) * f⁻¹ else p.h (-1 - j))
      by_cases hj : j = -p.g.k
      · rw [if_pos hj, if_pos (by omega)]
      · rw [if_neg hj, if_neg (by omega)]
  | nu => exact PL.ext' (G.ext' rfl rfl (fun _ => rfl)) (fun _ => rfl)

theorem reflL_one : reflL (oneL : PL F) = oneL :=
  PL.ext' (G.ext' rfl (by show -(0 : Int) = 0; rfl) (fun j => by show -(0 : Int) = 0; rfl)) (fun _ => rfl)

theorem reflL_reflL (p : PL F) : reflL (reflL p) = p :=
  PL.ext' (G.ext' rfl (by show - -p.g.k = p.g.k; omega) (fun j => by
    show - -p.g.φ (-1 - (-1 - j)) = p.g.φ j
    rw [show -1 - (-1 - j) = j by omega]; omega)) (fun j => by
    show p.h (-1 - (-1 - j)) = p.h j
    rw [show -1 - (-1 - j) = j by omega])

theorem reflL_foldl (w : List (GenL F)) : ∀ p : PL F,
    reflL (w.foldl actL p) = (w.map swapL).foldl actL (reflL p) := by
  induction w with
  | nil => intro p; rfl
  | cons γ w ih =>
    intro p
    simp only [List.foldl, List.map_cons]
    rw [ih, reflL_act]

theorem ellL_refl_le (p : PL F) : ellL (reflL p) ≤ ellL p := by
  obtain ⟨w, hw, hl⟩ := (label_metric p).1
  have h1 : evalL (w.map swapL) = reflL p := by
    have := reflL_foldl w (oneL : PL F)
    rw [reflL_one] at this
    unfold evalL at hw ⊢
    rw [← this, hw]
  have h2 := ellL_le_length (w.map swapL)
  rw [h1, List.length_map, hl] at h2
  exact h2

/-- the reflection of the line preserves the word length -/
theorem ellL_refl (p : PL F) : ellL (reflL p) = ellL p := by
  have h1 := ellL_refl_le p
  have h2 := ellL_refl_le (reflL p)
  rw [reflL_reflL] at h2
  omega

/-! ### Finiteness of balls -/

instance [Finite F] : Finite (GenL F) :=
  Finite.of_surjective (fun x : F ⊕ F ⊕ Unit => match x with
    | .inl f => GenL.up f
    | .inr (.inl f) => GenL.dn f
    | .inr (.inr _) => GenL.nu) (by
      intro γ
      cases γ with
      | up f => exact ⟨.inl f, rfl⟩
      | dn f => exact ⟨.inr (.inl f), rfl⟩
      | nu => exact ⟨.inr (.inr ()), rfl⟩)

theorem ball_finite [Finite F] (n : ℕ) : {p : PL F | ellL p ≤ n}.Finite :=
  ((List.finite_length_le (GenL F) n).image evalL).subset (fun p hp => by
    obtain ⟨w, hw, hl⟩ := (label_metric p).1
    exact ⟨w, by show w.length ≤ n; rw [hl]; exact hp, hw⟩)

end HTGM6

#print axioms HTGM6.label_metric
#print axioms HTGM6.ellL_refl
#print axioms HTGM6.ball_finite
