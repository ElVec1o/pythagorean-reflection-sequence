/-
M3Port/CayleyLength.lean
========================
flagship_note App. A, `ma:cor:cayley` (word length is Cayley length).

`W_gen` is the set of affine maps of `L = ℤ[t,t⁻¹]` that are products of the three
generators `x = Rx.act`, `y = Ry.act`, `h = Rh.act` (`RJPhi`).  It equals the submonoid of
`Function.End L` they generate (`Wgen_eq_closure`); since the generators are involutions
(`gen_invol`) every element has an inverse in `W_gen` (`evalW_reverse`), so it is the group
they generate.  The Cayley length of `f` is the least length of a word evaluating to `f`.

Main result: `cayleyLength_Phi : cayleyLength (Phi g).act = wordLength g` for EVERY `g`
(no reachability hypothesis needed).

No sorry, no native_decide, no axioms.
-/
import RJPhi

namespace M3Port.Cayley

open EltBridge EltBridge.Elt RJPhi LaurentPolynomial

/-- The three generator letters. -/
inductive G3 | x | y | h
  deriving DecidableEq, Fintype

/-- The generators as affine maps of `L`. -/
noncomputable def gen : G3 → (L → L)
  | .x => Rx.act
  | .y => Ry.act
  | .h => Rh.act

/-- The matching move on `Elt`. -/
noncomputable def step : G3 → Elt → Elt
  | .x => s1
  | .y => s2
  | .h => s3

theorem Phi_step (i : G3) (g : Elt) : (Phi (step i g)).act = (Phi g).act ∘ gen i := by
  cases i
  · exact intertwine_s1 g
  · exact intertwine_s2 g
  · exact intertwine_s3 g

theorem gen_step (i : G3) (g : Elt) : Gen g (step i g) := by
  cases i
  · exact Or.inl (SameElt.refl _)
  · exact Or.inr (Or.inl (SameElt.refl _))
  · exact Or.inr (Or.inr (SameElt.refl _))

theorem step_of_gen {a b : Elt} (H : Gen a b) : ∃ i, SameElt b (step i a) := by
  rcases H with h | h | h
  · exact ⟨.x, h⟩
  · exact ⟨.y, h⟩
  · exact ⟨.h, h⟩

theorem step_invol (i : G3) (g : Elt) : SameElt (step i (step i g)) g := by
  cases i
  · exact s1_involutive g
  · exact s2_involutive g
  · exact s3_involutive g

/-- `Phi` is a function of the element, not of the term. -/
theorem Phi_congr {g h : Elt} (H : SameElt g h) : Phi g = Phi h := by
  have hD : D g = D h := cf_ext fun i => by rw [D_apply, D_apply, H.2.2.2]
  unfold Phi
  rw [H.1, H.2.1, H.2.2.1, hD]

theorem Phi_one : (Phi one).act = id := by
  funext z
  simp [Aff.act, Phi, D, one, sig]

/-- The product `gen i₁ ∘ ⋯ ∘ gen iₙ` of a word. -/
noncomputable def evalW : List G3 → (L → L)
  | [] => id
  | i :: w => gen i ∘ evalW w

theorem evalW_append (u v : List G3) : evalW (u ++ v) = evalW u ∘ evalW v := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    show gen i ∘ evalW (u ++ v) = (gen i ∘ evalW u) ∘ evalW v
    rw [ih]; rfl

theorem evalW_concat (w : List G3) (i : G3) : evalW (w ++ [i]) = evalW w ∘ gen i := by
  rw [evalW_append]; rfl

/-- **`W_gen`**: the products of the generators `x, y, h`. -/
def Wgen : Set (L → L) := {f | ∃ w : List G3, evalW w = f}

/-- **Cayley length** with respect to `{x, y, h}`. -/
noncomputable def cayleyLength (f : L → L) : ℕ :=
  sInf {n | ∃ w : List G3, w.length = n ∧ evalW w = f}

theorem exists_word_cayleyLength {f : L → L} (hf : f ∈ Wgen) :
    ∃ w : List G3, w.length = cayleyLength f ∧ evalW w = f := by
  obtain ⟨w, hw⟩ := hf
  exact Nat.sInf_mem (s := {n | ∃ w : List G3, w.length = n ∧ evalW w = f}) ⟨_, w, rfl, hw⟩

/-! ### The generators are involutions; `W_gen` is the generated submonoid (= group) -/

theorem gen_invol (i : G3) : gen i ∘ gen i = id := by
  have h1 := Phi_step i (step i one)
  rw [Phi_step i one, Phi_one, Phi_congr (step_invol i one), Phi_one] at h1
  exact h1.symm

theorem evalW_reverse (w : List G3) : evalW w ∘ evalW w.reverse = id := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [List.reverse_cons, evalW_concat]
    show gen i ∘ (evalW w ∘ (evalW w.reverse ∘ gen i)) = id
    rw [← Function.comp_assoc (evalW w), ih, Function.id_comp, gen_invol]

theorem Wgen_inv {f : L → L} (hf : f ∈ Wgen) :
    ∃ f' ∈ Wgen, f ∘ f' = id ∧ f' ∘ f = id := by
  obtain ⟨w, rfl⟩ := hf
  refine ⟨evalW w.reverse, ⟨_, rfl⟩, evalW_reverse w, ?_⟩
  have := evalW_reverse w.reverse
  rwa [List.reverse_reverse] at this

theorem Wgen_eq_closure :
    Wgen = (Submonoid.closure (Set.range gen : Set (Function.End L)) : Set (Function.End L)) := by
  ext f
  constructor
  · rintro ⟨w, rfl⟩
    induction w with
    | nil =>
      have h1 := (Submonoid.closure (Set.range gen : Set (Function.End L))).one_mem
      exact h1
    | cons i w ih =>
      have hi : (gen i : Function.End L) ∈
          Submonoid.closure (Set.range gen : Set (Function.End L)) :=
        Submonoid.subset_closure ⟨i, rfl⟩
      have hm := (Submonoid.closure (Set.range gen : Set (Function.End L))).mul_mem hi ih
      exact hm
  · intro hf
    induction hf using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact ⟨[i], rfl⟩
    | one => exact ⟨[], rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨u, hu⟩ := hx
      obtain ⟨v, hv⟩ := hy
      exact ⟨u ++ v, by rw [evalW_append, hu, hv]; rfl⟩

/-! ### Words versus `Reaches` -/

/-- `Reaches n g` makes `Phi g` a product of `n` generators. -/
theorem word_of_reaches {n : ℕ} {g : Elt} (H : Reaches n g) :
    ∃ w : List G3, w.length = n ∧ evalW w = (Phi g).act := by
  induction H with
  | refl h1 => exact ⟨[], rfl, by rw [Phi_congr h1, Phi_one]; rfl⟩
  | @step n a b _ hgen ih =>
    obtain ⟨w, hl, he⟩ := ih
    obtain ⟨i, hi⟩ := step_of_gen hgen
    exact ⟨w ++ [i], by simp [hl], by rw [evalW_concat, he, Phi_congr hi, Phi_step]⟩

/-- The element reached by running a word from `one`. -/
noncomputable def runW (w : List G3) : Elt := w.foldl (fun g i => step i g) one

theorem runW_concat (w : List G3) (i : G3) : runW (w ++ [i]) = step i (runW w) := by
  simp [runW]

theorem runW_spec (w : List G3) :
    Reaches w.length (runW w) ∧ (Phi (runW w)).act = evalW w := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨Reaches.refl (SameElt.refl one), Phi_one⟩
  | append_singleton w i ih =>
    rw [runW_concat, List.length_append, List.length_singleton, Phi_step, ih.2,
      evalW_concat]
    exact ⟨Reaches.step ih.1 (gen_step i _), rfl⟩

/-- **`ma:cor:cayley`: word length is Cayley length.** -/
theorem cayleyLength_Phi (g : Elt) : cayleyLength (Phi g).act = wordLength g := by
  unfold cayleyLength wordLength
  congr 1
  ext n
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨w, rfl, hw⟩
    have hs := runW_spec w
    exact hs.1.congr (injective _ _ (hs.2.trans hw))
  · exact word_of_reaches

/-- A reachable element lies in `W_gen`. -/
theorem Phi_mem_of_reachable {g : Elt} (hg : Reachable g) : (Phi g).act ∈ Wgen := by
  obtain ⟨n, hn⟩ := hg
  obtain ⟨w, _, hw⟩ := word_of_reaches hn
  exact ⟨w, hw⟩

/-- Every element of `W_gen` is `Phi` of a reachable element. -/
theorem Wgen_eq_Phi {f : L → L} (hf : f ∈ Wgen) :
    ∃ g : Elt, Reachable g ∧ (Phi g).act = f := by
  obtain ⟨w, rfl⟩ := hf
  exact ⟨runW w, ⟨_, (runW_spec w).1⟩, (runW_spec w).2⟩

end M3Port.Cayley

#print axioms M3Port.Cayley.Phi_congr
#print axioms M3Port.Cayley.gen_invol
#print axioms M3Port.Cayley.Wgen_inv
#print axioms M3Port.Cayley.Wgen_eq_closure
#print axioms M3Port.Cayley.runW_spec
#print axioms M3Port.Cayley.cayleyLength_Phi
#print axioms M3Port.Cayley.Wgen_eq_Phi
