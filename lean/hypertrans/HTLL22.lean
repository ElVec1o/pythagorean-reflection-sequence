import HTLL19
import HTLL21

/-!
# HTLL22: independence of the finite generating set (substitution placed in the input encoding)

Generic part (no group content):
* `LL.WP g w` : is the word `w` over the letters of `g : α → G` trivial in `G`;
* `LL.WP_subst` : if `σ b` is a word over `α` whose product is `h b`, then `WP h w = WP g (w.flatMap σ)`;
* `LL.polyTime_precomp` : a `TM2ComputableInPolyTime` machine for `f` with encoding `id` yields, for any recoding
  `e : List β → List α`, a machine (the same `FinTM2`, the same polynomial) for `f ∘ e` with encoding `e`.

Group part:
* `LL.exists_subst` : if the letters of `g` generate `G` as a monoid, every finite family `h` is a letter-by-letter
  substitution `σ` of words over `g`, with a uniform length bound `m`;
* `LL.polyTime_anyGenerators` (capstone, any group) and `LL.wordProblem_anyGenerators` (for `F ≀ ℤ`).

WHAT IS CERTIFIED: the machine for `g` decides the word problem of `h` on the *recoded* input `w.flatMap σ`; the time
bound is the same polynomial in the recoded length, which is `≤ m * |w|`.  WHAT IS NOT: that a Turing machine computes
the recoding `w ↦ w.flatMap σ`.  In Mathlib's structure the recoding is the encoding `ea` and is not constrained.
-/

namespace LL

open Turing Polynomial

/-- word problem for the letters `g : α → G`. -/
noncomputable def WP {G α : Type*} [Monoid G] (g : α → G) (w : List α) : Bool :=
  open Classical in decide ((w.map g).prod = 1)

section generic

variable {G α β : Type*} [Monoid G]

theorem prod_flatMap (g : α → G) (h : β → G) (σ : β → List α) (hσ : ∀ b, ((σ b).map g).prod = h b)
    (w : List β) : ((w.flatMap σ).map g).prod = (w.map h).prod := by
  induction w with
  | nil => simp
  | cons b w ih => simp [List.flatMap_cons, List.map_append, List.prod_append, hσ b, ih]

theorem WP_subst (g : α → G) (h : β → G) (σ : β → List α) (hσ : ∀ b, ((σ b).map g).prod = h b)
    (w : List β) : WP h w = WP g (w.flatMap σ) := by
  unfold WP
  rw [prod_flatMap g h σ hσ w]

theorem length_flatMap_le (σ : β → List α) {m : ℕ} (hm : ∀ b, (σ b).length ≤ m) (w : List β) :
    (w.flatMap σ).length ≤ m * w.length := by
  induction w with
  | nil => simp
  | cons b w ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    exact (Nat.add_le_add (hm b) ih).trans
      (le_of_eq (by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]))

theorem exists_subst [Finite β] {g : α → G} (hg : Submonoid.closure (Set.range g) = ⊤) (h : β → G) :
    ∃ (σ : β → List α) (m : ℕ), (∀ b, ((σ b).map g).prod = h b) ∧ ∀ b, (σ b).length ≤ m := by
  have : ∀ b, ∃ l : List α, (l.map g).prod = h b := by
    intro b
    have hb : h b ∈ Submonoid.closure (Set.range g) := by rw [hg]; trivial
    refine Submonoid.closure_induction (motive := fun x _ => ∃ l : List α, (l.map g).prod = x)
      ?_ ⟨[], rfl⟩ ?_ hb
    · rintro x ⟨a, rfl⟩
      exact ⟨[a], by simp⟩
    · rintro x y - - ⟨l₁, h₁⟩ ⟨l₂, h₂⟩
      exact ⟨l₁ ++ l₂, by simp [h₁, h₂]⟩
  choose σ hσ using this
  have := Fintype.ofFinite β
  exact ⟨σ, Finset.univ.sup fun b => (σ b).length, hσ, fun b => Finset.le_sup (f := fun b => (σ b).length)
    (Finset.mem_univ b)⟩

end generic

theorem eval_mono_nat (P : Polynomial ℕ) {x y : ℕ} (hxy : x ≤ y) : P.eval x ≤ P.eval y := by
  simp only [Polynomial.eval_eq_sum, Polynomial.sum_def]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hxy i)

/-- precomposition of the encoding: the same machine and polynomial, now for `f ∘ e` on the recoded input. -/
def polyTime_precomp {A B I BΓ : Type} {eb : B → List BΓ} {f : List A → B}
    (c : TM2ComputableInPolyTime (fun w : List A => w) eb f) (e : I → List A)
    {f' : I → B} (hf : ∀ w, f (e w) = f' w) : TM2ComputableInPolyTime e eb f' :=
  { c.toTM2ComputableAux with
    time := c.time
    outputsFun := fun a => by rw [← hf a]; exact c.outputsFun (e a) }

/-- group-generic capstone: polynomial time for one finite letter family `g` generating `G` as a monoid gives, for
every finite family `h`, a substitution `σ` of bounded length and a machine (same `FinTM2`, same polynomial) deciding
`WP h` on the recoded input `w.flatMap σ`; the step bound on `w` is `c.time.eval (m * |w|)`. -/
theorem polyTime_anyGenerators {G α β BΓ : Type} [Monoid G] [Finite β] {g : α → G}
    (hg : Submonoid.closure (Set.range g) = ⊤) (h : β → G) {eb : Bool → List BΓ}
    {f : List α → Bool} (hf : ∀ w, f w = WP g w)
    (c : TM2ComputableInPolyTime (fun w : List α => w) eb f) :
    ∃ (σ : β → List α) (m : ℕ), (∀ b, ((σ b).map g).prod = h b) ∧ (∀ b, (σ b).length ≤ m) ∧
      ∃ c' : TM2ComputableInPolyTime (fun w : List β => w.flatMap σ) eb (WP h),
        c'.tm = c.tm ∧ c'.time = c.time ∧
        ∀ w : List β, (w.flatMap σ).length ≤ m * w.length ∧
          c'.time.eval (w.flatMap σ).length ≤ c.time.eval (m * w.length) := by
  obtain ⟨σ, m, hσ, hm⟩ := exists_subst hg h
  refine ⟨σ, m, hσ, hm, polyTime_precomp c (fun w : List β => w.flatMap σ)
    (fun w => ((hf _).trans (WP_subst g h σ hσ w).symm)), rfl, rfl, fun w => ?_⟩
  exact ⟨length_flatMap_le σ hm w, eval_mono_nat _ (length_flatMap_le σ hm w)⟩

/-- for a generating *set* of the group (closure as a subgroup), take the letters `T ⊕ T` (`t` and `t⁻¹`). -/
theorem monoid_closure_letters {G α : Type*} [Group G] {g : α → G} (hg : Subgroup.closure (Set.range g) = ⊤) :
    Submonoid.closure (Set.range (Sum.elim g fun a => (g a)⁻¹)) = ⊤ := by
  have h1 := Subgroup.closure_toSubmonoid (Set.range g)
  rw [hg] at h1
  have h2 : Set.range (Sum.elim g fun a => (g a)⁻¹) = Set.range g ∪ (Set.range g)⁻¹ := by
    ext x
    simp only [Set.mem_range, Set.mem_union, Set.mem_inv, Sum.exists, Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro (⟨a, rfl⟩ | ⟨a, rfl⟩)
      · exact Or.inl ⟨a, rfl⟩
      · exact Or.inr ⟨a, by simp⟩
    · rintro (⟨a, rfl⟩ | ⟨a, ha⟩)
      · exact Or.inl ⟨a, rfl⟩
      · exact Or.inr ⟨a, by rw [← inv_inv x, ← ha]⟩
  rw [h2, ← h1]; exact Subgroup.top_toSubmonoid

section Wreath

variable {F : Type} [Group F] [DecidableEq F] [Fintype F]

lemma WP_gen_eq (w : List (Bool × F)) : WP (gen : Bool × F → Wr F) w = wordTrivial w := by
  unfold WP wordTrivial; rfl

/-- any finite family `h` of elements of `F ≀ ℤ` (in particular any finite generating set) -/
theorem wordProblem_anyGenerators {β : Type} [Finite β] (h : β → Wr F) :
    ∃ (σ : β → List (Bool × F)) (m : ℕ), (∀ b, ((σ b).map gen).prod = h b) ∧ (∀ b, (σ b).length ≤ m) ∧
      ∃ c : TM2ComputableInPolyTime (fun w : List β => w.flatMap σ) (fun b : Bool => [b]) (WP h),
        c.time = 2 * X + 5 ∧
        ∀ w : List β, (w.flatMap σ).length ≤ m * w.length ∧
          c.time.eval (w.flatMap σ).length ≤ 2 * (m * w.length) + 5 := by
  obtain ⟨σ, m, hσ, hm, c', -, ht, hb⟩ :=
    polyTime_anyGenerators (gen_closure (F := F)) h (fun w => (WP_gen_eq w).symm)
      (wpComputable (F := F))
  have ht0 : (wpComputable (F := F)).time = 2 * X + 5 := rfl
  refine ⟨σ, m, hσ, hm, c', ht.trans ht0, fun w => ⟨(hb w).1, ?_⟩⟩
  have := (hb w).2
  rw [ht0] at this
  simpa using this

end Wreath

end LL

#print axioms LL.polyTime_anyGenerators
#print axioms LL.monoid_closure_letters
#print axioms LL.wordProblem_anyGenerators
