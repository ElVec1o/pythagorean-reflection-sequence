import HTLL1
import HTGM1
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.List.Induction

/-!
# HTWR1: the word metric of `Λ ≀ ℤ` for the standard generators, by hulls

`Λ` is a group with a subset `Y` and a function `N : Λ → ℕ` that behaves like the word length for `Y` (`Nrm Y N`).
`GY Y` is the subset of `Wr Λ = Λ ≀ ℤ` made of the elements of `Y`, placed at the origin, and of the two generators
`top`, `top⁻¹` of the top group.

A hull of `w` is an interval `[a, c]` containing `0`, the marker and all nontrivial lamps (`Hull`).  Its cost is
`∑_i N (λ_i) + 2 (c - a) - |pos|`.

* `lower`: a word of length `n` for `w` gives a hull of `w` of cost at most `n`.
* `upper`: a hull of `w` of cost `n` gives a word of length `n` for `w`.
-/

namespace HTWR

open LL (Wr)
open HTGM1 (fsum SuppNat fsum_point fsum_zero)

/-- `w` is a product of `n` elements of `S` -/
def Len {M : Type*} [Monoid M] (S : Set M) (w : M) (n : ℕ) : Prop :=
  ∃ xs : List M, (∀ y ∈ xs, y ∈ S) ∧ xs.prod = w ∧ xs.length = n

/-- `w` is a product of `n` elements of `S` and of no fewer -/
def IsLen {M : Type*} [Monoid M] (S : Set M) (w : M) (n : ℕ) : Prop := Len S w n ∧ ∀ m, Len S w m → n ≤ m

variable {Λ : Type*} [Group Λ]

/-- the properties of the word length `N` of `Λ` for `Y` that are used -/
structure Nrm (Y : Set Λ) (N : Λ → ℕ) : Prop where
  one : N 1 = 0
  up : ∀ x, ∀ y ∈ Y, N (x * y) ≤ N x + 1
  down : ∀ x, x ≠ 1 → ∃ x', ∃ y ∈ Y, x = x' * y ∧ N x' + 1 = N x

/-- the element `x` of the lamp group at the origin -/
def at0 (x : Λ) : Wr Λ := ⟨fun i => if i = 0 then x else 1, 0, by
  refine (Set.finite_singleton (0 : ℤ)).subset ?_
  intro i hi
  by_contra h
  simp only [Set.mem_singleton_iff] at h
  exact hi (by simp [h])⟩

/-- the generator of the top group -/
def top : Wr Λ := ⟨fun _ => 1, 1, by simp⟩

/-- the generating set: `Y` at the origin, and the generator of the top group with its inverse -/
def GY (Y : Set Λ) : Set (Wr Λ) := {g | (∃ y ∈ Y, g = at0 y) ∨ g = top ∨ g = top⁻¹}

/-- the sum of the lengths of the lamps -/
noncomputable def Sw (N : Λ → ℕ) (w : Wr Λ) : ℕ := fsum fun i => N (w.lamp i)

/-- `[a, c]` contains the origin, the marker and all nontrivial lamps -/
structure Hull (w : Wr Λ) (a c : ℤ) : Prop where
  a0 : a ≤ 0
  ap : a ≤ w.pos
  c0 : 0 ≤ c
  pc : w.pos ≤ c
  supp : ∀ i, w.lamp i ≠ 1 → a ≤ i ∧ i ≤ c

noncomputable def cost (N : Λ → ℕ) (w : Wr Λ) (a c : ℤ) : ℤ := (Sw N w : ℤ) + 2 * (c - a) - w.pos.natAbs

/-! ### Right multiplication by generators -/

theorem at0_lamp (w : Wr Λ) (y : Λ) (i : ℤ) :
    (w * at0 y).lamp i = if i = w.pos then w.lamp i * y else w.lamp i := by
  show w.lamp i * (if i - w.pos = 0 then y else 1) = _
  by_cases h : i = w.pos
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega), mul_one]

theorem at0_pos (w : Wr Λ) (y : Λ) : (w * at0 y).pos = w.pos := add_zero _

theorem top_lamp (w : Wr Λ) (i : ℤ) : (w * top).lamp i = w.lamp i := mul_one _

theorem topi_lamp (w : Wr Λ) (i : ℤ) : (w * top⁻¹).lamp i = w.lamp i := by
  show w.lamp i * (1 : Λ)⁻¹ = _
  rw [inv_one, mul_one]

theorem top_pos (w : Wr Λ) : (w * top).pos = w.pos + 1 := rfl

theorem topi_pos (w : Wr Λ) : (w * top⁻¹).pos = w.pos - 1 := rfl

theorem at0_cancel (w : Wr Λ) (y : Λ) : w * at0 y⁻¹ * at0 y = w := by
  refine Wr.ext (funext fun i => ?_) (by rw [at0_pos, at0_pos])
  rw [at0_lamp, at0_lamp, at0_pos]
  by_cases h : i = w.pos
  · rw [if_pos h, if_pos h, inv_mul_cancel_right]
  · rw [if_neg h, if_neg h]

/-! ### The sum of the lengths of the lamps -/

theorem supp_nat {N : Λ → ℕ} (h1 : N 1 = 0) (w : Wr Λ) : ∃ M, SuppNat (fun i => N (w.lamp i)) M := by
  obtain ⟨a, ha⟩ := w.fin.bddAbove
  obtain ⟨b, hb⟩ := w.fin.bddBelow
  refine ⟨a.natAbs + b.natAbs + 1, fun j hj => ?_⟩
  have : w.lamp j = 1 := by
    by_contra hne
    have h1 := ha (show j ∈ Function.mulSupport w.lamp from hne)
    have h2 := hb (show j ∈ Function.mulSupport w.lamp from hne)
    omega
  show N (w.lamp j) = 0
  rw [this, h1]

theorem Sw_point {N : Λ → ℕ} (h1 : N 1 = 0) {w w' : Wr Λ} (p : ℤ) (hoff : ∀ i, i ≠ p → w'.lamp i = w.lamp i) :
    Sw N w' + N (w.lamp p) = Sw N w + N (w'.lamp p) := by
  obtain ⟨M, hM⟩ := supp_nat h1 w
  obtain ⟨M', hM'⟩ := supp_nat h1 w'
  exact fsum_point hM hM' p (fun j hj => by
    show N (w.lamp j) = N (w'.lamp j)
    rw [hoff j hj])

theorem Sw_congr {N : Λ → ℕ} {w w' : Wr Λ} (h : ∀ i, w'.lamp i = w.lamp i) : Sw N w' = Sw N w :=
  congrArg fsum (funext fun i => congrArg N (h i))

theorem cost_nonneg {N : Λ → ℕ} {w : Wr Λ} {a c : ℤ} (h : Hull w a c) : 0 ≤ cost N w a c := by
  obtain ⟨h1, h2, h3, h4, _⟩ := h
  unfold cost
  omega

/-! ### Lower bound -/

variable {Y : Set Λ} {N : Λ → ℕ}

/-- one generator changes the cost of a suitable hull by at most `1` -/
theorem hull_step (hN : Nrm Y N) {w g : Wr Λ} {a c : ℤ} (h : Hull w a c) (hg : g ∈ GY Y) :
    ∃ a' c', Hull (w * g) a' c' ∧ cost N (w * g) a' c' ≤ cost N w a c + 1 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  rcases hg with ⟨y, hy, rfl⟩ | rfl | rfl
  · refine ⟨a, c, ⟨h1, by rw [at0_pos]; exact h2, h3, by rw [at0_pos]; exact h4, fun i hi => ?_⟩, ?_⟩
    · by_cases hp : i = w.pos
      · omega
      · rw [at0_lamp, if_neg hp] at hi
        exact h5 i hi
    · have e := Sw_point (N := N) hN.one (w := w) (w' := w * at0 y) w.pos
        (fun i hi => by rw [at0_lamp, if_neg hi])
      rw [at0_lamp, if_pos rfl] at e
      have := hN.up (w.lamp w.pos) y hy
      unfold cost
      rw [at0_pos]
      omega
  · have e : Sw N (w * top) = Sw N w := Sw_congr (top_lamp w)
    refine ⟨a, max c (w.pos + 1), ⟨h1, by rw [top_pos]; omega, by omega, by rw [top_pos]; omega,
      fun i hi => ?_⟩, ?_⟩
    · rw [top_lamp] at hi
      have := h5 i hi
      omega
    · unfold cost
      rw [e, top_pos]
      omega
  · have e : Sw N (w * top⁻¹) = Sw N w := Sw_congr (topi_lamp w)
    refine ⟨min a (w.pos - 1), c, ⟨by omega, by rw [topi_pos]; omega, h3, by rw [topi_pos]; omega,
      fun i hi => ?_⟩, ?_⟩
    · rw [topi_lamp] at hi
      have := h5 i hi
      omega
    · unfold cost
      rw [e, topi_pos]
      omega

/-- a word gives a hull of cost at most its length -/
theorem lower (hN : Nrm Y N) (xs : List (Wr Λ)) : (∀ y ∈ xs, y ∈ GY Y) →
    ∃ a c, Hull xs.prod a c ∧ cost N xs.prod a c ≤ xs.length := by
  induction xs using List.reverseRecOn with
  | nil =>
    intro _
    refine ⟨0, 0, ⟨le_refl _, le_refl _, le_refl _, le_refl _, fun i hi => absurd rfl hi⟩, ?_⟩
    have e : Sw N (1 : Wr Λ) = 0 := fsum_zero (fun _ => hN.one)
    show ((Sw N (1 : Wr Λ) : ℕ) : ℤ) + 2 * (0 - 0) - ((0 : ℤ).natAbs : ℤ) ≤ ((0 : ℕ) : ℤ)
    rw [e]
    simp
  | append_singleton xs g ih =>
    intro h
    obtain ⟨a, c, h1, h2⟩ := ih (fun y hy => h y (List.mem_append_left _ hy))
    obtain ⟨a', c', h3, h4⟩ := hull_step hN h1 (h g (List.mem_append_right _ (List.mem_singleton.2 rfl)))
    rw [List.prod_append, List.prod_singleton, List.length_append, List.length_singleton]
    exact ⟨a', c', h3, by push_cast; omega⟩

/-! ### Upper bound -/

/-- unless `w = 1` and the cost is `0`, some generator can be split off so that the cost drops by exactly `1` -/
theorem descend (hN : Nrm Y N) {w : Wr Λ} {a c : ℤ} (h : Hull w a c) :
    (w = 1 ∧ cost N w a c = 0) ∨ ∃ w' g a' c', g ∈ GY Y ∧ w = w' * g ∧ Hull w' a' c' ∧
      cost N w' a' c' + 1 = cost N w a c := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  by_cases hl : w.lamp w.pos = 1
  · have et : Sw N (w * top) = Sw N w := Sw_congr (top_lamp w)
    have ei : Sw N (w * top⁻¹) = Sw N w := Sw_congr (topi_lamp w)
    -- a nontrivial lamp is not at the marker
    have h6 : ∀ i, w.lamp i ≠ 1 → i ≠ w.pos := fun i hi e => hi (e ▸ hl)
    -- the marker moves right, the last letter is `top⁻¹`
    have right : ∀ a', a' ≤ 0 → a' ≤ w.pos + 1 → w.pos + 1 ≤ c → (∀ i, w.lamp i ≠ 1 → a' ≤ i) →
        2 * (c - a') - ((w.pos + 1).natAbs : ℤ) + 1 = 2 * (c - a) - (w.pos.natAbs : ℤ) →
        ∃ w' g a' c', g ∈ GY Y ∧ w = w' * g ∧ Hull w' a' c' ∧ cost N w' a' c' + 1 = cost N w a c := by
      intro a' ha0 hap hc hs hcost
      refine ⟨w * top, top⁻¹, a', c, Or.inr (Or.inr rfl), (mul_inv_cancel_right _ _).symm,
        ⟨ha0, hap, h3, hc, fun i hi => ?_⟩, ?_⟩
      · rw [top_lamp] at hi
        exact ⟨hs i hi, (h5 i hi).2⟩
      · unfold cost
        rw [et, top_pos]
        omega
    -- the marker moves left, the last letter is `top`
    have left : ∀ c', 0 ≤ c' → w.pos - 1 ≤ c' → a ≤ w.pos - 1 → (∀ i, w.lamp i ≠ 1 → i ≤ c') →
        2 * (c' - a) - ((w.pos - 1).natAbs : ℤ) + 1 = 2 * (c - a) - (w.pos.natAbs : ℤ) →
        ∃ w' g a' c', g ∈ GY Y ∧ w = w' * g ∧ Hull w' a' c' ∧ cost N w' a' c' + 1 = cost N w a c := by
      intro c' hc0 hpc ha hs hcost
      refine ⟨w * top⁻¹, top, a, c', Or.inr (Or.inl rfl), (inv_mul_cancel_right _ _).symm,
        ⟨h1, ha, hc0, hpc, fun i hi => ?_⟩, ?_⟩
      · rw [topi_lamp] at hi
        exact ⟨(h5 i hi).1, hs i hi⟩
      · unfold cost
        rw [ei, topi_pos]
        omega
    by_cases c1 : 0 ≤ w.pos ∧ w.pos < c
    · exact Or.inr (right a h1 (by omega) (by omega) (fun i hi => (h5 i hi).1) (by omega))
    by_cases c2 : 0 < w.pos
    · exact Or.inr (left (c - 1) (by omega) (by omega) (by omega)
        (fun i hi => by have := h5 i hi; have := h6 i hi; omega) (by omega))
    by_cases c3 : a < w.pos
    · exact Or.inr (left c h3 (by omega) (by omega) (fun i hi => (h5 i hi).2) (by omega))
    by_cases c4 : w.pos < 0
    · exact Or.inr (right (a + 1) (by omega) (by omega) (by omega)
        (fun i hi => by have := h5 i hi; have := h6 i hi; omega) (by omega))
    · have hw : ∀ i, w.lamp i = 1 := fun i => by
        by_contra hi
        have := h5 i hi
        have := h6 i hi
        omega
      refine Or.inl ⟨Wr.ext (funext hw) (show w.pos = 0 by omega), ?_⟩
      have e : Sw N w = 0 := fsum_zero (fun i => by
        show N (w.lamp i) = 0
        rw [hw i, hN.one])
      unfold cost
      rw [e]
      omega
  · obtain ⟨x', y, hy, hx, hn⟩ := hN.down _ hl
    have e := Sw_point (N := N) hN.one (w := w) (w' := w * at0 y⁻¹) w.pos
      (fun i hi => by rw [at0_lamp, if_neg hi])
    rw [at0_lamp, if_pos rfl] at e
    have hx' : w.lamp w.pos * y⁻¹ = x' := by rw [hx, mul_inv_cancel_right]
    rw [hx'] at e
    refine Or.inr ⟨w * at0 y⁻¹, at0 y, a, c, Or.inl ⟨y, hy, rfl⟩, (at0_cancel w y).symm,
      ⟨h1, by rw [at0_pos]; exact h2, h3, by rw [at0_pos]; exact h4, fun i hi => ?_⟩, ?_⟩
    · by_cases hp : i = w.pos
      · omega
      · rw [at0_lamp, if_neg hp] at hi
        exact h5 i hi
    · unfold cost
      rw [at0_pos]
      omega

/-- a hull gives a word whose length is its cost -/
theorem upper (hN : Nrm Y N) : ∀ (n : ℕ) (w : Wr Λ) (a c : ℤ), Hull w a c → cost N w a c = n → Len (GY Y) w n := by
  intro n
  induction n with
  | zero =>
    intro w a c h hc
    rcases descend hN h with ⟨rfl, _⟩ | ⟨w', g, a', c', _, _, h', e⟩
    · exact ⟨[], fun y hy => absurd hy List.not_mem_nil, rfl, rfl⟩
    · have := cost_nonneg (N := N) h'
      omega
  | succ n ih =>
    intro w a c h hc
    rcases descend hN h with ⟨_, e⟩ | ⟨w', g, a', c', hg, hw, h', e⟩
    · omega
    · obtain ⟨xs, h1, h2, h3⟩ := ih w' a' c' h' (by omega)
      refine ⟨xs ++ [g], fun y hy => ?_, ?_, ?_⟩
      · rcases List.mem_append.1 hy with hy | hy
        · exact h1 y hy
        · rw [List.mem_singleton.1 hy]
          exact hg
      · rw [List.prod_append, List.prod_singleton, h2, hw]
      · rw [List.length_append, List.length_singleton, h3]

end HTWR

#print axioms HTWR.lower
#print axioms HTWR.upper
