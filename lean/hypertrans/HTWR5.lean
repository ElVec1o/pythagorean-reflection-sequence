import HTWR3

/-!
# HTWR5: Parry's formula for `Λ ≀ ℤ`, `Λ` any finitely generated group

`Y` is a finite subset of the group `Λ` such that every element of `Λ` is a product of elements of `Y`.  With
`ℓ = growth ℤ Y` the growth series of `Λ` for `Y`, the growth series of `Λ ≀ ℤ` for `Y ∪ {b, b⁻¹}` satisfies

  `growth * ((1 - x² ℓ)² (1 - x ℓ)) = ℓ (1 - x²)² (1 + x ℓ)`      (`parry_general`).
-/

namespace HTWR

open LL (Wr)
open PowerSeries HTGM
open Classical

noncomputable section

variable {Λ : Type*} [Group Λ] {Y : Set Λ}

/-- the word length for a generating set -/
def wlen (h : ∀ x : Λ, ∃ n, Len Y x n) (x : Λ) : ℕ := Nat.find (h x)

theorem isLen_wlen (h : ∀ x : Λ, ∃ n, Len Y x n) (x : Λ) (n : ℕ) : IsLen Y x n ↔ wlen h x = n := by
  have h1 : Len Y x (wlen h x) := Nat.find_spec (h x)
  have h2 : ∀ m, Len Y x m → wlen h x ≤ m := fun m hm => Nat.find_min' (h x) hm
  constructor
  · intro h'
    exact le_antisymm (h2 n h'.1) (h'.2 _ h1)
  · rintro rfl
    exact ⟨h1, h2⟩

/-- the word length has the properties used in the length formula -/
theorem Nrm_wlen (h : ∀ x : Λ, ∃ n, Len Y x n) : Nrm Y (wlen h) := by
  have hs : ∀ x, Len Y x (wlen h x) := fun x => Nat.find_spec (h x)
  have hm : ∀ x m, Len Y x m → wlen h x ≤ m := fun x m hm => Nat.find_min' (h x) hm
  have hu : ∀ x, ∀ y ∈ Y, wlen h (x * y) ≤ wlen h x + 1 := by
    intro x y hy
    obtain ⟨xs, h1, h2, h3⟩ := hs x
    refine hm _ _ ⟨xs ++ [y], fun z hz => ?_, ?_, ?_⟩
    · rcases List.mem_append.1 hz with hz | hz
      · exact h1 z hz
      · rw [List.mem_singleton.1 hz]
        exact hy
    · rw [List.prod_append, List.prod_singleton, h2]
    · rw [List.length_append, List.length_singleton, h3]
  refine ⟨Nat.le_zero.1 (hm 1 0 ⟨[], fun y hy => absurd hy List.not_mem_nil, rfl, rfl⟩), hu, ?_⟩
  intro x hx
  obtain ⟨xs, h1, h2, h3⟩ := hs x
  rcases List.eq_nil_or_concat xs with rfl | ⟨ys, y, rfl⟩
  · exact absurd h2.symm hx
  · have hy : y ∈ Y := h1 y (by simp)
    have e : x = ys.prod * y := by rw [← h2]; simp
    have h4 : wlen h ys.prod ≤ ys.length := hm _ _ ⟨ys, fun z hz => h1 z (by simp [hz]), rfl, rfl⟩
    have h5 : ys.length + 1 = wlen h x := by rw [← h3]; simp
    have h6 := hu ys.prod y hy
    rw [← e] at h6
    exact ⟨ys.prod, y, hy, e, by omega⟩

/-- balls are finite -/
theorem FB_of_Nrm {N : Λ → ℕ} (hN : Nrm Y N) (hY : Y.Finite) : FB N := by
  intro n
  induction n with
  | zero =>
    refine (Set.finite_singleton (1 : Λ)).subset (fun x hx => ?_)
    by_contra hne
    obtain ⟨x', y, _, _, h⟩ := hN.down x hne
    have hx' : N x ≤ 0 := hx
    omega
  | succ n ih =>
    refine ((Set.finite_singleton (1 : Λ)).union (Set.Finite.image2 (fun a b => a * b) ih hY)).subset (fun x hx => ?_)
    by_cases h1 : x = 1
    · exact Or.inl h1
    · obtain ⟨x', y, hy, e, h⟩ := hN.down x h1
      have hx' : N x ≤ n + 1 := hx
      exact Or.inr ⟨x', show N x' ≤ n by omega, y, hy, e.symm⟩

/-- `GY Y` generates `Λ ≀ ℤ` -/
theorem GY_generates (h : ∀ x : Λ, ∃ n, Len Y x n) (w : Wr Λ) : ∃ n, IsLen (GY Y) w n :=
  ⟨_, isLen_L (Nrm_wlen h) w⟩

/-- the spheres of `Λ ≀ ℤ` are finite -/
theorem GY_sphere_finite (hY : Y.Finite) (h : ∀ x : Λ, ∃ n, Len Y x n) (n : ℕ) :
    Finite {w : Wr Λ // IsLen (GY Y) w n} :=
  sphere_finite (Nrm_wlen h) (FB_of_Nrm (Nrm_wlen h) hY) n

variable (A : Type*) [CommRing A]

theorem growth_lamp (hY : Y.Finite) (h : ∀ x : Λ, ∃ n, Len Y x n) : growth A Y = gs A (wlen h) := by
  ext n
  unfold growth gs
  rw [coeff_mk, coeff_psum_pow (FB_of_Nrm (Nrm_wlen h) hY),
    Nat.card_congr (Equiv.subtypeEquivRight fun x => isLen_wlen h x n)]

/-- **Parry's formula**: the growth series of `Λ ≀ ℤ` for `Y ∪ {b, b⁻¹}` in terms of the growth series of `Λ` for
the finite generating set `Y` -/
theorem parry_general (hY : Y.Finite) (h : ∀ x : Λ, ∃ n, Len Y x n) :
    growth A (GY Y) * ((1 - X ^ 2 * growth A Y) ^ 2 * (1 - X * growth A Y)) =
      growth A Y * (1 - X ^ 2) ^ 2 * (1 + X * growth A Y) := by
  rw [growth_lamp A hY h]
  exact parry A (Nrm_wlen h) (FB_of_Nrm (Nrm_wlen h) hY)

end

end HTWR

#print axioms HTWR.GY_generates
#print axioms HTWR.GY_sphere_finite
#print axioms HTWR.parry_general
