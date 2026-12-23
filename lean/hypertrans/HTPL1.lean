import HTLocal

/-!
# HTPL1: a second constructor of `RootPlace`, from primitive roots of unity in a (non-discrete) point ring `V`

`RootPlace.ofDVR` forces the base `O` and the point ring `V` to be one DVR.  The criterion only needs a
discrete base `O` and a real valuation on a separate point ring `V`; here the unit conditions on the points
are derived from the single algebraic fact `isUnit_one_sub_of_pow_eq_one`.
-/

namespace HT

noncomputable section

/-- In a domain, if `η ^ N = 1`, `η ≠ 1` and `N` is a unit, then `1 - η` is a unit. -/
theorem isUnit_one_sub_of_pow_eq_one {V : Type*} [CommRing V] [IsDomain V] {η : V} {N : ℕ}
    (hη : η ^ N = 1) (h1 : η ≠ 1) (hN : IsUnit (N : V)) : IsUnit (1 - η) := by
  have hs : ∑ k ∈ Finset.range N, η ^ k = 0 := by
    have h := mul_geom_sum η N
    rw [hη, sub_self] at h
    exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 h1)
  have key : (η - 1) * (∑ k ∈ Finset.range N, ∑ i ∈ Finset.range k, η ^ i) = -(N : V) := by
    have h2 : ∀ k, (η - 1) * ∑ i ∈ Finset.range k, η ^ i = η ^ k - 1 := fun k => mul_geom_sum η k
    rw [Finset.mul_sum]
    simp_rw [h2]
    rw [Finset.sum_sub_distrib, hs]
    simp
  have hd : (η - 1) ∣ (N : V) :=
    ⟨-(∑ k ∈ Finset.range N, ∑ i ∈ Finset.range k, η ^ i), by linear_combination key⟩
  have hu : IsUnit (η - 1) := isUnit_of_dvd_unit hd hN
  simpa using hu.neg

section
variable {V : Type*} [CommRing V] [IsDomain V]

theorem hcu_of_prim {N : ℕ} {c : V} (hc : c ^ N = 1) (hprim : ∀ j, c ^ j = 1 → N ∣ j)
    (hNu : IsUnit (N : V)) {j : ℕ} (hj : ¬ N ∣ j) : IsUnit (1 - c ^ j) := by
  refine isUnit_one_sub_of_pow_eq_one (N := N) ?_ ?_ hNu
  · rw [← pow_mul, mul_comm, pow_mul, hc, one_pow]
  · exact fun h => hj (hprim j h)

theorem hdist_of_prim {Ni Nj : ℕ} {ci cj : V} (hi : ci ^ Ni = 1) (hj : cj ^ Nj = 1)
    (hpi : ∀ j, ci ^ j = 1 → Ni ∣ j) (hpj : ∀ j, cj ^ j = 1 → Nj ∣ j) (hne : Ni ≠ Nj)
    (hNi : IsUnit (Ni : V)) (hNj : IsUnit (Nj : V)) (hNi0 : 1 ≤ Ni) : IsUnit (ci - cj) := by
  have hciu : IsUnit ci := IsUnit.of_mul_eq_one (ci ^ (Ni - 1)) (by
    rw [← pow_succ', Nat.sub_add_cancel hNi0, hi])
  obtain ⟨u, hu⟩ := id hciu
  set η : V := cj * ((u⁻¹ : Vˣ) : V) with hη
  have hcη : ci * η = cj := by
    rw [hη, mul_left_comm, ← hu, Units.mul_inv, mul_one]
  have hηN : η ^ (Ni * Nj) = 1 := by
    have h1 : ((u⁻¹ : Vˣ) : V) ^ Ni = 1 := by
      rw [← Units.val_pow_eq_pow_val]
      have : u ^ Ni = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, hu, hi]; rfl)
      rw [inv_pow, this, inv_one]; rfl
    have e1 : cj ^ (Ni * Nj) = 1 := by rw [mul_comm, pow_mul, hj, one_pow]
    have e2 : (((u⁻¹ : Vˣ) : V)) ^ (Ni * Nj) = 1 := by rw [pow_mul, h1, one_pow]
    rw [hη, mul_pow, e1, e2, mul_one]
  have hne1 : η ≠ 1 := by
    intro h
    rw [h, mul_one] at hcη
    apply hne
    apply Nat.dvd_antisymm
    · exact hpi Nj (by rw [hcη]; exact hj)
    · exact hpj Ni (by rw [← hcη]; exact hi)
  have hunit : IsUnit (1 - η) := isUnit_one_sub_of_pow_eq_one hηN hne1 (by
    rw [Nat.cast_mul]; exact hNi.mul hNj)
  have : ci - cj = ci * (1 - η) := by rw [mul_sub, mul_one, hcη]
  rw [this]
  exact hciu.mul hunit

end

/-- A `RootPlace` from a discrete base `O`, a separate point ring `V` with a real valuation, and
primitive roots of unity `c i` of pairwise distinct odd orders `N i` prime to the residue characteristic. -/
def RootPlace.ofPrimitiveRoots {O V : Type*} [CommRing O] [CommRing V] [IsDomain V] [Algebra O V]
    (π : O) (hsep : ∀ x : O, (∀ n : ℕ, π ^ n ∣ x) → x = 0)
    (v : AddValuation V (WithTop ℝ)) (hv : ∀ x, 0 ≤ v x) (hunit : ∀ x, v x = 0 → IsUnit x)
    (hπ : v (algebraMap O V π) = 1) (hred : ∀ x : O, 0 < v (algebraMap O V x) → π ∣ x)
    (N : ℕ → ℕ) (c : ℕ → V) (hN : ∀ i, i + 3 ≤ N i) (hodd : ∀ i, Odd (N i))
    (hinj : Function.Injective N) (hNu : ∀ i, IsUnit (N i : V))
    (hc : ∀ i, c i ^ N i = 1) (hprim : ∀ i j, c i ^ j = 1 → N i ∣ j) : RootPlace O V where
  π := π
  hsep := hsep
  v := v
  hv := hv
  hunit := hunit
  hπ := hπ
  hred := hred
  N := N
  c := c
  hN := hN
  hodd := hodd
  hc := hc
  hNu := hNu
  hcu := fun i j hj => hcu_of_prim (hc i) (hprim i) (hNu i) hj
  hdist := fun i j hij => AddValuation.eq_zero_of_isUnit v hv
    (hdist_of_prim (hc i) (hc j) (hprim i) (hprim j) (fun h => hij (hinj h)) (hNu i) (hNu j)
      (by have := hN i; omega))

end

end HT

#print axioms HT.isUnit_one_sub_of_pow_eq_one
#print axioms HT.RootPlace.ofPrimitiveRoots
