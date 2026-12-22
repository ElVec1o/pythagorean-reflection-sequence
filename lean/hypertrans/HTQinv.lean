import HTLocal

/-!
# `1/(q;q)_k` and its expansion at a root of unity
-/

namespace HT

open Polynomial LaurentSeries Filter

noncomputable section

section Defs
variable {R : Type*} [CommRing R]

/-- `1/(q;q)_k`. -/
def qinv (R : Type*) [CommRing R] (k : ℕ) : PowerSeries R := ∏ j ∈ Finset.range k, geom R (j + 1)

lemma qinv_succ (k : ℕ) : (1 - PowerSeries.X ^ (k + 1)) * qinv R (k + 1) = qinv R k := by
  rw [qinv, Finset.prod_range_succ, mul_left_comm, one_sub_mul_geom (by omega), mul_one, qinv]

lemma map_qinv {S : Type*} [CommRing S] (i : R →+* S) (k : ℕ) :
    PowerSeries.map i (qinv R k) = qinv S k := by
  rw [qinv, map_prod]; simp only [map_geom]; rfl

end Defs

section Place
variable {O V : Type*} [CommRing O] [CommRing V] [Algebra O V]

lemma RootPlace.isUnit_c (B : RootPlace O V) (i : ℕ) : IsUnit (B.c i) :=
  IsUnit.of_mul_eq_one (B.c i ^ (B.N i - 1)) (by
    have := B.hN i
    rw [← pow_succ', Nat.sub_add_cancel (by omega), B.hc])

lemma RootPlace.isUnit_x (B : RootPlace O V) (i : ℕ) :
    IsUnit (PowerSeries.C (B.c i) + PowerSeries.X : PowerSeries V) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]; simpa using B.isUnit_c i

/-- `1/(q;q)_k` at a primitive `N`-th root of unity: regular for `k < N`, a simple pole for
`N ≤ k < 2N`; the leading coefficient is a unit. -/
lemma RootPlace.qinv (B : RootPlace O V) (i k : ℕ) (hk : k < 2 * B.N i) :
    ∃ g : PowerSeries V, IsUnit g ∧
      Pol (algebraMap O V) (B.c i) (if k < B.N i then 0 else 1) (HT.qinv O k) g := by
  induction k with
  | zero =>
    have := B.hN i
    refine ⟨1, isUnit_one, ?_⟩
    rw [if_pos (by omega)]
    simpa [HT.qinv] using Pol.one (ψ := algebraMap O V) (c := B.c i)
  | succ k ih =>
    obtain ⟨g, hg, hp⟩ := ih (by omega)
    rw [HT.qinv, Finset.prod_range_succ, ← HT.qinv]
    by_cases h : k + 1 = B.N i
    · obtain ⟨g', hg', hp', -⟩ := Pol.geom_pole (ψ := algebraMap O V) (c := B.c i)
        (by omega : 1 ≤ B.N i) (B.hc i) (B.hNu i)
      refine ⟨g * g', hg.mul hg', ?_⟩
      have := hp.mul hp'
      rw [if_pos (by omega), zero_add] at this
      rwa [if_neg (by omega), h]
    · obtain ⟨g', hg', hp'⟩ := Pol.geom_reg (O := O) (ψ := algebraMap O V) (c := B.c i)
        (by omega : 1 ≤ k + 1) (B.hcu i (k + 1) (by
          rintro ⟨t, ht⟩
          rcases t with _ | _ | t
          · omega
          · omega
          · nlinarith))
      refine ⟨g * g', hg.mul hg', ?_⟩
      have := hp.mul hp'
      rw [add_zero] at this
      convert this using 1
      split_ifs <;> omega

lemma RootPlace.tendsto_N (B : RootPlace O V) : Tendsto B.N atTop atTop :=
  tendsto_atTop_mono (fun i => (Nat.le_add_right i 3).trans (B.hN i)) tendsto_id

end Place

end

end HT

#print axioms HT.RootPlace.qinv
