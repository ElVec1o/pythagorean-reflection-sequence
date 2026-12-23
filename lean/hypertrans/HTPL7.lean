import HTPL5
import HTPL6
import HTUN10

/-!
# HTPL7: algebraic parameters `a` that are not algebraic units (thm:Pa(ii), cor:Phi, cor:lambert)

`of_padic_places` : if a family `S` of series, compatible with ring maps, is hypertranscendental at every
`RootPlace` (separate discrete base `O`, point ring `V`), then `S l` is hypertranscendental for every algebraic
`l` with `l⁻¹` not integral over `ℤ`.  Capstones: `phi_ht_alg`, `prodS_ht_alg`, `prodS_inv_ht_alg`,
`lambertJ_ht_alg`, `lambert_ht_alg`, and the union with the transcendental case, `prodS_ht_good`.
Algebraic units (in particular `a = 1` and `a = -1`) remain open and are not claimed.
-/

namespace HT.PL

open scoped IntermediateField

noncomputable section

theorem of_padic_places (S : ∀ {R : Type} [CommRing R], R → PowerSeries R)
    (hS : ∀ {R R' : Type} [CommRing R] [CommRing R'] (i : R →+* R') (a : R),
      PowerSeries.map i (S a) = S (i a))
    (H : ∀ {O V : Type} [CommRing O] [CommRing V] [Algebra O V] [IsDomain O] [CharZero O]
      (B : RootPlace O V) (l u : O) (e : ℕ), IsUnit u → 1 ≤ e → l = u * B.π ^ e →
      Hypertranscendental (S l))
    {K : Type} [Field K] [CharZero K] (l : K) (hl : IsAlgebraic ℚ l) (hint : ¬ IsIntegral ℤ l⁻¹) :
    Hypertranscendental (S l) := by
  have hb : IsAlgebraic ℚ l⁻¹ := hl.inv
  obtain ⟨p, hp, τ, hτ⟩ := exists_padic_embedding hb hint
  haveI : FiniteDimensional ℚ ℚ⟮l⁻¹⟯ := IntermediateField.adjoin.finiteDimensional hb.isIntegral
  set g : ℚ⟮l⁻¹⟯ := IntermediateField.AdjoinSimple.gen ℚ l⁻¹ with hg
  have hg0 : g ≠ 0 := by
    intro h
    apply hint
    have : l⁻¹ = 0 := by
      have := congrArg (algebraMap ℚ⟮l⁻¹⟯ K) h
      simpa [hg] using this
    rw [this]; exact isIntegral_zero
  have hτg : τ g ≠ 0 := by simpa using hg0
  have hl1 : ‖τ g⁻¹‖ < 1 := by
    rw [map_inv₀, norm_inv]
    exact inv_lt_one_of_one_lt₀ hτ
  obtain ⟨B, lO, u, e, hlO, hu, he, hl'⟩ := exists_place_padic τ (inv_ne_zero hg0) hl1
  have h1 := H B lO u e hu he hl'
  have h2 := Hypertranscendental.transfer (O := NV τ.toRingHom) (K := ℚ⟮l⁻¹⟯) (F := ℚ⟮l⁻¹⟯) (L := K)
    (f := S lO) (f₀ := S g⁻¹) (by
      rw [hS, hS]
      congr 1
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
      exact hlO.symm) h1
  rw [hS] at h2
  have : (algebraMap ℚ⟮l⁻¹⟯ K) g⁻¹ = l := by
    rw [map_inv₀]
    simp [hg]
  rwa [this] at h2

/-- `a` algebraic and not an algebraic unit. -/
def NonUnitAlg {K : Type} [Field K] [CharZero K] (a : K) : Prop :=
  IsAlgebraic ℚ a ∧ ¬ (IsIntegral ℤ a ∧ IsIntegral ℤ a⁻¹)

variable {K : Type} [Field K] [CharZero K]

theorem NonUnitAlg.ne_zero {a : K} (h : NonUnitAlg a) : a ≠ 0 := by
  rintro rfl
  exact h.2 ⟨isIntegral_zero, by simpa using isIntegral_zero⟩

theorem NonUnitAlg.ne_one {a : K} (h : NonUnitAlg a) : a ≠ 1 := by
  rintro rfl
  exact h.2 ⟨isIntegral_one, by simpa using isIntegral_one⟩

/-- Corollary 3.2 for algebraic `l` with `l⁻¹` non-integral. -/
theorem phi_ht_alg (l : K) (hl : IsAlgebraic ℚ l) (hint : ¬ IsIntegral ℤ l⁻¹) (m : ℕ) (hm : 1 ≤ m)
    (e : ℕ → ℕ) (he : ∀ k, k ≤ e k) : Hypertranscendental (phi l m e) :=
  of_padic_places (fun {R} _ l => phi l m e) (fun i l => map_phi i l m e)
    (fun B l u e' hu he' hl => phi_place B l u e' hu he' hl m hm e he) l hl hint

theorem lambertJ_ht_A (j : ℕ) (l : K) (hl : IsAlgebraic ℚ l) (hint : ¬ IsIntegral ℤ l⁻¹) :
    Hypertranscendental (HT.UN.lambertJ j l) :=
  of_padic_places (fun {R} _ l => HT.UN.lambertJ j l) (fun i l => HT.UN.map_lambertJ i j l)
    (fun B l u e' hu he' hl => HT.UN.lambertJ_place B j l u e' hu he' hl) l hl hint

theorem prodS_ht_A (a : K) (ha : IsAlgebraic ℚ a) (hint : ¬ IsIntegral ℤ a⁻¹) :
    Hypertranscendental (prodS a) := by
  have ha' : ¬ IsIntegral ℤ (-a)⁻¹ := fun h => by
    rw [inv_neg] at h
    exact hint (by simpa using h.neg)
  rw [prodS_eq_phi]
  refine phi_ht_alg (-a) ha.neg ha' 1 le_rfl _ fun k => ?_
  rw [Nat.le_div_iff_mul_le two_pos]
  rcases k with _ | k
  · simp
  · nlinarith

/-- `∏(1 - a q^n)` satisfies no ADE for algebraic `a` that is not an algebraic unit (thm:Pa(ii)). -/
theorem prodS_ht_alg (a : K) (h : NonUnitAlg a) : Hypertranscendental (prodS a) := by
  by_cases hi : IsIntegral ℤ a⁻¹
  · have hna : ¬ IsIntegral ℤ a := fun h' => h.2 ⟨h', hi⟩
    by_contra h2
    have h3 : HT.UN.DA (prodS a⁻¹) :=
      HT.UN.DA.of_mul_left h2 (HT.UN.prodS_ne_zero a) (HT.UN.DA_prodS_pair a h.ne_zero h.ne_one)
    exact h3 (prodS_ht_A a⁻¹ h.1.inv (by simpa using hna))
  · exact prodS_ht_A a h.1 hi

theorem prodS_inv_ht_alg (a : K) (h : NonUnitAlg a) : Hypertranscendental (prodS a)⁻¹ :=
  HT.UN.inv_ht_of_ht (prodS_ht_alg a h) (by rw [HT.UN.const_prodS]; exact one_ne_zero)

/-- cor:lambert for all `j`, algebraic `a` that is not an algebraic unit. -/
theorem lambertJ_ht_alg (j : ℕ) (a : K) (h : NonUnitAlg a) :
    Hypertranscendental (HT.UN.lambertJ j a) := by
  by_cases hi : IsIntegral ℤ a⁻¹
  · have hna : ¬ IsIntegral ℤ a := fun h' => h.2 ⟨h', hi⟩
    by_contra h2
    have h3 := HT.UN.DA.sub h2 (HT.UN.DA_lambertJ_sub a h.ne_zero h.ne_one j)
    have h4 : HT.UN.lambertJ j a - (HT.UN.lambertJ j a - PowerSeries.C ((-1 : K) ^ j) *
        HT.UN.lambertJ j a⁻¹) = PowerSeries.C ((-1 : K) ^ j) * HT.UN.lambertJ j a⁻¹ := by ring
    rw [h4] at h3
    exact HT.UN.DA.of_C_mul (pow_ne_zero _ (by norm_num)) h3
      (lambertJ_ht_A j a⁻¹ h.1.inv (by simpa using hna))
  · exact lambertJ_ht_A j a h.1 hi

theorem lambert_ht_alg (a : K) (h : NonUnitAlg a) : Hypertranscendental (lambert a) := by
  rw [← HT.UN.lambertJ_zero]; exact lambertJ_ht_alg 0 a h

/-- thm:Pa(ii) in full: `a` transcendental, or algebraic and not an algebraic unit. -/
theorem prodS_ht_good (a : K) (h : Transcendental ℚ a ∨ NonUnitAlg a) :
    Hypertranscendental (prodS a) := by
  rcases h with h | h
  · exact HT.UN.prodS_ht' a (Or.inr h)
  · exact prodS_ht_alg a h

theorem lambertJ_ht_good (j : ℕ) (a : K) (h : Transcendental ℚ a ∨ NonUnitAlg a) :
    Hypertranscendental (HT.UN.lambertJ j a) := by
  rcases h with h | h
  · exact HT.UN.lambertJ_ht' j a (Or.inr h)
  · exact lambertJ_ht_alg j a h

end

end HT.PL

#print axioms HT.PL.of_padic_places
#print axioms HT.PL.phi_ht_alg
#print axioms HT.PL.prodS_ht_alg
#print axioms HT.PL.prodS_inv_ht_alg
#print axioms HT.PL.lambertJ_ht_alg
#print axioms HT.PL.lambert_ht_alg
#print axioms HT.PL.prodS_ht_good
#print axioms HT.PL.lambertJ_ht_good
