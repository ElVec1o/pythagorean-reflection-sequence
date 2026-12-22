import HTProd
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# The product `∏ (1 - a q^n)` over fields of characteristic zero

`a` rational with numerator `≠ 0, ±1` (in particular every integer `≠ 0, ±1`), or `a` transcendental.
-/

namespace HT

open Polynomial Filter

noncomputable section

/-- The parameters treated in this file. -/
def GoodParam {L : Type*} [Field L] [CharZero L] (a : L) : Prop :=
  (∃ r : ℚ, a = r ∧ r ≠ 0 ∧ r.num ≠ 1 ∧ r.num ≠ -1) ∨ Transcendental ℚ a

/-- A family of series, one for each parameter in each ring, compatible with ring homomorphisms and
hypertranscendental at every place whose uniformiser divides the parameter, is hypertranscendental at
every good parameter. -/
theorem of_places (S : ∀ {R : Type} [CommRing R], R → PowerSeries R)
    (hS : ∀ {R R' : Type} [CommRing R] [CommRing R'] (i : R →+* R') (a : R),
      PowerSeries.map i (S a) = S (i a))
    (H : ∀ {W : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [CharZero W]
      (_ : RootPlace W W) (l : W), l ≠ 0 → ¬ IsUnit l → Hypertranscendental (S l))
    {L : Type} [Field L] [CharZero L] (a : L) (ha : GoodParam a) : Hypertranscendental (S a) := by
  rcases ha with ⟨r, rfl, h0, h1, h2⟩ | ha
  · obtain ⟨p, hp, hpa⟩ : ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ r.num := by
      obtain ⟨p, hp, hpa⟩ := Nat.exists_prime_and_dvd (n := r.num.natAbs) (by omega)
      exact ⟨p, hp, Int.natCast_dvd.2 hpa⟩
    have : Fact p.Prime := ⟨hp⟩
    let k := AlgebraicClosure (ZMod p)
    let W := WittVector p k
    have : CharZero W := witt_charZero p k
    have : CharZero (FractionRing W) := charZero_of_injective_algebraMap
      (IsFractionRing.injective W (FractionRing W))
    obtain ⟨B, hB⟩ := exists_place_witt p k
    have hden : IsUnit ((r.den : ℕ) : W) := witt_isUnit_natCast p k fun h => by
      have h3 : p ∣ Nat.gcd r.num.natAbs r.den := Nat.dvd_gcd (Int.natCast_dvd.1 hpa) h
      rw [r.reduced] at h3
      exact hp.one_lt.ne' (Nat.dvd_one.1 h3)
    obtain ⟨d, hd⟩ := hden
    have hnum : (r.num : W) ≠ 0 := Int.cast_ne_zero.2 (Rat.num_ne_zero.2 h0)
    have h3 := Hypertranscendental.transfer (O := W) (K := FractionRing W) (F := ℚ) (L := L)
      (f := S ((r.num : W) * ↑d⁻¹)) (f₀ := S r) (by
        rw [hS, hS]
        congr 1
        have h4 : (algebraMap W (FractionRing W)) (r.num * ↑d⁻¹) * (r.den : FractionRing W) =
            r.num := by
          rw [← map_natCast (algebraMap W (FractionRing W)), ← hd, ← map_mul, mul_assoc,
            Units.inv_mul, mul_one, map_intCast]
        rw [eq_ratCast, Rat.cast_def, div_eq_iff (Nat.cast_ne_zero.2 r.den_nz), h4])
      (H B _ (mul_ne_zero hnum (Units.ne_zero _)) fun h => by
        have h5 : (p : W) ∣ (r.num : W) * ↑d⁻¹ := by
          obtain ⟨b, hb⟩ := hpa
          exact ⟨(b : W) * ↑d⁻¹, by rw [hb, Int.cast_mul, Int.cast_natCast]; ring⟩
        exact (WittVector.irreducible p (k := k)).not_isUnit (isUnit_of_dvd_unit h5 h))
    rwa [hS, eq_ratCast] at h3
  · let k := AlgebraicClosure ℚ
    let W := PowerSeries k
    have : CharZero W := charZero_of_injective_algebraMap (R := k) (A := W) PowerSeries.C_injective
    let F := FractionRing ℚ[X]
    let g₁ : ℚ[X] →+* W := (Polynomial.coeToPowerSeries.ringHom (R := k)).comp
      (Polynomial.mapRingHom (algebraMap ℚ k))
    have hg₁ : Function.Injective ((algebraMap W (FractionRing W)).comp g₁) :=
      (IsFractionRing.injective W (FractionRing W)).comp ((Polynomial.coe_injective k).comp
        (Polynomial.map_injective _ (algebraMap ℚ k).injective))
    have hg₂ : Function.Injective (Polynomial.aeval (R := ℚ) a).toRingHom :=
      transcendental_iff_injective.1 ha
    letI : Algebra F (FractionRing W) := (IsFractionRing.lift hg₁).toAlgebra
    letI : Algebra F L := (IsFractionRing.lift hg₂).toAlgebra
    obtain ⟨B, -⟩ := exists_place_powerSeries k
    have h3 := Hypertranscendental.transfer (O := W) (K := FractionRing W) (F := F) (L := L)
      (f := S (PowerSeries.X : W)) (f₀ := S (algebraMap ℚ[X] F Polynomial.X)) (by
        rw [hS, hS]
        congr 1
        change IsFractionRing.lift hg₁ _ = _
        rw [IsFractionRing.lift_algebraMap]
        simp [g₁])
      (H B _ PowerSeries.X_ne_zero PowerSeries.X_irreducible.not_isUnit)
    rw [hS] at h3
    have h4 : (algebraMap F L) (algebraMap ℚ[X] F Polynomial.X) = a := by
      change IsFractionRing.lift hg₂ _ = _
      rw [IsFractionRing.lift_algebraMap]
      simp
    rwa [h4] at h3

lemma RootPlace.exists_eq {W : Type*} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    (B : RootPlace W W) {l : W} (h0 : l ≠ 0) (h1 : ¬ IsUnit l) :
    ∃ (u : W) (e : ℕ), IsUnit u ∧ 1 ≤ e ∧ l = u * B.π ^ e := by
  have hπ0 : B.π ≠ 0 := by
    intro h
    have := B.hπ
    rw [h, map_zero, B.v.map_zero] at this
    exact absurd this (by simp)
  have hπ1 : ¬ IsUnit B.π := fun h => by
    have h2 := B.hπ
    rw [AddValuation.eq_zero_of_isUnit B.v B.hv (h.map _)] at h2
    exact absurd h2 (by simp)
  have hirr : Irreducible B.π := by
    refine ⟨hπ1, fun {x y} hxy => ?_⟩
    by_contra hcon
    push Not at hcon
    have hd : ∀ z : W, ¬ IsUnit z → B.π ∣ z := fun z hz =>
      B.hred z (lt_of_le_of_ne (B.hv _) fun h => hz (B.hunit _ h.symm))
    obtain ⟨x', rfl⟩ := hd x hcon.1
    obtain ⟨y', rfl⟩ := hd y hcon.2
    apply hπ1
    refine IsUnit.of_mul_eq_one (x' * y') (mul_left_cancel₀ hπ0 ?_)
    rw [mul_one]
    calc B.π * (B.π * (x' * y')) = B.π * x' * (B.π * y') := by ring
      _ = B.π := hxy.symm
  obtain ⟨e, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h0 hirr
  refine ⟨u, e, u.isUnit, ?_, hu⟩
  by_contra h
  rw [show e = 0 by omega, pow_zero, mul_one] at hu
  exact h1 (hu ▸ u.isUnit)

variable {L : Type} [Field L] [CharZero L] (a : L) (ha : GoodParam a)
include ha

/-- Corollary 3.2 for good parameters. -/
theorem phi_hypertranscendental (m : ℕ) (hm : 1 ≤ m) (e : ℕ → ℕ) (he : ∀ k, k ≤ e k) :
    Hypertranscendental (phi a m e) := by
  refine of_places (fun {R} _ l => phi l m e) (fun i l => map_phi i l m e) ?_ a ha
  intro W _ _ _ _ B l h0 h1
  obtain ⟨u, e', hu, he', hl⟩ := B.exists_eq h0 h1
  exact phi_place B l u e' hu he' hl m hm e he

/-- **Theorem 3.5(ii)** for good parameters: `∏_{n≥1}(1 - a q^n)` satisfies no ADE. -/
theorem prodS_hypertranscendental : Hypertranscendental (prodS a) := by
  have ha' : GoodParam (-a) := by
    rcases ha with ⟨r, rfl, h0, h1, h2⟩ | ha
    · refine Or.inl ⟨-r, by push_cast; rfl, neg_ne_zero.2 h0, ?_, ?_⟩ <;> rw [Rat.neg_num] <;> omega
    · refine Or.inr fun h => ha ?_
      simpa using h.neg
  rw [prodS_eq_phi]
  refine phi_hypertranscendental (-a) ha' 1 le_rfl _ fun k => ?_
  rw [Nat.le_div_iff_mul_le two_pos]
  rcases k with _ | k
  · simp
  · nlinarith

/-- **Theorem 3.5(ii)**, the reciprocal: `(∏(1 - a q^n))⁻¹` satisfies no ADE. -/
theorem prodS_inv_hypertranscendental : Hypertranscendental (prodS a)⁻¹ := by
  have h : (prodS a)⁻¹ = phi a 1 id := by
    have h0 : PowerSeries.constantCoeff (prodS a) ≠ 0 := by
      have := congrArg PowerSeries.constantCoeff (prodS_mul_phi a)
      rw [map_mul, map_one] at this
      exact left_ne_zero_of_mul (this ▸ one_ne_zero)
    rw [eq_comm, PowerSeries.eq_inv_iff_mul_eq_one h0, mul_comm]
    exact prodS_mul_phi a
  rw [h]
  exact phi_hypertranscendental a ha 1 le_rfl id fun k => le_rfl

/-- **Corollary 3.6** for good parameters. -/
theorem lambert_hypertranscendental' : Hypertranscendental (lambert a) := by
  refine of_places (fun {R} _ l => lambert l) (fun i l => map_lambert i l) ?_ a ha
  intro W _ _ _ _ B l h0 h1
  obtain ⟨u, e', hu, he', hl⟩ := B.exists_eq h0 h1
  exact lambert_place B l u e' hu he' hl

omit ha in
lemma goodParam_int (n : ℤ) (h0 : n ≠ 0) (h1 : n ≠ 1) (h2 : n ≠ -1) : GoodParam (n : L) :=
  Or.inl ⟨n, by simp, by exact_mod_cast h0, by simpa using h1, by simpa using h2⟩

omit a ha in
/-- `∏(1 - 2 q^n)` over `ℂ`: the product is given by its coefficients. -/
theorem prod_two_complex : Hypertranscendental (PowerSeries.mk fun n => PowerSeries.coeff n
    (∏ i ∈ Finset.range n, (1 - PowerSeries.C (2 : ℂ) * PowerSeries.X ^ (i + 1)))) := by
  have := prodS_hypertranscendental ((2 : ℤ) : ℂ) (goodParam_int 2 (by simp) (by simp) (by simp))
  simpa [prodS] using this

end

end HT

#print axioms HT.phi_hypertranscendental
#print axioms HT.prodS_hypertranscendental
#print axioms HT.prodS_inv_hypertranscendental
#print axioms HT.lambert_hypertranscendental'
#print axioms HT.prod_two_complex
