import HTIndepData
import HTIndepTransfer
import HTField
import HTExp

/-!
# Corollary 3.7(ii) for powers: independence of `1/P_{b^e}` and of `L_{b^e}`
-/

namespace HT

open Polynomial LaurentSeries Filter

noncomputable section

/-- Theorem 2.10 for series with `PlaceData` of strictly increasing exponents. -/
theorem indep_place {W : Type} [CommRing W] [IsDomain W] [CharZero W] (B : RootPlace W W)
    {ι : Type*} [LinearOrder ι] (e : ι → ℕ) (he : ∀ i, 1 ≤ e i) (hs : StrictMono e)
    (f : ι → PowerSeries W) (h : ∀ i, PlaceData B (e i) (f i)) : DiffIndep f := by
  choose a h1 h2 h3 h4 using h
  have hA : ∀ i, Tendsto (fun t => ((e i * B.N t + B.N t : ℕ) : ℝ) - ((e i * B.N t : ℕ) : ℝ)) atTop atTop := by
    intro i
    refine (tendsto_natCast_atTop_atTop.comp B.tendsto_N).congr fun t => ?_
    simp
  have key : ∀ i l, i ≤ l → ∀ t, e i * B.N t + B.N t ≤ e l * (2 * B.N t) := by
    intro i l hil t
    have := hs.monotone hil
    have := he i
    nlinarith [B.hN t]
  have key2 : ∀ i l, i < l → ∀ t, e i * B.N t + B.N t ≤ e l * B.N t := by
    intro i l hil t
    have : e i + 1 ≤ e l := hs hil
    nlinarith [B.hN t]
  refine indep_general B.π B.hsep B.v B.hv B.hunit B.hπ B.hred f B.c B.hdist a (fun _ _ => 1)
    (fun i t => ((e i * B.N t + B.N t : ℕ) : ℝ)) (fun i t => ((e i * B.N t : ℕ) : ℝ))
    (fun i l hl t => (h1 l t).mono (by beta_reduce; exact_mod_cast key i l hl t)) (fun _ _ => le_rfl) h4 (fun i t => ?_)
    (fun i t j hj => le_trans (by beta_reduce; exact_mod_cast key i i le_rfl t) (h2 i t j hj))
    (fun i l hl t j hj => le_trans (by beta_reduce; exact_mod_cast key2 i l hl t) (h4 l t j hj)) ?_
  · have := key i i le_rfl t
    have h5 : e i * (2 * B.N t) = 2 * (e i * B.N t) := by ring
    rw [h5] at this
    beta_reduce
    exact_mod_cast this
  · intro i N α
    have hfin : B.v (((1 : ℕ).ascFactorial N : ℕ) : W) ≠ ⊤ := by
      intro htop
      have hne : (((1 : ℕ).ascFactorial N : ℕ) : W) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ascFactorial_pos 0 N).ne'
      refine hne (B.hsep _ fun n => ?_)
      refine (B.π_pow_dvd_iff _ _).2 ?_
      rw [htop]; exact le_top
    obtain ⟨C, hC⟩ := WithTop.ne_top_iff_exists.1 hfin
    filter_upwards [(hA i).eventually_gt_atTop (C + α)] with t ht
    rw [h3, ← hC, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_lt_coe]
    linarith

/-- `HT.of_places` for families. -/
theorem of_places' {ι : Type*} (S : ∀ {R : Type} [CommRing R], R → ι → PowerSeries R)
    (hS : ∀ {R R' : Type} [CommRing R] [CommRing R'] (i : R →+* R') (a : R) (k : ι),
      PowerSeries.map i (S a k) = S (i a) k)
    (H : ∀ {W : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [CharZero W]
      (_ : RootPlace W W) (l : W), l ≠ 0 → ¬ IsUnit l → DiffIndep (S l))
    {L : Type} [Field L] [CharZero L] (a : L) (ha : GoodParam a) : DiffIndep (S a) := by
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
    have h3 := DiffIndep.transfer (O := W) (K := FractionRing W) (F := ℚ) (L := L)
      (f := S ((r.num : W) * ↑d⁻¹)) (f₀ := S r) (fun k => by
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
    simp only [hS, eq_ratCast] at h3
    exact h3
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
    have h3 := DiffIndep.transfer (O := W) (K := FractionRing W) (F := F) (L := L)
      (f := S (PowerSeries.X : W)) (f₀ := S (algebraMap ℚ[X] F Polynomial.X)) (fun k => by
        rw [hS, hS]
        congr 1
        change IsFractionRing.lift hg₁ _ = _
        rw [IsFractionRing.lift_algebraMap]
        simp [g₁])
      (H B _ PowerSeries.X_ne_zero PowerSeries.X_irreducible.not_isUnit)
    simp only [hS] at h3
    have h4 : (algebraMap F L) (algebraMap ℚ[X] F Polynomial.X) = a := by
      change IsFractionRing.lift hg₂ _ = _
      rw [IsFractionRing.lift_algebraMap]
      simp
    rwa [h4] at h3

variable {L : Type} [Field L] [CharZero L] (b : L) (hb : GoodParam b)
  {ι : Type*} [LinearOrder ι] (e : ι → ℕ) (he : ∀ i, 1 ≤ e i) (hs : StrictMono e)
include hb he hs

/-- **Corollary 3.7(ii)**, `a_i = b^{e_i}`: the series `1/P_{a_i} = ∑ a_i^k q^k/(q;q)_k` are differentially
independent. -/
theorem phi_pow_indep : DiffIndep fun i => phi (b ^ e i) 1 id := by
  refine of_places' (fun {R} _ l i => phi (l ^ e i) 1 id) (fun i l k => ?_) ?_ b hb
  · rw [map_phi, map_pow]
  · intro W _ _ _ _ B l h0 h1
    obtain ⟨u, d, hu, hd, hl⟩ := B.exists_eq h0 h1
    refine indep_place B (fun i => d * e i) (fun i => Nat.mul_pos hd (he i))
      (fun i j h => Nat.mul_lt_mul_of_pos_left (hs h) hd) _ fun i => ?_
    exact phi_data B _ (u ^ e i) (d * e i) (hu.pow _) (Nat.mul_pos hd (he i))
      (by rw [hl, mul_pow, pow_mul]) 1 rfl id fun k => le_rfl

/-- **Corollary 3.7(ii)** for the inverses of the products. -/
theorem prodS_inv_pow_indep : DiffIndep fun i => (prodS (b ^ e i))⁻¹ := by
  have h : ∀ a : L, (prodS a)⁻¹ = phi a 1 id := by
    intro a
    have h0 : PowerSeries.constantCoeff (prodS a) ≠ 0 := by
      have := congrArg PowerSeries.constantCoeff (prodS_mul_phi a)
      rw [map_mul, map_one] at this
      exact left_ne_zero_of_mul (this ▸ one_ne_zero)
    rw [eq_comm, PowerSeries.eq_inv_iff_mul_eq_one h0, mul_comm]
    exact prodS_mul_phi a
  rw [funext fun i => h (b ^ e i)]
  exact phi_pow_indep b hb e he hs

/-- **Corollary 3.7(ii)**, `a_i = b^{e_i}`: the Lambert series are differentially independent. -/
theorem lambert_pow_indep : DiffIndep fun i => lambert (b ^ e i) := by
  refine of_places' (fun {R} _ l i => lambert (l ^ e i)) (fun i l k => ?_) ?_ b hb
  · rw [map_lambert, map_pow]
  · intro W _ _ _ _ B l h0 h1
    obtain ⟨u, d, hu, hd, hl⟩ := B.exists_eq h0 h1
    refine indep_place B (fun i => d * e i) (fun i => Nat.mul_pos hd (he i))
      (fun i j h => Nat.mul_lt_mul_of_pos_left (hs h) hd) _ fun i => ?_
    exact lambert_data B _ (u ^ e i) (d * e i) (hu.pow _) (Nat.mul_pos hd (he i)) (by rw [hl, mul_pow, pow_mul])

end

end HT
#print axioms HT.phi_pow_indep
#print axioms HT.prodS_inv_pow_indep
#print axioms HT.lambert_pow_indep
