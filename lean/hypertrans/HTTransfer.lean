import HTCriterion
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Change of the coefficient field

The last sentence of Theorem A: if the coefficients of `f` lie in a field `F` contained both in
`K = Frac O` and in another field `L` (for instance `ℂ`), then `f`, read in `L⟦q⟧`, satisfies no
algebraic differential equation over `L(q)`.
-/

namespace HT

open Polynomial LaurentSeries

noncomputable section

lemma dq_iter_map {R S : Type*} [CommRing R] [CommRing S] (i : R →+* S) (f : PowerSeries R) (j : ℕ) :
    dq^[j] (PowerSeries.map i f) = PowerSeries.map i (dq^[j] f) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    ext n
    simp [dq, PowerSeries.coeff_derivative]

lemma evalADE_map {R S : Type*} [CommRing R] [CommRing S] (i : R →+* S) (f : PowerSeries R)
    (P : MvPolynomial ℕ R[X]) :
    evalADE (PowerSeries.map i f) (MvPolynomial.map (Polynomial.mapRingHom i) P) =
      PowerSeries.map i (evalADE f P) := by
  unfold evalADE
  rw [MvPolynomial.eval₂_map, MvPolynomial.eval₂_comp_left (PowerSeries.map i)]
  congr 1
  · ext n <;> simp
  · funext j
    exact dq_iter_map i f j

/-- Hypertranscendence passes down along injections of coefficient rings. -/
lemma Hypertranscendental.of_map {R S : Type*} [CommRing R] [CommRing S] {i : R →+* S}
    (hi : Function.Injective i) {f : PowerSeries R}
    (h : Hypertranscendental (PowerSeries.map i f)) : Hypertranscendental f := by
  intro P hP hf
  refine h (MvPolynomial.map (Polynomial.mapRingHom i) P) ?_ ?_
  · intro h0
    apply hP
    have hinj : Function.Injective (Polynomial.mapRingHom i) := Polynomial.map_injective i hi
    exact MvPolynomial.map_injective _ hinj (by rw [map_zero]; exact h0)
  · rw [evalADE_map, hf, map_zero]

lemma poly_clear {O K : Type*} [CommRing O] [IsDomain O] [Field K] [Algebra O K]
    [IsFractionRing O K] (p : K[X]) :
    ∃ b : O, b ≠ 0 ∧ ∃ p' : O[X], p'.map (algebraMap O K) = Polynomial.C (algebraMap O K b) * p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨b, hb, p', hp'⟩ := hp
    obtain ⟨d, hd, q', hq'⟩ := hq
    refine ⟨b * d, mul_ne_zero hb hd, Polynomial.C d * p' + Polynomial.C b * q', ?_⟩
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, hp', hq', Polynomial.map_C,
      Polynomial.map_C, map_mul, map_mul]
    ring
  | monomial n x =>
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := O) x
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    refine ⟨b, hb0, Polynomial.monomial n a, ?_⟩
    have : algebraMap O K b ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective O K)]; exact hb0
    rw [Polynomial.map_monomial, Polynomial.C_mul_monomial, mul_div_cancel₀ _ this]

lemma mvPoly_clear {O K : Type*} [CommRing O] [IsDomain O] [Field K] [Algebra O K]
    [IsFractionRing O K] (P : MvPolynomial ℕ K[X]) :
    ∃ b : O, b ≠ 0 ∧ ∃ P' : MvPolynomial ℕ O[X],
      MvPolynomial.map (Polynomial.mapRingHom (algebraMap O K)) P' =
        MvPolynomial.C (Polynomial.C (algebraMap O K b)) * P := by
  induction P using MvPolynomial.induction_on with
  | C p =>
    obtain ⟨b, hb, p', hp'⟩ := poly_clear (O := O) p
    refine ⟨b, hb, MvPolynomial.C p', ?_⟩
    rw [MvPolynomial.map_C, Polynomial.coe_mapRingHom, hp', map_mul]
  | add p q hp hq =>
    obtain ⟨b, hb, p', hp'⟩ := hp
    obtain ⟨d, hd, q', hq'⟩ := hq
    refine ⟨b * d, mul_ne_zero hb hd, MvPolynomial.C (Polynomial.C d) * p' +
      MvPolynomial.C (Polynomial.C b) * q', ?_⟩
    rw [map_add, map_mul, map_mul, hp', hq', MvPolynomial.map_C, MvPolynomial.map_C]
    simp only [Polynomial.coe_mapRingHom, Polynomial.map_C, map_mul]
    ring
  | mul_X p i hp =>
    obtain ⟨b, hb, p', hp'⟩ := hp
    exact ⟨b, hb, p' * MvPolynomial.X i, by rw [map_mul, hp', MvPolynomial.map_X, mul_assoc]⟩

/-- From a domain to its fraction field. -/
lemma Hypertranscendental.fraction {O K : Type*} [CommRing O] [IsDomain O] [Field K] [Algebra O K]
    [IsFractionRing O K] {f : PowerSeries O} (h : Hypertranscendental f) :
    Hypertranscendental (PowerSeries.map (algebraMap O K) f) := by
  intro P hP hf
  obtain ⟨b, hb, P', hP'⟩ := mvPoly_clear (O := O) P
  have hinj := IsFractionRing.injective O K
  refine h P' ?_ ?_
  · rintro rfl
    rw [map_zero] at hP'
    rcases mul_eq_zero.1 hP'.symm with h1 | h1
    · rw [MvPolynomial.C_eq_zero, Polynomial.C_eq_zero, map_eq_zero_iff _ hinj] at h1
      exact hb h1
    · exact hP h1
  · have h1 := evalADE_map (algebraMap O K) f P'
    rw [hP'] at h1
    have h2 : evalADE (PowerSeries.map (algebraMap O K) f)
        (MvPolynomial.C (Polynomial.C (algebraMap O K b)) * P) = 0 := by
      have h3 := hf
      unfold evalADE at h3 ⊢
      rw [MvPolynomial.eval₂_mul, h3, mul_zero]
    rw [h2] at h1
    have hinj' : Function.Injective (PowerSeries.map (algebraMap O K)) := by
      intro x y hxy
      ext n
      apply hinj
      have := congrArg (PowerSeries.coeff n) hxy
      simpa [PowerSeries.coeff_map] using this
    exact hinj' (by rw [← h1, map_zero])

lemma evalADE_monomial {R : Type*} [CommRing R] (g : PowerSeries R) (u : ℕ →₀ ℕ) (d : ℕ) (y : R) :
    evalADE g (MvPolynomial.monomial u (Polynomial.monomial d y)) =
      PowerSeries.C y * evalADE g (MvPolynomial.monomial u (Polynomial.monomial d 1)) := by
  unfold evalADE
  rw [MvPolynomial.eval₂_monomial, MvPolynomial.eval₂_monomial, ← mul_assoc]
  congr 1
  have : (Polynomial.monomial d y : R[X]) = Polynomial.C y * Polynomial.monomial d 1 := by
    rw [Polynomial.C_mul_monomial, mul_one]
  rw [this, map_mul]
  simp

/-- Applying an `F`-linear functional to the coefficients of a differential polynomial. -/
lemma functional_apply {F L : Type*} [Field F] [Field L] [Algebra F L] (ℓ : L →ₗ[F] F)
    (f : PowerSeries F) (P : MvPolynomial ℕ L[X]) :
    ∃ P' : MvPolynomial ℕ F[X],
      (∀ u e, (P'.coeff u).coeff e = ℓ ((P.coeff u).coeff e)) ∧
      ∀ n, PowerSeries.coeff n (evalADE f P') =
        ℓ (PowerSeries.coeff n (evalADE (PowerSeries.map (algebraMap F L) f) P)) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨p', h1, h2⟩ := hp
    obtain ⟨q', h3, h4⟩ := hq
    refine ⟨p' + q', fun u e => by simp [h1, h3], fun n => ?_⟩
    have h5 := h2 n
    have h6 := h4 n
    unfold evalADE at h5 h6 ⊢
    rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_add, map_add, map_add, map_add, h5, h6]
  | monomial u a =>
    induction a using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨p', h1, h2⟩ := hp
      obtain ⟨q', h3, h4⟩ := hq
      refine ⟨p' + q', fun w e => by rw [map_add]; simp [h1, h3], fun n => ?_⟩
      have h5 := h2 n
      have h6 := h4 n
      unfold evalADE at h5 h6 ⊢
      rw [MvPolynomial.eval₂_add, map_add (MvPolynomial.monomial u), MvPolynomial.eval₂_add,
        map_add, map_add, map_add, h5, h6]
    | monomial d x =>
      refine ⟨MvPolynomial.monomial u (Polynomial.monomial d (ℓ x)), fun w e => ?_, fun n => ?_⟩
      · rw [MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
        split_ifs
        · rw [Polynomial.coeff_monomial, Polynomial.coeff_monomial]
          split_ifs <;> simp
        · simp
      · have hmap := evalADE_map (algebraMap F L) f
          (MvPolynomial.monomial u (Polynomial.monomial d 1))
        rw [MvPolynomial.map_monomial, Polynomial.coe_mapRingHom, Polynomial.map_monomial,
          map_one] at hmap
        rw [evalADE_monomial, evalADE_monomial (y := x), hmap, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_map, mul_comm x, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

/-- Hypertranscendence is insensitive to extension of the field of constants. -/
theorem Hypertranscendental.extend {F L : Type*} [Field F] [Field L] [Algebra F L]
    {f : PowerSeries F} (h : Hypertranscendental f) :
    Hypertranscendental (PowerSeries.map (algebraMap F L) f) := by
  intro P hP hf
  obtain ⟨u, hu⟩ := MvPolynomial.ne_zero_iff.1 hP
  obtain ⟨e, he⟩ : ∃ e, (P.coeff u).coeff e ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hu (Polynomial.ext (by simpa using hcon))
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : L →ₗ[F] F, ℓ ((P.coeff u).coeff e) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact he ((Module.forall_dual_apply_eq_zero_iff F _).1 hcon)
  obtain ⟨P', h1, h2⟩ := functional_apply ℓ f P
  refine h P' ?_ ?_
  · rintro rfl
    apply hℓ
    rw [← h1]; simp
  · ext n
    rw [h2, hf]; simp

/-- **Theorem A, last sentence.**  `K = Frac O`, `F ⊂ K`, `F ⊂ L`, and the coefficients of `f` lie
in `F`: hypertranscendence over `O` gives hypertranscendence over `L`. -/
theorem Hypertranscendental.transfer {O K F L : Type*} [CommRing O] [IsDomain O] [Field K]
    [Algebra O K] [IsFractionRing O K] [Field F] [Algebra F K] [Field L] [Algebra F L]
    {f : PowerSeries O} {f₀ : PowerSeries F}
    (hf₀ : PowerSeries.map (algebraMap F K) f₀ = PowerSeries.map (algebraMap O K) f)
    (h : Hypertranscendental f) : Hypertranscendental (PowerSeries.map (algebraMap F L) f₀) := by
  have h1 : Hypertranscendental (PowerSeries.map (algebraMap F K) f₀) := by
    rw [hf₀]; exact h.fraction
  exact (h1.of_map (algebraMap F K).injective).extend

/-- The evaluation `L(q) → L⸨q⸩` used in `Hypertranscendental.ratFunc` exists. -/
lemma exists_ratFunc_hom {L 𝓚 : Type*} [Field L] [Field 𝓚] [Algebra L[X] 𝓚]
    [IsFractionRing L[X] 𝓚] : ∃ φ : 𝓚 →+* L⸨X⸩, ∀ p : L[X],
      φ (algebraMap L[X] 𝓚 p) = HahnSeries.ofPowerSeries ℤ L (p : PowerSeries L) := by
  let g : L[X] →+* L⸨X⸩ :=
    (HahnSeries.ofPowerSeries ℤ L).comp (Polynomial.coeToPowerSeries.ringHom (R := L))
  have hg : Function.Injective g :=
    HahnSeries.ofPowerSeries_injective.comp (Polynomial.coe_injective L)
  exact ⟨IsFractionRing.lift hg, fun p => IsFractionRing.lift_algebraMap hg p⟩

/-- Coefficients in the field of rational functions: `𝓚 = L(q)`, evaluated in `L⸨q⸩`. -/
theorem Hypertranscendental.ratFunc {L 𝓚 : Type*} [Field L] [Field 𝓚] [Algebra L[X] 𝓚]
    [IsFractionRing L[X] 𝓚] {f : PowerSeries L} (h : Hypertranscendental f)
    (φ : 𝓚 →+* L⸨X⸩)
    (hφ : ∀ p : L[X], φ (algebraMap L[X] 𝓚 p) = HahnSeries.ofPowerSeries ℤ L (p : PowerSeries L))
    (P : MvPolynomial ℕ 𝓚) (hP : P ≠ 0) :
    MvPolynomial.eval₂ φ (fun j => D^[j] (HahnSeries.ofPowerSeries ℤ L f)) P ≠ 0 := by
  intro h0
  have hinj := IsFractionRing.injective L[X] 𝓚
  obtain ⟨b, hb, P', hP'⟩ : ∃ b : L[X], b ≠ 0 ∧ ∃ P' : MvPolynomial ℕ L[X],
      MvPolynomial.map (algebraMap L[X] 𝓚) P' = MvPolynomial.C (algebraMap L[X] 𝓚 b) * P := by
    clear h0 hP
    induction P using MvPolynomial.induction_on with
    | C x =>
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := L[X]) x
      have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
      have : algebraMap L[X] 𝓚 b ≠ 0 := by
        rw [Ne, map_eq_zero_iff _ hinj]; exact hb0
      exact ⟨b, hb0, MvPolynomial.C a, by
        rw [MvPolynomial.map_C, ← map_mul, mul_div_cancel₀ _ this]⟩
    | add p q hp hq =>
      obtain ⟨b, hb, p', hp'⟩ := hp
      obtain ⟨d, hd, q', hq'⟩ := hq
      refine ⟨b * d, mul_ne_zero hb hd, MvPolynomial.C d * p' + MvPolynomial.C b * q', ?_⟩
      rw [map_add, map_mul, map_mul, hp', hq', MvPolynomial.map_C, MvPolynomial.map_C, map_mul,
        map_mul]
      ring
    | mul_X p i hp =>
      obtain ⟨b, hb, p', hp'⟩ := hp
      exact ⟨b, hb, p' * MvPolynomial.X i, by rw [map_mul, hp', MvPolynomial.map_X, mul_assoc]⟩
  refine h P' ?_ ?_
  · rintro rfl
    rw [map_zero] at hP'
    rcases mul_eq_zero.1 hP'.symm with h1 | h1
    · rw [MvPolynomial.C_eq_zero, map_eq_zero_iff _ hinj] at h1
      exact hb h1
    · exact hP h1
  · apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [map_zero, evalADE, MvPolynomial.eval₂_comp_left (HahnSeries.ofPowerSeries ℤ L)]
    have h1 := congrArg (MvPolynomial.eval₂ φ
      (fun j => D^[j] (HahnSeries.ofPowerSeries ℤ L f))) hP'
    rw [MvPolynomial.eval₂_mul, h0, mul_zero, MvPolynomial.eval₂_map] at h1
    rw [← h1]
    congr 1
    · exact RingHom.ext fun p => (hφ p).symm
    · funext j
      exact (D_iter_ofPS f j).symm

end

end HT

#print axioms HT.Hypertranscendental.transfer
#print axioms HT.Hypertranscendental.ratFunc
