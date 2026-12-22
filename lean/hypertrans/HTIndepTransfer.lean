import HTTransfer
import HTIndep

/-!
# Theorem 2.10, change of the coefficient field

The arguments of `HTTransfer.lean` for a family of series.
-/

namespace HT

open Polynomial LaurentSeries

noncomputable section

variable {ι : Type*}

lemma evalADEs_map {R S : Type*} [CommRing R] [CommRing S] (i : R →+* S) (f : ι → PowerSeries R)
    (P : MvPolynomial (ι × ℕ) R[X]) :
    evalADEs (fun k => PowerSeries.map i (f k)) (MvPolynomial.map (Polynomial.mapRingHom i) P) =
      PowerSeries.map i (evalADEs f P) := by
  unfold evalADEs
  rw [MvPolynomial.eval₂_map, MvPolynomial.eval₂_comp_left (PowerSeries.map i)]
  congr 1
  · ext n <;> simp
  · funext j
    exact dq_iter_map i (f j.1) j.2

/-- Independence passes down along injections of coefficient rings. -/
lemma DiffIndep.of_map {R S : Type*} [CommRing R] [CommRing S] {i : R →+* S}
    (hi : Function.Injective i) {f : ι → PowerSeries R}
    (h : DiffIndep (fun k => PowerSeries.map i (f k))) : DiffIndep f := by
  intro P hP hf
  refine h (MvPolynomial.map (Polynomial.mapRingHom i) P) ?_ ?_
  · intro h0
    apply hP
    have hinj : Function.Injective (Polynomial.mapRingHom i) := Polynomial.map_injective i hi
    exact MvPolynomial.map_injective _ hinj (by rw [map_zero]; exact h0)
  · rw [evalADEs_map, hf, map_zero]

lemma mvPoly_clear' {O K : Type*} [CommRing O] [IsDomain O] [Field K] [Algebra O K]
    [IsFractionRing O K] (P : MvPolynomial (ι × ℕ) K[X]) :
    ∃ b : O, b ≠ 0 ∧ ∃ P' : MvPolynomial (ι × ℕ) O[X],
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
lemma DiffIndep.fraction {O K : Type*} [CommRing O] [IsDomain O] [Field K] [Algebra O K]
    [IsFractionRing O K] {f : ι → PowerSeries O} (h : DiffIndep f) :
    DiffIndep (fun k => PowerSeries.map (algebraMap O K) (f k)) := by
  intro P hP hf
  obtain ⟨b, hb, P', hP'⟩ := mvPoly_clear' (O := O) P
  have hinj := IsFractionRing.injective O K
  refine h P' ?_ ?_
  · rintro rfl
    rw [map_zero] at hP'
    rcases mul_eq_zero.1 hP'.symm with h1 | h1
    · rw [MvPolynomial.C_eq_zero, Polynomial.C_eq_zero, map_eq_zero_iff _ hinj] at h1
      exact hb h1
    · exact hP h1
  · have h1 := evalADEs_map (algebraMap O K) f P'
    rw [hP'] at h1
    have h2 : evalADEs (fun k => PowerSeries.map (algebraMap O K) (f k))
        (MvPolynomial.C (Polynomial.C (algebraMap O K b)) * P) = 0 := by
      have h3 := hf
      unfold evalADEs at h3 ⊢
      rw [MvPolynomial.eval₂_mul, h3, mul_zero]
    rw [h2] at h1
    have hinj' : Function.Injective (PowerSeries.map (algebraMap O K)) := by
      intro x y hxy
      ext n
      apply hinj
      have := congrArg (PowerSeries.coeff n) hxy
      simpa [PowerSeries.coeff_map] using this
    exact hinj' (by rw [← h1, map_zero])

lemma evalADEs_monomial {R : Type*} [CommRing R] (g : ι → PowerSeries R) (u : ι × ℕ →₀ ℕ) (d : ℕ) (y : R) :
    evalADEs g (MvPolynomial.monomial u (Polynomial.monomial d y)) =
      PowerSeries.C y * evalADEs g (MvPolynomial.monomial u (Polynomial.monomial d 1)) := by
  unfold evalADEs
  rw [MvPolynomial.eval₂_monomial, MvPolynomial.eval₂_monomial, ← mul_assoc]
  congr 1
  have : (Polynomial.monomial d y : R[X]) = Polynomial.C y * Polynomial.monomial d 1 := by
    rw [Polynomial.C_mul_monomial, mul_one]
  rw [this, map_mul]
  simp

/-- Applying an `F`-linear functional to the coefficients of a differential polynomial. -/
lemma functional_apply' {F L : Type*} [Field F] [Field L] [Algebra F L] (ℓ : L →ₗ[F] F)
    (f : ι → PowerSeries F) (P : MvPolynomial (ι × ℕ) L[X]) :
    ∃ P' : MvPolynomial (ι × ℕ) F[X],
      (∀ u e, (P'.coeff u).coeff e = ℓ ((P.coeff u).coeff e)) ∧
      ∀ n, PowerSeries.coeff n (evalADEs f P') =
        ℓ (PowerSeries.coeff n (evalADEs (fun k => PowerSeries.map (algebraMap F L) (f k)) P)) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨p', h1, h2⟩ := hp
    obtain ⟨q', h3, h4⟩ := hq
    refine ⟨p' + q', fun u e => by simp [h1, h3], fun n => ?_⟩
    have h5 := h2 n
    have h6 := h4 n
    unfold evalADEs at h5 h6 ⊢
    rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_add, map_add, map_add, map_add, h5, h6]
  | monomial u a =>
    induction a using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨p', h1, h2⟩ := hp
      obtain ⟨q', h3, h4⟩ := hq
      refine ⟨p' + q', fun w e => by rw [map_add]; simp [h1, h3], fun n => ?_⟩
      have h5 := h2 n
      have h6 := h4 n
      unfold evalADEs at h5 h6 ⊢
      rw [MvPolynomial.eval₂_add, map_add (MvPolynomial.monomial u), MvPolynomial.eval₂_add,
        map_add, map_add, map_add, h5, h6]
    | monomial d x =>
      refine ⟨MvPolynomial.monomial u (Polynomial.monomial d (ℓ x)), fun w e => ?_, fun n => ?_⟩
      · rw [MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
        split_ifs
        · rw [Polynomial.coeff_monomial, Polynomial.coeff_monomial]
          split_ifs <;> simp
        · simp
      · have hmap := evalADEs_map (algebraMap F L) f
          (MvPolynomial.monomial u (Polynomial.monomial d 1))
        rw [MvPolynomial.map_monomial, Polynomial.coe_mapRingHom, Polynomial.map_monomial,
          map_one] at hmap
        rw [evalADEs_monomial, evalADEs_monomial (y := x), hmap, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_map, mul_comm x, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

/-- Independence is insensitive to extension of the field of constants. -/
theorem DiffIndep.extend {F L : Type*} [Field F] [Field L] [Algebra F L]
    {f : ι → PowerSeries F} (h : DiffIndep f) :
    DiffIndep (fun k => PowerSeries.map (algebraMap F L) (f k)) := by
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
  obtain ⟨P', h1, h2⟩ := functional_apply' ℓ f P
  refine h P' ?_ ?_
  · rintro rfl
    apply hℓ
    rw [← h1]; simp
  · ext n
    rw [h2, hf]; simp

/-- **Theorem 2.10, last sentence.**  `K = Frac O`, `F ⊂ K`, `F ⊂ L`, and the coefficients of `f` lie
in `F`: independence over `O` gives independence over `L`. -/
theorem DiffIndep.transfer {O K F L : Type*} [CommRing O] [IsDomain O] [Field K]
    [Algebra O K] [IsFractionRing O K] [Field F] [Algebra F K] [Field L] [Algebra F L]
    {f : ι → PowerSeries O} {f₀ : ι → PowerSeries F}
    (hf₀ : ∀ k, PowerSeries.map (algebraMap F K) (f₀ k) = PowerSeries.map (algebraMap O K) (f k))
    (h : DiffIndep f) : DiffIndep (fun k => PowerSeries.map (algebraMap F L) (f₀ k)) := by
  have h1 : DiffIndep (fun k => PowerSeries.map (algebraMap F K) (f₀ k)) := by
    rw [funext hf₀]; exact h.fraction
  exact (h1.of_map (algebraMap F K).injective).extend


end

end HT
#print axioms HT.DiffIndep.transfer
