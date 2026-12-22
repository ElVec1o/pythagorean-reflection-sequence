import HTRecForm
import HTUV

/-!
# The coefficients of `U` and `V` satisfy no algebraic difference equation

`NoRec u`: for every nonzero `P` with coefficients in `K[X]`, and every `m`, there is an arithmetic progression `c + dk` such that
`P(n, u_n, u_{n+1}, …) ≠ 0` for `n = c + dk + j`, all `k` and all `j < m`.  Consequences: `NoRec.not_ap`, the zeros contain no tail of an
arithmetic progression; `NoRec.window`, both statements for a polynomial `P(X, Y_0, …, Y_r)`.
`recU_noRec`, `recV_noRec`: `NoRec` for every series with the closed form of `U`, `V`, over every field of characteristic 0.
-/

namespace HT

open Polynomial Filter

noncomputable section

/-- No algebraic difference equation, in the strong form. -/
def NoRec {K : Type*} [Field K] (u : ℕ → K) : Prop :=
  ∀ P : MvPolynomial ℕ K[X], P ≠ 0 → ∀ m : ℕ, ∃ c d : ℕ, 0 < d ∧ ∀ k, ∀ j < m, recVal u P (c + d * k + j) ≠ 0

section Consequences
variable {K : Type*} [Field K] {u : ℕ → K}

/-- The zeros contain no tail of an arithmetic progression. -/
theorem NoRec.not_ap (h : NoRec u) {P : MvPolynomial ℕ K[X]} (hP : P ≠ 0) (a : ℕ) {m : ℕ} (hm : 0 < m) :
    ¬ ∀ᶠ k in atTop, recVal u P (a + m * k) = 0 := by
  intro hcon
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hcon
  obtain ⟨c, d, hd, H⟩ := h P hP m
  set n := c + d * (a + m * k₀) with hn
  have hle : a + m * k₀ ≤ n := (Nat.le_mul_of_pos_left _ hd).trans (Nat.le_add_left _ _)
  -- the first member of the progression from `n` on
  obtain ⟨j, hj, k, hk⟩ : ∃ j < m, ∃ k, n + j = a + m * k := by
    have h1 := Nat.mod_add_div (n - a) m
    have h2 := Nat.mod_lt (n - a) hm
    rcases Nat.eq_zero_or_pos ((n - a) % m) with h0 | h0
    · exact ⟨0, hm, (n - a) / m, by omega⟩
    · exact ⟨m - (n - a) % m, by omega, (n - a) / m + 1, by rw [mul_add, mul_one]; omega⟩
  refine H (a + m * k₀) j hj ?_
  rw [← hn, hk]
  refine hk₀ k ?_
  by_contra hlt
  have h3 : m * k < m * k₀ := Nat.mul_lt_mul_of_pos_left (not_le.1 hlt) hm
  omega

/-- The value of a polynomial `P(X, Y_0, …, Y_r)` at `(n, u_n, …, u_{n+r})`. -/
abbrev winVal {r : ℕ} (u : ℕ → K) (P : MvPolynomial (Option (Fin (r + 1))) K) (n : ℕ) : K :=
  MvPolynomial.eval (fun o => o.elim (n : K) fun i => u (n + i)) P

/-- `P(X, Y_0, …, Y_r)` with the variables numbered by `ℕ`. -/
def winP {r : ℕ} : MvPolynomial (Option (Fin (r + 1))) K →+* MvPolynomial ℕ K[X] :=
  (MvPolynomial.rename (Fin.val : Fin (r + 1) → ℕ)).toRingHom.comp
    (MvPolynomial.optionEquivRight K (Fin (r + 1))).toRingHom

lemma winP_injective {r : ℕ} : Function.Injective (winP (K := K) (r := r)) :=
  (MvPolynomial.rename_injective _ Fin.val_injective).comp (MvPolynomial.optionEquivRight K (Fin (r + 1))).injective

lemma recVal_winP {r : ℕ} (P : MvPolynomial (Option (Fin (r + 1))) K) (n : ℕ) :
    recVal u (winP P) n = winVal u P n := by
  have : (MvPolynomial.eval₂Hom (Polynomial.evalRingHom (n : K)) fun j => u (n + j)).comp winP =
      MvPolynomial.eval (fun o : Option (Fin (r + 1)) => o.elim (n : K) fun i => u (n + i)) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [winP, MvPolynomial.optionEquivRight_C]
    · intro o
      cases o with
      | none => simp [winP, MvPolynomial.optionEquivRight_X_none]
      | some i => simp [winP, MvPolynomial.optionEquivRight_X_some]
  exact congrArg (fun F : MvPolynomial (Option (Fin (r + 1))) K →+* K => F P) this

/-- **Theorem R, finite windows.**  For `P(X, Y_0, …, Y_r) ≠ 0`: the numbers `P(n, u_n, …, u_{n+r})` are all nonzero along some
arithmetic progression, and they do not vanish at all large members of any arithmetic progression. -/
theorem NoRec.window (h : NoRec u) {r : ℕ} (P : MvPolynomial (Option (Fin (r + 1))) K) (hP : P ≠ 0) :
    (∃ c d : ℕ, 0 < d ∧ ∀ k, winVal u P (c + d * k) ≠ 0) ∧
      ∀ a m : ℕ, 0 < m → ¬ ∀ᶠ k in atTop, winVal u P (a + m * k) = 0 := by
  have hP' : winP P ≠ 0 := (map_ne_zero_iff _ winP_injective).2 hP
  constructor
  · obtain ⟨c, d, hd, H⟩ := h _ hP' 1
    exact ⟨c, d, hd, fun k => by rw [← recVal_winP]; exact H k 0 one_pos⟩
  · intro a m hm
    have := h.not_ap hP' a hm
    simpa only [recVal_winP] using this

/-- In particular the equation does not hold for all large `n`. -/
theorem NoRec.not_eventually (h : NoRec u) {r : ℕ} (P : MvPolynomial (Option (Fin (r + 1))) K) (hP : P ≠ 0) :
    ¬ ∀ᶠ n in atTop, winVal u P n = 0 := fun hcon =>
  (h.window P hP).2 0 1 one_pos (by simpa using hcon)

end Consequences

/-! ### From `ℤ` to a field of characteristic 0 -/

section Transfer
variable {K : Type*} [Field K]

lemma recVal_monomial {R : Type*} [CommRing R] (u : ℕ → R) (v : ℕ →₀ ℕ) (d : ℕ) (y : R) (n : ℕ) :
    recVal u (MvPolynomial.monomial v (Polynomial.monomial d y)) n =
      y * recVal u (MvPolynomial.monomial v (Polynomial.monomial d 1)) n := by
  simp only [recVal, MvPolynomial.eval₂_monomial, Polynomial.coe_evalRingHom, Polynomial.eval_monomial]
  ring

/-- Applying a linear functional to the coefficients. -/
lemma functional_rec [Algebra ℚ K] (ℓ : K →ₗ[ℚ] ℚ) (u : ℕ → ℚ) (P : MvPolynomial ℕ K[X]) :
    ∃ P' : MvPolynomial ℕ ℚ[X], (∀ v e, (P'.coeff v).coeff e = ℓ ((P.coeff v).coeff e)) ∧
      ∀ n, recVal u P' n = ℓ (recVal (fun k => algebraMap ℚ K (u k)) P n) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨p', h1, h2⟩ := hp
    obtain ⟨q', h3, h4⟩ := hq
    exact ⟨p' + q', fun v e => by simp [h1, h3], fun n => by rw [recVal_add, recVal_add, map_add, h2, h4]⟩
  | monomial v a =>
    induction a using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨p', h1, h2⟩ := hp
      obtain ⟨q', h3, h4⟩ := hq
      exact ⟨p' + q', fun w e => by rw [map_add]; simp [h1, h3], fun n => by
        rw [map_add, recVal_add, recVal_add, map_add, h2, h4]⟩
    | monomial d x =>
      refine ⟨MvPolynomial.monomial v (Polynomial.monomial d (ℓ x)), fun w e => ?_, fun n => ?_⟩
      · rw [MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
        split_ifs
        · rw [Polynomial.coeff_monomial, Polynomial.coeff_monomial]
          split_ifs <;> simp
        · simp
      · have hmap := recVal_map (algebraMap ℚ K) u (MvPolynomial.monomial v (Polynomial.monomial d 1)) n
        rw [MvPolynomial.map_monomial, Polynomial.coe_mapRingHom, Polynomial.map_monomial, map_one] at hmap
        rw [recVal_monomial, recVal_monomial (y := x), hmap, mul_comm x, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

/-- From integers: `u = x/2`. -/
theorem RecGood.noRec [CharZero K] {x : ℕ → ℤ} (hx : RecGood x) {u : ℕ → K} (hu : ∀ n, 2 * u n = (x n : K)) : NoRec u := by
  intro P hP m
  let _ : Algebra ℚ K := DivisionRing.toRatAlgebra
  -- `Y ↦ Y/2`
  let φ : K → MvPolynomial ℕ K[X] →+* MvPolynomial ℕ K[X] := fun s =>
    MvPolynomial.eval₂Hom MvPolynomial.C fun j => MvPolynomial.C (C s) * MvPolynomial.X j
  have hφ : φ 2 (φ 2⁻¹ P) = P := by
    have : (φ 2).comp (φ 2⁻¹) = RingHom.id _ := by
      apply MvPolynomial.ringHom_ext
      · intro p; simp [φ]
      · intro j
        simp only [φ, RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
          MvPolynomial.eval₂_X, RingHom.id_apply]
        rw [← mul_assoc, ← MvPolynomial.C_mul, ← C_mul, inv_mul_cancel₀ two_ne_zero, C_1, MvPolynomial.C_1, one_mul]
    exact congrArg (fun F : MvPolynomial ℕ K[X] →+* MvPolynomial ℕ K[X] => F P) this
  set P₁ := φ 2⁻¹ P with hP₁
  have hP₁0 : P₁ ≠ 0 := fun h => hP (by rw [← hφ, h, map_zero])
  have hval₁ : ∀ n, recVal (fun k => ((x k : ℤ) : K)) P₁ n = recVal u P n := by
    intro n
    have : (MvPolynomial.eval₂Hom (Polynomial.evalRingHom (n : K)) fun j => ((x (n + j) : ℤ) : K)).comp (φ 2⁻¹) =
        MvPolynomial.eval₂Hom (Polynomial.evalRingHom (n : K)) fun j => u (n + j) := by
      apply MvPolynomial.ringHom_ext
      · intro p; simp [φ]
      · intro j
        simp only [φ, RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
          MvPolynomial.eval₂_X, Polynomial.coe_evalRingHom, Polynomial.eval_C]
        rw [← hu, inv_mul_cancel_left₀ two_ne_zero]
    exact congrArg (fun F : MvPolynomial ℕ K[X] →+* K => F P) this
  -- a functional
  obtain ⟨v, hv⟩ := MvPolynomial.ne_zero_iff.1 hP₁0
  obtain ⟨e, he⟩ : ∃ e, (P₁.coeff v).coeff e ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hv (Polynomial.ext (by simpa using hcon))
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : K →ₗ[ℚ] ℚ, ℓ ((P₁.coeff v).coeff e) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact he ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 hcon)
  obtain ⟨P₂, h1, h2⟩ := functional_rec ℓ (fun k => ((x k : ℤ) : ℚ)) P₁
  simp only [map_intCast] at h2
  have hP₂0 : P₂ ≠ 0 := by
    rintro rfl
    apply hℓ
    rw [← h1]; simp
  -- denominators
  obtain ⟨b, hb, P₃, hP₃⟩ := mvPoly_clear (O := ℤ) P₂
  have hb' : algebraMap ℤ ℚ b ≠ 0 := by simpa using hb
  have hP₃0 : P₃ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hP₃
    rcases mul_eq_zero.1 hP₃.symm with h3 | h3
    · rw [MvPolynomial.C_eq_zero, Polynomial.C_eq_zero] at h3
      exact hb' h3
    · exact hP₂0 h3
  obtain ⟨c, d, hd, H⟩ := hx.run P₃ hP₃0 m
  refine ⟨c, d, hd, fun k j hj h0 => H k j hj ?_⟩
  have h3 := recVal_map (algebraMap ℤ ℚ) x P₃ (c + d * k + j)
  rw [hP₃, recVal_mul] at h3
  simp only [eq_intCast] at h3 h2
  rw [h2, hval₁, h0, map_zero, mul_zero] at h3
  exact_mod_cast h3.symm

end Transfer

/-! ### The closed forms -/

section Closed
variable {K : Type} [Field K] [CharZero K]

/-- `x_{2m} = [q^m] 2H_0`, `x_{2m+1} = [q^{m+1}] 2qH_1`. -/
def recX (𝓡 : RecForms) (t : ℕ) : ℤ :=
  if t % 2 = 0 then PowerSeries.coeff (t / 2) (PhiS 𝓡.F ℤ) else PowerSeries.coeff (t / 2 + 1) (PsiS 𝓡.F 𝓡.O ℤ)

lemma recX_even (𝓡 : RecForms) (m : ℕ) : recX 𝓡 (2 * m) = PowerSeries.coeff m (PhiS 𝓡.F ℤ) := by
  rw [recX, if_pos (by omega), show 2 * m / 2 = m by omega]

lemma recX_odd (𝓡 : RecForms) (m : ℕ) : recX 𝓡 (2 * m + 1) = PowerSeries.coeff (m + 1) (PsiS 𝓡.F 𝓡.O ℤ) := by
  rw [recX, if_neg (by omega), show (2 * m + 1) / 2 = m by omega]

theorem recX_good (𝓡 : RecForms) : RecGood (recX 𝓡) := fun _ hn hp =>
  recAt_forms 𝓡 (by omega) hp (recX_even 𝓡) (recX_odd 𝓡)

/-- The odd part of `H` from the closed form. -/
lemma odd_of_closed' {c g n0 n1 H : PowerSeries K}
    (h : (⟨0, 1⟩ : Xser K) * algebraMap _ (Xser K) c * algebraMap _ (Xser K) g ^ 2 * evod H =
      (1 + ⟨0, 1⟩) ^ 2 * (algebraMap _ (Xser K) n0 + ⟨0, 1⟩ * algebraMap _ (Xser K) n1)) :
    c * g ^ 2 * (PowerSeries.X * oddPart H) = (1 + PowerSeries.X) * n0 + 2 * PowerSeries.X * n1 := by
  have e1 : (⟨0, 1⟩ : Xser K) * algebraMap _ (Xser K) c * algebraMap _ (Xser K) g ^ 2 * evod H =
      (c * g ^ 2) • (⟨0, 1⟩ * evod H) := by
    rw [Algebra.smul_def, map_mul, map_pow]; ring
  have e2 : (1 + ⟨0, 1⟩ : Xser K) ^ 2 * (algebraMap _ (Xser K) n0 + ⟨0, 1⟩ * algebraMap _ (Xser K) n1) =
      algebraMap _ (Xser K) ((1 + PowerSeries.X) * n0 + 2 * PowerSeries.X * n1) +
      (2 * n0 + (1 + PowerSeries.X) * n1) • ⟨0, 1⟩ := by
    rw [Algebra.smul_def]
    simp only [map_add, map_mul, map_one, map_ofNat]
    linear_combination (algebraMap _ (Xser K) n0 + ⟨0, 1⟩ * algebraMap _ (Xser K) n1 +
      2 * algebraMap _ (Xser K) n1) * om_sq (L := K)
  rw [e1, e2] at h
  have h3 := congrArg QuadraticAlgebra.re h
  rw [QuadraticAlgebra.re_smul, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.re_smul,
    show ∀ r : PowerSeries K, (algebraMap (PowerSeries K) (Xser K) r).re = r from fun _ => rfl] at h3
  simpa using h3

lemma noRec_of_sections (𝓡 : RecForms) {H : PowerSeries K}
    (h : (1 + 2 * FP K 1) * (2 * 𝓡.F.G PowerSeries.X (FP K 2) (FP K 0)) ^ 2 * evenPart H =
      2 * 𝓡.F.X PowerSeries.X (FP K 2) (FP K 0) (FP K 1) (FP K 3))
    (h' : (1 + 2 * FP K 1) * (2 * 𝓡.F.G PowerSeries.X (FP K 2) (FP K 0)) ^ 2 * (PowerSeries.X * oddPart H) =
      2 * 𝓡.O.X PowerSeries.X (FP K 2) (FP K 0) (FP K 1) (FP K 3)) :
    NoRec fun n => PowerSeries.coeff n H := by
  have hd : denS 𝓡.F K ≠ 0 := fun h0 => by
    have := denS_const 𝓡.F (R := K)
    rw [h0, map_zero] at this
    exact zero_ne_one this
  have h2 : (2 : PowerSeries K) ≠ 0 := by
    intro h0
    have := congrArg PowerSeries.constantCoeff h0
    rw [map_ofNat, map_zero] at this
    exact two_ne_zero this
  have e0 : PhiS 𝓡.F K = 2 * evenPart H := by
    apply mul_right_cancel₀ hd
    rw [PhiS_spec]
    apply mul_left_cancel₀ h2
    unfold numS denS
    linear_combination -h
  have e1 : PsiS 𝓡.F 𝓡.O K = 2 * (PowerSeries.X * oddPart H) := by
    apply mul_right_cancel₀ hd
    rw [PsiS_spec]
    apply mul_left_cancel₀ h2
    unfold numO denS
    linear_combination -h'
  have hC2 : (2 : PowerSeries K) = PowerSeries.C 2 := (map_ofNat _ 2).symm
  refine (recX_good 𝓡).noRec fun n => ?_
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have h3 := congrArg (PowerSeries.coeff m) (map_PhiS 𝓡.F (Int.castRingHom K))
    rw [e0, hC2, PowerSeries.coeff_map, PowerSeries.coeff_C_mul, evenPart, PowerSeries.coeff_mk] at h3
    rw [recX_even, ← h3]; rfl
  · have h3 := congrArg (PowerSeries.coeff (m + 1)) (map_PsiS 𝓡.F 𝓡.O (Int.castRingHom K))
    rw [e1, hC2, PowerSeries.coeff_map, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, oddPart, PowerSeries.coeff_mk] at h3
    rw [recX_odd, ← h3]; rfl

/-- **Theorem R′ for `V`** (in closed form). -/
theorem V_noRec {V : PowerSeries K} (h : IsClosedV V) : NoRec fun n => PowerSeries.coeff n V := by
  obtain ⟨hA, hB, hC, hE⟩ := evod_letters (L := K)
  have h1 := congrArg evod h
  rw [map_LV, map_RV, hA, hB, hC, hE, evod_X, LV_split _ _ _ _ _ om_sq, RV_split _ _ _ _ _ _ om_sq] at h1
  have h2 := even_of_closed h1
  have h3 := odd_of_closed' h1
  rw [XV_eq, ← GV_eq] at h2
  rw [XVo_eq, ← GV_eq] at h3
  exact noRec_of_sections recV h2 h3

/-- **Theorem R′ for `U`** (in closed form). -/
theorem U_noRec {U : PowerSeries K} (h : IsClosedU U) : NoRec fun n => PowerSeries.coeff n U := by
  obtain ⟨hA, hB, hC, hE⟩ := evod_letters (L := K)
  have h1 := congrArg evod h
  rw [map_LU, map_RU, hA, hB, hC, hE, evod_X, LU_split _ _ _ _ _ om_sq, RU_split _ _ _ _ _ _ om_sq] at h1
  have h2 := even_of_closed h1
  have h3 := odd_of_closed' h1
  rw [XU_eq, ← GU_eq] at h2
  rw [XUo_eq, ← GU_eq] at h3
  exact noRec_of_sections recU h2 h3

end Closed

end

end HT
#print axioms HT.NoRec.window
#print axioms HT.V_noRec
#print axioms HT.U_noRec
