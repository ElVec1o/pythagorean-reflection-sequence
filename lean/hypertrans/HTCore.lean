import HTBasic
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Data.Real.Basic

/-!
# The criterion at one point

Setting.  `O` is a commutative ring with an element `π`; `V` is a commutative `O`-algebra with an additive
valuation `v : V → ℝ ∪ {∞}`, nonnegative, for which the elements of valuation `0` are units
(so `V` is a valuation ring in the paper's use: the integers of a finite, or of the algebraic, extension
of `K = Frac O`), normalised by `v π = 1`.
-/

namespace HT

open Polynomial LaurentSeries

noncomputable section

/-- `d/dq` on formal power series. -/
abbrev dq {R : Type*} [CommRing R] (g : PowerSeries R) : PowerSeries R := PowerSeries.derivative R g

/-- The value `P(f, f', f'', …)` of a differential polynomial with coefficients in `R[q]`. -/
def evalADE {R : Type*} [CommRing R] (f : PowerSeries R) (P : MvPolynomial ℕ R[X]) :
    PowerSeries R :=
  MvPolynomial.eval₂ (Polynomial.coeToPowerSeries.ringHom) (fun j => dq^[j] f) P

variable {O V : Type*} [CommRing O] [CommRing V] [Algebra O V]

/-- The ideal `{x : v x ≥ μ}` ("`π^μ V`"). -/
def lvl (v : AddValuation V (WithTop ℝ)) (hv : ∀ x, 0 ≤ v x) (μ : ℝ) : Ideal V where
  carrier := {x | (μ : WithTop ℝ) ≤ v x}
  zero_mem' := by simp
  add_mem' := fun hx hy => v.map_le_add hx hy
  smul_mem' := fun z x hx => by
    simp only [Set.mem_setOf_eq, smul_eq_mul, v.map_mul] at hx ⊢
    exact hx.trans (le_add_of_nonneg_left (hv z))

/-- `O → V / I`. -/
def redHom (I : Ideal V) : O →+* V ⧸ I := (Ideal.Quotient.mk I).comp (algebraMap O V)

/-- `f ≡ P/Q` modulo `π^k` with `Q(0)` a unit of `O`, and the two-sided sequence `a : ℤ → V` gives,
modulo the ideal `I`, the coefficients of the expansion of `P/Q` in Laurent series in `s = q - c`
over `V / I`. -/
def ExpandsIdeal (π : O) (I : Ideal V) (f : PowerSeries O) (c : V) (a : ℤ → V) (k : ℕ) : Prop :=
  ∃ (P Q : O[X]) (y : (V ⧸ I)⸨X⸩),
    IsUnit (Q.coeff 0) ∧
    PowerSeries.C (π ^ k) ∣ (Q : PowerSeries O) * f - (P : PowerSeries O) ∧
    (∀ j, y.coeff j = Ideal.Quotient.mk I (a j)) ∧
    xpand (redHom I) (Ideal.Quotient.mk I c) Q * y = xpand (redHom I) (Ideal.Quotient.mk I c) P

/-- **Expansion of `f` at the point `c`, modulo `π^μ`.**
`f` is congruent modulo `π^k`, some `k ≥ μ`, to a rational function `P/Q` with `Q(0)` a unit of `O`, and
the two-sided sequence `a : ℤ → V` gives, modulo `{v ≥ μ}`, the coefficients of the expansion of
`P/Q` in Laurent series in `s = q - c` over `V / {v ≥ μ}`.  (`Q(c+s)` is invertible there, by
`isUnit_xpand`, so the expansion is unique.)  This is the image of `ι_c(f)` in `E_c / π^μ E_c`. -/
def ExpandsMod (π : O) (v : AddValuation V (WithTop ℝ)) (hv : ∀ x, 0 ≤ v x)
    (f : PowerSeries O) (c : V) (a : ℤ → V) (μ : ℝ) : Prop :=
  ∃ k : ℕ, μ ≤ k ∧ ExpandsIdeal π (lvl v hv μ) f c a k

/-! ### Rational relations: `d g = n` in `O⟦q⟧` and `d(c+s) y = n(c+s)` -/

section Rel

variable {A : Type*} [CommRing A] (ψ : O →+* A) (c : A)

/-- `y` is the expansion at `c` of the rational function `g`. -/
def Rel (g : PowerSeries O) (y : A⸨X⸩) : Prop :=
  ∃ d n : O[X], IsUnit (d.coeff 0) ∧ (d : PowerSeries O) * g = n ∧ xpand ψ c d * y = xpand ψ c n

variable {ψ c}

lemma isUnit_coeff_zero_mul {d e : O[X]} (hd : IsUnit (d.coeff 0)) (he : IsUnit (e.coeff 0)) :
    IsUnit ((d * e).coeff 0) := by
  rw [Polynomial.mul_coeff_zero]; exact hd.mul he

lemma Rel.poly (p : O[X]) : Rel ψ c (p : PowerSeries O) (xpand ψ c p) :=
  ⟨1, p, by simp, by simp, by simp⟩

lemma Rel.add {g g' : PowerSeries O} {y y' : A⸨X⸩} (h : Rel ψ c g y) (h' : Rel ψ c g' y') :
    Rel ψ c (g + g') (y + y') := by
  obtain ⟨d, n, hd, h1, h2⟩ := h
  obtain ⟨d', n', hd', h1', h2'⟩ := h'
  refine ⟨d * d', n * d' + n' * d, isUnit_coeff_zero_mul hd hd', ?_, ?_⟩
  · push_cast
    rw [← h1, ← h1']; ring
  · simp only [map_mul, map_add]
    rw [← h2, ← h2']; ring

lemma Rel.mul {g g' : PowerSeries O} {y y' : A⸨X⸩} (h : Rel ψ c g y) (h' : Rel ψ c g' y') :
    Rel ψ c (g * g') (y * y') := by
  obtain ⟨d, n, hd, h1, h2⟩ := h
  obtain ⟨d', n', hd', h1', h2'⟩ := h'
  refine ⟨d * d', n * n', isUnit_coeff_zero_mul hd hd', ?_, ?_⟩
  · push_cast
    rw [← h1, ← h1']; ring
  · simp only [map_mul]
    rw [← h2, ← h2']; ring

lemma Rel.neg {g : PowerSeries O} {y : A⸨X⸩} (h : Rel ψ c g y) : Rel ψ c (-g) (-y) := by
  have := (Rel.poly (ψ := ψ) (c := c) (-1)).mul h
  simpa using this

lemma Rel.sub {g g' : PowerSeries O} {y y' : A⸨X⸩} (h : Rel ψ c g y) (h' : Rel ψ c g' y') :
    Rel ψ c (g - g') (y - y') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact h.add h'.neg

lemma Rel.deriv {g : PowerSeries O} {y : A⸨X⸩} (h : Rel ψ c g y) : Rel ψ c (dq g) (D y) := by
  obtain ⟨d, n, hd, h1, h2⟩ := h
  refine ⟨d * d, d * Polynomial.derivative n - Polynomial.derivative d * n,
    isUnit_coeff_zero_mul hd hd, ?_, ?_⟩
  · have h3 : dq ((d : PowerSeries O) * g) = dq (n : PowerSeries O) := by rw [h1]
    simp only [dq, Derivation.leibniz, smul_eq_mul, PowerSeries.derivative_coe] at h3
    have e : ((d * Polynomial.derivative n - Polynomial.derivative d * n : O[X]) : PowerSeries O) =
        (d : PowerSeries O) * (Polynomial.derivative n : O[X]) -
          (Polynomial.derivative d : O[X]) * (n : PowerSeries O) := by
      have := map_sub (Polynomial.coeToPowerSeries.ringHom (R := O)) (d * Polynomial.derivative n)
        (Polynomial.derivative d * n)
      simp only [map_mul] at this
      exact this
    rw [e, ← h3, ← h1]
    push_cast
    ring
  · have h3 : D (xpand ψ c d * y) = D (xpand ψ c n * 1) := by rw [h2, mul_one]
    have hD1 : D (1 : A⸨X⸩) = 0 := by
      ext i
      rw [D_coeff, HahnSeries.coeff_one]
      split_ifs with h
      · rw [h]; simp
      · simp
    rw [D_xpand_mul, D_xpand_mul, hD1, mul_zero, add_zero, mul_one] at h3
    rw [map_mul, map_sub, map_mul, map_mul, ← h3, ← h2]
    ring

lemma Rel.iter {g : PowerSeries O} {y : A⸨X⸩} (h : Rel ψ c g y) (j : ℕ) :
    Rel ψ c (dq^[j] g) (D^[j] y) := by
  induction j with
  | zero => exact h
  | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact ih.deriv

lemma Rel.evalADE {g : PowerSeries O} {y : A⸨X⸩} (h : Rel ψ c g y) (P : MvPolynomial ℕ O[X]) :
    Rel ψ c (evalADE g P) (MvPolynomial.eval₂ (xpand ψ c) (fun j => D^[j] y) P) := by
  unfold HT.evalADE
  induction P using MvPolynomial.induction_on with
  | C a => simp [Rel.poly]
  | add p q hp hq => simpa only [MvPolynomial.eval₂_add] using hp.add hq
  | mul_X p i hp =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval₂_X]
    exact hp.mul (h.iter i)

/-- Lemma 1 (saturation) combined with Lemma 2 (invertibility of denominators): if a rational
function is divisible by `ϖ` as a power series, so is its expansion. -/
lemma Rel.dvd [IsDomain O] [Nontrivial A] (hA : ∀ x : A, IsUnit x ∨ IsNilpotent x)
    {ϖ : O}
    {g : PowerSeries O} {y : A⸨X⸩} (h : Rel ψ c g y) (hg : PowerSeries.C ϖ ∣ g) :
    ∃ z : A⸨X⸩, y = HahnSeries.C (ψ ϖ) * z := by
  obtain ⟨d, n, hd, h1, h2⟩ := h
  have hn : Polynomial.C ϖ ∣ n := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    obtain ⟨g', rfl⟩ := hg
    have := congrArg (PowerSeries.coeff i) h1
    rw [mul_left_comm, PowerSeries.coeff_C_mul, Polynomial.coeff_coe] at this
    exact ⟨_, this.symm⟩
  obtain ⟨n', rfl⟩ := hn
  obtain ⟨u, hu⟩ := isUnit_xpand hA ψ c d hd
  refine ⟨↑u⁻¹ * xpand ψ c n', ?_⟩
  have : y = ↑u⁻¹ * (xpand ψ c d * y) := by rw [← hu, ← mul_assoc, Units.inv_mul, one_mul]
  rw [this, h2, map_mul]
  have e : xpand ψ c (Polynomial.C ϖ) = HahnSeries.C (ψ ϖ) := by simp [xpand]
  rw [e]; ring

end Rel

/-- Congruent series have congruent values under a differential polynomial. -/
lemma evalADE_congr {f g : PowerSeries O} {b : O} (h : PowerSeries.C b ∣ g - f)
    (P : MvPolynomial ℕ O[X]) : PowerSeries.C b ∣ evalADE g P - evalADE f P := by
  rw [← Ideal.mem_span_singleton]
  refine eval₂_sub_mem _ _ _ _ (fun j => ?_) P
  rw [Ideal.mem_span_singleton]
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    obtain ⟨w, hw⟩ := ih
    refine ⟨dq w, ?_⟩
    rw [dq, dq, ← map_sub, hw, Derivation.leibniz]
    simp

/-! ### The estimate at one point -/

variable (π : O) (v : AddValuation V (WithTop ℝ)) (hv : ∀ x, 0 ≤ v x)

lemma lvl_mem {μ : ℝ} {x : V} : x ∈ lvl v hv μ ↔ (μ : WithTop ℝ) ≤ v x := Iff.rfl

lemma v_natPow (hπ : v (algebraMap O V π) = 1) (k : ℕ) :
    v (algebraMap O V (π ^ k)) = ((k : ℝ) : WithTop ℝ) := by
  rw [map_pow, v.map_pow, hπ]
  norm_cast
  simp

lemma quot_unit_or_nilp (hunit : ∀ x, v x = 0 → IsUnit x) {μ : ℝ} (x : V ⧸ lvl v hv μ) :
    IsUnit x ∨ IsNilpotent x := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  by_cases h : v x = 0
  · exact Or.inl ((hunit x h).map _)
  · right
    have hpos : 0 < v x := lt_of_le_of_ne (hv x) (Ne.symm h)
    have : ∃ n : ℕ, (μ : WithTop ℝ) ≤ n • v x := by
      cases hx : v x with
      | top => exact ⟨1, by simp⟩
      | coe r =>
        rw [hx] at hpos
        have hr : 0 < r := by exact_mod_cast hpos
        obtain ⟨n, hn⟩ := Archimedean.arch μ hr
        exact ⟨n, by exact_mod_cast hn⟩
    obtain ⟨n, hn⟩ := this
    refine ⟨n, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, lvl_mem, v.map_pow]
    exact hn

/-- An expansion over `V` itself gives expansions modulo every `π^μ`. -/
lemma ExpandsMod.of_exact {π : O} {v : AddValuation V (WithTop ℝ)} {hv : ∀ x, 0 ≤ v x}
    {f : PowerSeries O} {c : V} {μ : ℝ} {k : ℕ} (hk : μ ≤ k) (P Q : O[X]) (Y : V⸨X⸩)
    (hQ : IsUnit (Q.coeff 0))
    (hdiv : PowerSeries.C (π ^ k) ∣ (Q : PowerSeries O) * f - (P : PowerSeries O))
    (hY : xpand (algebraMap O V) c Q * Y = xpand (algebraMap O V) c P) :
    ExpandsMod π v hv f c Y.coeff μ := by
  refine ⟨k, hk, P, Q, Y.map (Ideal.Quotient.mk _), hQ, hdiv, fun j => rfl, ?_⟩
  have h := congrArg (fun z : V⸨X⸩ => z.map (Ideal.Quotient.mk (lvl v hv μ))) hY
  simp only [map_mul_laurent, xpand_map] at h
  exact h

omit [CommRing V] [Algebra O V] in
/-- The quotient `P/Q` as a power series, and its congruence with `f`. -/
lemma exists_quotient {f : PowerSeries O} {b : O} {P Q : O[X]} (hQ : IsUnit (Q.coeff 0))
    (hdiv : PowerSeries.C b ∣ (Q : PowerSeries O) * f - (P : PowerSeries O)) :
    ∃ ρ : PowerSeries O, (Q : PowerSeries O) * ρ = P ∧ PowerSeries.C b ∣ f - ρ := by
  have hQu : IsUnit (Q : PowerSeries O) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe]; exact hQ
  obtain ⟨ρ, hρ⟩ : ∃ ρ : PowerSeries O, (Q : PowerSeries O) * ρ = P := by
    obtain ⟨u, hu⟩ := hQu
    exact ⟨↑u⁻¹ * P, by rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]⟩
  refine ⟨ρ, hρ, (hQu.dvd_mul_left).1 ?_⟩
  rw [mul_sub, hρ]
  exact hdiv

/-- The expansion is well defined: two sequences expanding the same `f` at the same point modulo `π^μ`
agree modulo `{v ≥ μ}`, whatever rational approximations were used. -/
theorem ExpandsMod.unique [IsDomain O] (hunit : ∀ x, v x = 0 → IsUnit x)
    (hπ : v (algebraMap O V π) = 1) {f : PowerSeries O} {c : V} {a b : ℤ → V} {μ : ℝ} (hμ : 0 < μ)
    (ha : ExpandsMod π v hv f c a μ) (hb : ExpandsMod π v hv f c b μ) (j : ℤ) :
    (μ : WithTop ℝ) ≤ v (a j - b j) := by
  obtain ⟨k, hk, ha⟩ := ha
  obtain ⟨k', hk', hb⟩ := hb
  have hnt : Nontrivial (V ⧸ lvl v hv μ) := by
    refine Ideal.Quotient.nontrivial_iff.2 fun h => ?_
    have h1 : (1 : V) ∈ lvl v hv μ := h ▸ Submodule.mem_top
    rw [lvl_mem, v.map_one] at h1
    have : μ ≤ 0 := by exact_mod_cast h1
    linarith
  have hA := quot_unit_or_nilp v hv hunit (μ := μ)
  have h0 : redHom (lvl v hv μ) (π ^ min k k') = 0 := by
    rw [redHom, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, lvl_mem, v_natPow π v hπ]
    have : μ ≤ ((min k k' : ℕ) : ℝ) := by rw [Nat.cast_min]; exact le_min hk hk'
    exact_mod_cast this
  change a j - b j ∈ lvl v hv μ
  generalize lvl v hv μ = I at ha hb hnt hA h0 ⊢
  obtain ⟨P, Q, y, hQ, hdiv, hy, hQy⟩ := ha
  obtain ⟨P', Q', y', hQ', hdiv', hy', hQy'⟩ := hb
  -- `y - y'` is the expansion of `P/Q - P'/Q'`, which is divisible by `π^(min k k')`
  obtain ⟨ρ, h1, h2⟩ := exists_quotient hQ hdiv
  obtain ⟨ρ', h1', h2'⟩ := exists_quotient hQ' hdiv'
  have hrel := Rel.sub (⟨Q, P, hQ, h1, hQy⟩ : Rel _ _ ρ y) (⟨Q', P', hQ', h1', hQy'⟩ : Rel _ _ ρ' y')
  have hd : PowerSeries.C (π ^ min k k') ∣ ρ - ρ' := by
    have h3 := ((map_dvd PowerSeries.C (pow_dvd_pow π (min_le_right k k'))).trans h2').sub
      ((map_dvd PowerSeries.C (pow_dvd_pow π (min_le_left k k'))).trans h2)
    convert h3 using 1
    ring
  obtain ⟨z, hz⟩ := hrel.dvd hA hd
  rw [h0, map_zero, zero_mul] at hz
  have h4 := congrArg (fun z => HahnSeries.coeff z j) hz
  simp only [HahnSeries.coeff_sub, hy, hy', HahnSeries.coeff_zero] at h4
  rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem] at h4
  exact h4

/-- **One-point estimate**, steps (i)-(iv) of the proof of Theorem A.
`P` is a differential polynomial of order at most `N` killing `f`; `S = ∂P/∂Y_N`; and
`d₁ S(f) ≡ π^α n₁` modulo `π^(α+1)` with `v(n₁(c)) = 0` (the generic-value condition of Lemma 3). -/
theorem point_bound [IsDomain O] (hunit : ∀ x, v x = 0 → IsUnit x)
    (hπ : v (algebraMap O V π) = 1)
    {f : PowerSeries O} {P : MvPolynomial ℕ O[X]} {N : ℕ} (hN : ∀ j ∈ P.vars, j ≤ N)
    (hP : evalADE f P = 0)
    {α : ℕ} {d₁ n₁ : O[X]}
    (hS : PowerSeries.C (π ^ (α + 1)) ∣
      (d₁ : PowerSeries O) * evalADE f (MvPolynomial.pderiv N P) -
        PowerSeries.C (π ^ α) * (n₁ : PowerSeries O))
    {c : V} (hc : v (n₁.eval₂ (algebraMap O V) c) = 0)
    {a : ℤ → V} {μ n : ℝ} {m : ℕ} (hexp : ExpandsMod π v hv f c a μ)
    (hm : 1 ≤ m) (hn : ∀ j : ℕ, 1 ≤ j → (n : WithTop ℝ) ≤ v (a (-(j : ℤ))))
    (hμn : μ ≤ 2 * n) (hM : ∀ j : ℕ, m < j → (μ : WithTop ℝ) ≤ v (a (-(j : ℤ))))
    (hαn : (α : ℝ) + 1 ≤ n) (hαμ : (α : ℝ) + 1 ≤ μ) :
    (μ : WithTop ℝ) ≤ v ((m.ascFactorial N : ℕ) : V) + v (a (-(m : ℤ))) + ((α : ℝ) : WithTop ℝ) := by
  classical
  obtain ⟨k, hk, hexp⟩ := hexp
  generalize hI : lvl v hv μ = I at hexp
  obtain ⟨P₀, Q₀, y, hQ, hdiv, hy, hQy⟩ := hexp
  set ψ : O →+* V ⧸ I := redHom I with hψ
  set c' : V ⧸ I := Ideal.Quotient.mk _ c with hc'
  have hμ0 : 0 < μ := by have : (0 : ℝ) ≤ α := Nat.cast_nonneg α; linarith
  have hnt : Nontrivial (V ⧸ I) := by
    refine Ideal.Quotient.nontrivial_iff.2 fun h => ?_
    have h1 : (1 : V) ∈ I := h ▸ Submodule.mem_top
    rw [← hI, lvl_mem, v.map_one] at h1
    have : μ ≤ 0 := by exact_mod_cast h1
    linarith
  have hA : ∀ x : V ⧸ I, IsUnit x ∨ IsNilpotent x := by
    rw [← hI]; exact quot_unit_or_nilp v hv hunit
  -- the rational approximation of `f`
  have hQu : IsUnit (Q₀ : PowerSeries O) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe]; exact hQ
  obtain ⟨ρ, hρ⟩ : ∃ ρ : PowerSeries O, (Q₀ : PowerSeries O) * ρ = P₀ := by
    obtain ⟨u, hu⟩ := hQu
    exact ⟨↑u⁻¹ * P₀, by rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]⟩
  have hρf : PowerSeries.C (π ^ k) ∣ ρ - f := by
    have h1 : PowerSeries.C (π ^ k) ∣ (Q₀ : PowerSeries O) * (ρ - f) := by
      have := (dvd_neg).2 hdiv
      convert this using 1
      rw [mul_sub, hρ]; ring
    exact (hQu.dvd_mul_left).1 h1
  have hrel : Rel ψ c' ρ y := ⟨Q₀, P₀, hQ, hρ, hQy⟩
  -- the regular part and the polar part
  set g₀ : PowerSeries (V ⧸ I) := PowerSeries.mk fun i => Ideal.Quotient.mk I (a i) with hg₀
  set r := HahnSeries.ofPowerSeries ℤ (V ⧸ I) g₀ with hr
  set h := y - r with hh
  have hh_nonneg : ∀ i : ℤ, 0 ≤ i → h.coeff i = 0 := by
    intro i hi
    obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    rw [hh, HahnSeries.coeff_sub, hy, hr, LaurentSeries.coeff_coe_powerSeries, hg₀,
      PowerSeries.coeff_mk, sub_self]
  have hh_neg : ∀ j : ℕ, 1 ≤ j → h.coeff (-(j : ℤ)) = Ideal.Quotient.mk I (a (-(j : ℤ))) := by
    intro j hj
    rw [hh, HahnSeries.coeff_sub, hy, hr, PowerSeries.coeff_coe, if_pos (by omega), sub_zero]
  have hh_low : ∀ i : ℤ, i < -(m : ℤ) → h.coeff i = 0 := by
    intro i hi
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -i by omega)
    have : i = -(j : ℤ) := by omega
    subst this
    rw [hh_neg j (by omega), Ideal.Quotient.eq_zero_iff_mem]
    rw [← hI]; exact hM j (by omega)
  set J : Ideal (V ⧸ I) := (lvl v hv n).map (Ideal.Quotient.mk I) with hJ
  have hh_J : ∀ i, h.coeff i ∈ J := by
    intro i
    rcases le_or_gt 0 i with hi | hi
    · rw [hh_nonneg i hi]; exact J.zero_mem
    · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -i by omega)
      have : i = -(j : ℤ) := by omega
      subst this
      rw [hh_neg j (by omega)]
      exact Ideal.mem_map_of_mem _ (hn j (by omega))
  have hJJ : J * J = ⊥ := by
    rw [hJ, ← Ideal.map_mul, ← le_bot_iff, Ideal.map_le_iff_le_comap, Ideal.mul_le]
    intro x hx z hz
    rw [Ideal.mem_comap, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem, ← hI, lvl_mem, v.map_mul]
    rw [lvl_mem] at hx hz
    calc (μ : WithTop ℝ) ≤ ((n + n : ℝ) : WithTop ℝ) := by exact_mod_cast (by linarith)
      _ = (n : WithTop ℝ) + n := by push_cast; rfl
      _ ≤ v x + v z := add_le_add hx hz
  have hDJ : ∀ j i, (D^[j] h).coeff i ∈ J := by
    intro j i
    obtain ⟨z, hz⟩ := D_iter_coeff h j i
    rw [hz]
    exact J.mul_mem_left _ (hh_J _)
  have hDlow : ∀ (j : ℕ) (i : ℤ), i < -((m : ℤ) + j) → (D^[j] h).coeff i = 0 := by
    intro j i hi
    obtain ⟨z, hz⟩ := D_iter_coeff h j i
    rw [hz, hh_low _ (by omega), mul_zero]
  have hyr : ∀ j, D^[j] y = D^[j] r + D^[j] h := by
    intro j
    have : y = r + h := by rw [hh]; ring
    conv_lhs => rw [this]
    exact iterate_map_add D j r h
  -- values at the regular part are power series
  have hreg : ∀ R : MvPolynomial ℕ O[X], ∃ G : PowerSeries (V ⧸ I),
      MvPolynomial.eval₂ (xpand ψ c') (fun j => D^[j] r) R =
        HahnSeries.ofPowerSeries ℤ (V ⧸ I) G := by
    intro R
    refine ⟨MvPolynomial.eval₂ (xpandS ψ c') (fun j => (PowerSeries.derivative _)^[j] g₀) R, ?_⟩
    rw [MvPolynomial.eval₂_comp_left (HahnSeries.ofPowerSeries ℤ (V ⧸ I)), ← xpand_eq]
    congr 1
    funext j
    exact D_iter_ofPS g₀ j
  -- (i) `P(y) = 0`
  have hPy : MvPolynomial.eval₂ (xpand ψ c') (fun j => D^[j] y) P = 0 := by
    have h1 : PowerSeries.C (π ^ k) ∣ evalADE ρ P := by
      have := evalADE_congr hρf P
      rwa [hP, sub_zero] at this
    obtain ⟨z, hz⟩ := (hrel.evalADE P).dvd hA h1
    have h0 : ψ (π ^ k) = 0 := by
      rw [hψ, redHom, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, ← hI, lvl_mem,
        v_natPow π v hπ]
      exact_mod_cast hk
    rw [hz, h0, map_zero, zero_mul]
  -- Taylor
  set H : ℕ → (V ⧸ I)⸨X⸩ := fun j => if j ∈ Finset.range (N + 1) then D^[j] h else 0 with hH
  have hHJ : ∀ j i, (H j).coeff i ∈ J := by
    intro j i
    simp only [hH]
    split_ifs
    · exact hDJ j i
    · simp
  have hHH : ∀ i j, H i * H j = 0 := by
    intro i j
    ext l
    have := coeffs_mul (hHJ i) (hHJ j) l
    rw [hJJ, Ideal.mem_bot] at this
    rw [this, HahnSeries.coeff_zero]
  have hcongr : MvPolynomial.eval₂ (xpand ψ c') (fun j => D^[j] y) P =
      MvPolynomial.eval₂ (xpand ψ c') (fun j => D^[j] r + H j) P := by
    refine MvPolynomial.eval₂_congr _ _ _ ?_
    intro i s hi hs
    have hiv : i ∈ P.vars := by
      rw [MvPolynomial.mem_vars_iff_mem_support]
      exact ⟨s, MvPolynomial.mem_support_iff.2 hs, hi⟩
    simp only [hH]
    rw [if_pos (Finset.mem_range.2 (Nat.lt_succ_of_le (hN i hiv))), hyr]
  have hT := taylor_sq_zero (xpand ψ c') (Finset.range (N + 1)) (fun j => D^[j] r) H
    (fun i _ j _ => hHH i j) (fun j hj => by simp only [hH]; rw [if_neg hj]) P
  rw [← hcongr, hPy] at hT
  -- (ii) the coefficient of `s^{-(m+N)}`
  obtain ⟨G, hG⟩ := hreg (MvPolynomial.pderiv N P)
  have hcoef : PowerSeries.constantCoeff G * (D^[N] h).coeff (-((m : ℤ) + N)) = 0 := by
    have h1 := congrArg (fun z => HahnSeries.coeff z (-((m : ℤ) + N))) hT
    simp only [HahnSeries.coeff_zero, HahnSeries.coeff_add] at h1
    obtain ⟨G₀, hG₀⟩ := hreg P
    rw [hG₀, PowerSeries.coeff_coe, if_pos (by omega), zero_add] at h1
    rw [show ∀ F : ℕ → (V ⧸ I)⸨X⸩, (∑ j ∈ Finset.range (N + 1), F j).coeff (-((m : ℤ) + N)) =
      ∑ j ∈ Finset.range (N + 1), (F j).coeff (-((m : ℤ) + N)) from
        fun F => map_sum (HahnSeries.coeff.addMonoidHom _) F _] at h1
    rw [Finset.sum_eq_single_of_mem N (Finset.self_mem_range_succ N)] at h1
    · simp only [hH] at h1
      rw [if_pos (Finset.self_mem_range_succ N), hG, coeff_ps_mul _ _ _ (hDlow N)] at h1
      exact h1.symm
    · intro j hj hjN
      have hjlt : j < N := by
        have := Finset.mem_range.1 hj
        omega
      obtain ⟨Gj, hGj⟩ := hreg (MvPolynomial.pderiv j P)
      simp only [hH]
      rw [if_pos hj, hGj, coeff_ps_mul, hDlow j _ (by omega), mul_zero]
      intro i hi
      exact hDlow j i (by omega)
  rw [D_iter_coeff_low, hh_neg m hm] at hcoef
  -- (iii) the constant term of `S(f_+)`
  obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (I := I) (PowerSeries.constantCoeff G)
  set S := MvPolynomial.pderiv N P with hSdef
  set Y := MvPolynomial.eval₂ (xpand ψ c') (fun j => D^[j] y) S with hYdef
  have hYG : ∀ i, (Y - HahnSeries.ofPowerSeries ℤ (V ⧸ I) G).coeff i ∈ J := by
    have := eval₂_sub_mem (xpand ψ c') (coeffIdeal J) (fun j => D^[j] r) (fun j => D^[j] y)
      (fun j => by
        rw [mem_coeffIdeal]; intro i
        beta_reduce
        rw [hyr j, add_sub_cancel_left]; exact hDJ j i) S
    rw [hG] at this
    exact this
  -- comparison with the generic value
  have hkα : α + 1 ≤ k := by
    have : ((α + 1 : ℕ) : ℝ) ≤ k := by push_cast; linarith
    exact_mod_cast this
  have hdiv2 : PowerSeries.C (π ^ (α + 1)) ∣
      (d₁ : PowerSeries O) * evalADE ρ S - ((Polynomial.C (π ^ α) * n₁ : O[X]) : PowerSeries O) := by
    have h1 : PowerSeries.C (π ^ (α + 1)) ∣ evalADE ρ S - evalADE f S :=
      (map_dvd (PowerSeries.C) (pow_dvd_pow π hkα)).trans (evalADE_congr hρf S)
    have := (h1.mul_left (d₁ : PowerSeries O)).add hS
    convert this using 1
    rw [Polynomial.coe_mul, Polynomial.coe_C]
    ring
  have hrel2 : Rel ψ c' ((d₁ : PowerSeries O) * evalADE ρ S -
      ((Polynomial.C (π ^ α) * n₁ : O[X]) : PowerSeries O))
      (xpand ψ c' d₁ * Y - xpand ψ c' (Polynomial.C (π ^ α) * n₁)) :=
    ((Rel.poly d₁).mul (hrel.evalADE S)).sub (Rel.poly _)
  obtain ⟨z, hz⟩ := hrel2.dvd hA hdiv2
  -- everything modulo `{v ≥ α + 1}`
  set K : Ideal (V ⧸ I) := (lvl v hv (α + 1)).map (Ideal.Quotient.mk I) with hK
  have hJK : J ≤ K := by
    refine Ideal.map_mono fun x hx => ?_
    rw [lvl_mem] at hx ⊢
    refine le_trans ?_ hx
    exact_mod_cast hαn
  have hzK : ∀ i, (HahnSeries.C (ψ (π ^ (α + 1))) * z).coeff i ∈ K := by
    intro i
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
    refine K.mul_mem_right _ (Ideal.mem_map_of_mem _ ?_)
    rw [lvl_mem, v_natPow π v hπ]
    push_cast; exact le_rfl
  have hdYG : ∀ i, (xpand ψ c' d₁ * (Y - HahnSeries.ofPowerSeries ℤ (V ⧸ I) G)).coeff i ∈ K :=
    fun i => hJK ((coeffIdeal J).mul_mem_left (xpand ψ c' d₁) (mem_coeffIdeal.2 hYG) i)
  have hconst : ∀ p : PowerSeries (V ⧸ I),
      (HahnSeries.ofPowerSeries ℤ (V ⧸ I) p).coeff 0 = PowerSeries.constantCoeff p := by
    intro p
    have := LaurentSeries.coeff_coe_powerSeries p 0
    rw [Nat.cast_zero] at this
    rw [this]; simp
  have hfin : Ideal.Quotient.mk I (d₁.eval₂ (algebraMap O V) c * t -
      algebraMap O V (π ^ α) * n₁.eval₂ (algebraMap O V) c) ∈ K := by
    have e1 : xpand ψ c' d₁ * HahnSeries.ofPowerSeries ℤ (V ⧸ I) G -
        xpand ψ c' (Polynomial.C (π ^ α) * n₁) =
        HahnSeries.C (ψ (π ^ (α + 1))) * z -
          xpand ψ c' d₁ * (Y - HahnSeries.ofPowerSeries ℤ (V ⧸ I) G) := by
      rw [← hz]; ring
    have e2 := congrArg (fun z => HahnSeries.coeff z 0) e1
    simp only [HahnSeries.coeff_sub] at e2
    rw [xpand_eq, RingHom.comp_apply, RingHom.comp_apply, ← map_mul, hconst, hconst, map_mul,
      xpandS_constantCoeff, xpandS_constantCoeff, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      ← ht] at e2
    have e3 : ∀ p : O[X], p.eval₂ ψ c' = Ideal.Quotient.mk I (p.eval₂ (algebraMap O V) c) := by
      intro p
      rw [Polynomial.hom_eval₂]; rfl
    rw [e3, e3] at e2
    rw [map_sub, map_mul, map_mul]
    change Ideal.Quotient.mk I (d₁.eval₂ (algebraMap O V) c) * Ideal.Quotient.mk I t -
      ψ (π ^ α) * Ideal.Quotient.mk I (n₁.eval₂ (algebraMap O V) c) ∈ K
    have e5 : HahnSeries.ofPowerSeries ℤ (V ⧸ I) (xpandS ψ c' d₁) = xpand ψ c' d₁ := by
      rw [xpand_eq]; rfl
    rw [e2, e5]
    exact K.sub_mem (hzK 0) (hdYG 0)
  have hvfin : (((α : ℝ) + 1 : ℝ) : WithTop ℝ) ≤ v (d₁.eval₂ (algebraMap O V) c * t -
      algebraMap O V (π ^ α) * n₁.eval₂ (algebraMap O V) c) := by
    rw [hK, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hfin
    obtain ⟨x, hx, hx2⟩ := hfin
    rw [Ideal.Quotient.eq] at hx2
    have h1 : (((α : ℝ) + 1 : ℝ) : WithTop ℝ) ≤ v (x - (d₁.eval₂ (algebraMap O V) c * t -
      algebraMap O V (π ^ α) * n₁.eval₂ (algebraMap O V) c)) :=
      le_trans (by exact_mod_cast hαμ) ((lvl_mem v hv).1 (hI ▸ hx2))
    have := v.map_le_sub ((lvl_mem v hv).1 hx) h1
    rwa [sub_sub_cancel] at this
  have hvt : v t ≤ ((α : ℝ) : WithTop ℝ) := by
    by_contra hcon
    push Not at hcon
    have h1 : ((α : ℝ) : WithTop ℝ) < v (d₁.eval₂ (algebraMap O V) c * t) := by
      rw [v.map_mul]
      exact lt_of_lt_of_le hcon (le_add_of_nonneg_left (hv _))
    have h2 : ((α : ℝ) : WithTop ℝ) < v (d₁.eval₂ (algebraMap O V) c * t -
      algebraMap O V (π ^ α) * n₁.eval₂ (algebraMap O V) c) :=
      lt_of_lt_of_le (by exact_mod_cast lt_add_one (α : ℝ)) hvfin
    have h3 := v.map_lt_add h1 (show ((α : ℝ) : WithTop ℝ) < v (-(d₁.eval₂ (algebraMap O V) c * t -
      algebraMap O V (π ^ α) * n₁.eval₂ (algebraMap O V) c)) by rwa [v.map_neg])
    rw [neg_sub, add_sub_cancel, v.map_mul, v_natPow π v hπ, hc, add_zero] at h3
    exact lt_irrefl _ h3
  -- (iv)
  have hlast : t * ((-1) ^ N * ((m.ascFactorial N : ℕ) : V) * a (-(m : ℤ))) ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simpa [ht] using hcoef
  rw [← hI, lvl_mem, v.map_mul, v.map_mul, v.map_mul, v.map_pow, v.map_neg, v.map_one, nsmul_zero,
    zero_add] at hlast
  calc (μ : WithTop ℝ) ≤ _ := hlast
    _ ≤ ((α : ℝ) : WithTop ℝ) + (v ((m.ascFactorial N : ℕ) : V) + v (a (-(m : ℤ)))) :=
        add_le_add_left hvt _
    _ = _ := add_comm _ _

end

end HT

#print axioms HT.ExpandsMod.unique
#print axioms HT.point_bound
