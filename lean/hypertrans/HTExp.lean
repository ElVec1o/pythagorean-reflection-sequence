import HTLocal
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-!
# Expansions modulo `b = π^M`, and series in `x = q^{1/2}`

* `Exp b c f Y`: `f ∈ W⟦q⟧` is congruent modulo `b` to a rational function whose expansion at `c`, over `W/b`,
  is `Y`.  This is compatible with sums, products and quotients.
* `criterion_simple`: Theorem 2.9 (`thm:Aprime`) in the case `D = 1`, in terms of `Exp`.
* `evod`: a series in `x` is written `f₀(x²) + x f₁(x²)`, as an element `f₀ + f₁ ω`, `ω² = q`, of a quadratic
  algebra over `W⟦q⟧`; `LocE` is the analogue of `Exp`.
-/

namespace HT

open Polynomial LaurentSeries Filter

noncomputable section

section Exp
variable {W : Type*} [CommRing W] {b c : W}

/-- `W / b`. -/
abbrev Quo (b : W) := W ⧸ Ideal.span {b}

abbrev mkQ (b : W) : W →+* Quo b := Ideal.Quotient.mk _

lemma mkQ_self (b : W) : mkQ b b = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self b)

lemma mkQ_eq_zero {b x : W} (h : b ∣ x) : mkQ b x = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 h)

/-- `Y` is the expansion of `f` at `c` modulo `b`. -/
def Exp (b c : W) (f : PowerSeries W) (Y : (Quo b)⸨X⸩) : Prop :=
  ∃ ρ : PowerSeries W, PowerSeries.C b ∣ f - ρ ∧ Rel (mkQ b) (mkQ b c) ρ Y

lemma Exp.congr {f g : PowerSeries W} {Y : (Quo b)⸨X⸩} (h : PowerSeries.C b ∣ f - g)
    (H : Exp b c g Y) : Exp b c f Y := by
  obtain ⟨ρ, h1, h2⟩ := H
  exact ⟨ρ, by simpa using h.add h1, h2⟩

lemma Exp.of_mod {ρ : PowerSeries W} {Y : (Quo b)⸨X⸩} (h : Rel (mkQ b) (mkQ b c) ρ Y) :
    Exp b c ρ Y := ⟨ρ, by simp, h⟩

lemma Rel.map {O A B : Type*} [CommRing O] [CommRing A] [CommRing B] {ψ : O →+* A} {c : A}
    {g : PowerSeries O} {y : A⸨X⸩} (θ : A →+* B) (h : Rel ψ c g y) :
    Rel (θ.comp ψ) (θ c) g (y.map θ) := by
  obtain ⟨d, n, h1, h2, h3⟩ := h
  refine ⟨d, n, h1, h2, ?_⟩
  have h := congrArg (fun z : A⸨X⸩ => z.map θ) h3
  simpa only [map_mul_laurent, xpand_map] using h

lemma Exp.of_rel {ρ : PowerSeries W} {y : W⸨X⸩} (h : Rel (RingHom.id W) c ρ y) :
    Exp b c ρ (y.map (mkQ b)) := .of_mod (by simpa using h.map (mkQ b))

lemma Exp.add {f g : PowerSeries W} {Y Z : (Quo b)⸨X⸩} (h : Exp b c f Y) (h' : Exp b c g Z) :
    Exp b c (f + g) (Y + Z) := by
  obtain ⟨ρ, h1, h2⟩ := h
  obtain ⟨ρ', h1', h2'⟩ := h'
  exact ⟨ρ + ρ', by rw [add_sub_add_comm]; exact h1.add h1', h2.add h2'⟩

lemma Exp.mul {f g : PowerSeries W} {Y Z : (Quo b)⸨X⸩} (h : Exp b c f Y) (h' : Exp b c g Z) :
    Exp b c (f * g) (Y * Z) := by
  obtain ⟨ρ, h1, h2⟩ := h
  obtain ⟨ρ', h1', h2'⟩ := h'
  refine ⟨ρ * ρ', ?_, h2.mul h2'⟩
  rw [show f * g - ρ * ρ' = (f - ρ) * g + ρ * (g - ρ') by ring]
  exact (h1.mul_right _).add (h1'.mul_left _)

lemma Exp.poly (p : W[X]) : Exp b c (p : PowerSeries W) (xpand (mkQ b) (mkQ b c) p) :=
  .of_mod (Rel.poly p)

lemma Exp.C (x : W) : Exp b c (PowerSeries.C x) (HahnSeries.C (mkQ b x)) := .of_mod (Rel.C x)

lemma Exp.X : Exp b c PowerSeries.X (HahnSeries.C (mkQ b c) + HahnSeries.single 1 1) := by
  simpa [xpand] using Exp.poly (b := b) (c := c) Polynomial.X

lemma Exp.zero : Exp b c 0 0 := by simpa using Exp.C (b := b) (c := c) 0

lemma Exp.neg {f : PowerSeries W} {Y : (Quo b)⸨X⸩} (h : Exp b c f Y) : Exp b c (-f) (-Y) := by
  obtain ⟨ρ, h1, h2⟩ := h
  exact ⟨-ρ, by rw [neg_sub_neg, ← neg_sub]; exact (dvd_neg).2 h1, h2.neg⟩

/-- Quotients: `f g = h` with `g(0)` a unit. -/
lemma Exp.div [IsDomain W] [Nontrivial (Quo b)] (hA : ∀ x : Quo b, IsUnit x ∨ IsNilpotent x)
    (hb : ∀ x y : W, IsUnit x → b ∣ x - y → IsUnit y)
    {f g h : PowerSeries W} {Y Z : (Quo b)⸨X⸩} (hg0 : IsUnit (PowerSeries.constantCoeff g))
    (hfg : f * g = h) (hg : Exp b c g Y) (hh : Exp b c h Z) : IsUnit Y ∧ ∀ T, T * Y = Z → Exp b c f T := by
  obtain ⟨ρ, h1, d, n, hd, h2, h3⟩ := hg
  obtain ⟨ρ', h1', d', n', hd', h2', h3'⟩ := hh
  have hρ0 : IsUnit (PowerSeries.constantCoeff ρ) := by
    refine hb _ _ hg0 ?_
    obtain ⟨z, hz⟩ := h1
    exact ⟨PowerSeries.constantCoeff z, by rw [← map_sub, hz]; simp⟩
  have hn : IsUnit (n.coeff 0) := by
    have := congrArg PowerSeries.constantCoeff h2
    rw [map_mul, Polynomial.constantCoeff_coe, Polynomial.constantCoeff_coe] at this
    rw [← this]; exact hd.mul hρ0
  have hnu := isUnit_xpand hA (mkQ b) (mkQ b c) n hn
  have hdu := isUnit_xpand hA (mkQ b) (mkQ b c) d hd
  have hYu : IsUnit Y := by
    rw [← h3] at hnu; exact isUnit_of_mul_isUnit_right hnu
  refine ⟨hYu, fun T hT => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r, ρ * r = 1 := (PowerSeries.isUnit_iff_constantCoeff.2 hρ0).exists_right_inv
  refine ⟨ρ' * r, ?_, d' * n, n' * d, isUnit_coeff_zero_mul hd' hn, ?_, ?_⟩
  · have e : f - ρ' * r = r * ((h - ρ') - f * (g - ρ)) := by
      rw [← hfg]; linear_combination (-f) * hr
    rw [e]
    exact (h1'.sub (h1.mul_left _)).mul_left _
  · push_cast
    rw [← h2, ← h2']; linear_combination (d' * d * ρ' : PowerSeries W) * hr
  · rw [map_mul, map_mul, ← h3, ← h3', ← hT]; ring

/-- Expansions modulo `b` are unique. -/
lemma Exp.unique [IsDomain W] [Nontrivial (Quo b)] (hA : ∀ x : Quo b, IsUnit x ∨ IsNilpotent x)
    {f : PowerSeries W} {Y Z : (Quo b)⸨X⸩} (h : Exp b c f Y) (h' : Exp b c f Z) : Y = Z := by
  obtain ⟨ρ, h1, h2⟩ := h
  obtain ⟨ρ', h1', h2'⟩ := h'
  obtain ⟨z, hz⟩ := (h2.sub h2').dvd hA (ϖ := b) (by simpa using h1'.sub h1)
  rw [mkQ_self, map_zero, zero_mul, sub_eq_zero] at hz
  exact hz

end Exp

section Crit
set_option linter.unusedSectionVars false
variable {W : Type*} [CommRing W] [IsDomain W]

lemma RootPlace.π_pow_dvd_iff (B : RootPlace W W) (n : ℕ) (x : W) :
    B.π ^ n ∣ x ↔ ((n : ℝ) : WithTop ℝ) ≤ B.v x := by
  have hπn : ∀ n : ℕ, B.v (B.π ^ n) = ((n : ℝ) : WithTop ℝ) := fun n => by
    simpa using v_natPow (V := W) B.π B.v B.hπ n
  constructor
  · rintro ⟨y, rfl⟩
    rw [B.v.map_mul, hπn]; exact le_add_of_nonneg_right (B.hv _)
  · intro h
    induction n generalizing x with
    | zero => simp
    | succ n ih =>
      obtain ⟨y, rfl⟩ : B.π ∣ x := B.hred x (lt_of_lt_of_le (by exact_mod_cast n.succ_pos) h)
      rw [pow_succ']
      refine mul_dvd_mul_left _ (ih y ?_)
      have h1 : B.v B.π = 1 := by simpa using B.hπ
      rw [B.v.map_mul, h1] at h
      have h2 : (1 : WithTop ℝ) + ((n : ℝ) : WithTop ℝ) ≤ 1 + B.v y := by
        refine le_trans (le_of_eq ?_) h
        push_cast; exact add_comm _ _
      exact (WithTop.add_le_add_iff_left (by simp)).1 h2

lemma RootPlace.not_isUnit_π (B : RootPlace W W) : ¬ IsUnit B.π := fun h => by
  have h2 := B.hπ
  rw [AddValuation.eq_zero_of_isUnit B.v B.hv (h.map _)] at h2
  exact absurd h2 (by simp)

lemma RootPlace.isUnit_iff (B : RootPlace W W) (x : W) : IsUnit x ↔ ¬ B.π ∣ x := by
  refine ⟨fun h h' => B.not_isUnit_π (isUnit_of_dvd_unit h' h), fun h => B.hunit x ?_⟩
  by_contra h0
  exact h (B.hred x (lt_of_le_of_ne (B.hv x) (Ne.symm h0)))

lemma RootPlace.quo_unit_or_nilp (B : RootPlace W W) (M : ℕ) (x : Quo (B.π ^ M)) :
    IsUnit x ∨ IsNilpotent x := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  by_cases h : B.π ∣ x
  · exact Or.inr ⟨M, by rw [← map_pow]; exact mkQ_eq_zero (pow_dvd_pow_of_dvd h M)⟩
  · exact Or.inl (((B.isUnit_iff x).2 h).map _)

lemma RootPlace.isUnit_of_congr (B : RootPlace W W) {M : ℕ} (hM : M ≠ 0) (x y : W) (h : IsUnit x)
    (h' : B.π ^ M ∣ x - y) : IsUnit y := by
  rw [B.isUnit_iff] at h ⊢
  intro h1
  exact h (by simpa using ((dvd_pow_self _ hM).trans h').add h1)

lemma RootPlace.quo_nontrivial (B : RootPlace W W) {M : ℕ} (hM : M ≠ 0) :
    Nontrivial (Quo (B.π ^ M)) := by
  refine Ideal.Quotient.nontrivial_iff.2 fun h => B.not_isUnit_π ?_
  rw [Ideal.span_singleton_eq_top] at h
  exact (isUnit_pow_iff hM).1 h

/-- **Theorem 2.9 for simple poles.**  At infinitely many points the expansion of `f` modulo `π^M` has a
simple pole whose residue has valuation `n < M`, and `min(M, 2n) - n → ∞`. -/
theorem criterion_simple [CharZero W] (B : RootPlace W W) (f : PowerSeries W) (M n : ℕ → ℕ)
    (Y : ∀ i, (Quo (B.π ^ M i))⸨X⸩) (hY : ∀ i, Exp (B.π ^ M i) (B.c i) f (Y i))
    (h2 : ∀ i, ∀ j : ℕ, 1 < j → (Y i).coeff (-(j : ℤ)) = 0)
    (h1 : ∀ i, ∃ u : W, IsUnit u ∧ (Y i).coeff (-1) = mkQ _ (B.π ^ n i * u))
    (hnM : ∀ i, n i < M i) (hn : Tendsto n atTop atTop)
    (hMn : Tendsto (fun i => M i - n i) atTop atTop) : Hypertranscendental f := by
  have hlift : ∀ i j, ∃ a : W, mkQ (B.π ^ M i) a = (Y i).coeff j := fun i j =>
    Ideal.Quotient.mk_surjective _
  choose a ha using hlift
  have hmem : ∀ i x, mkQ (B.π ^ M i) x = 0 → ((M i : ℝ) : WithTop ℝ) ≤ B.v x := fun i x h =>
    (B.π_pow_dvd_iff _ _).1 (Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h))
  have hhigh : ∀ i, ∀ j : ℕ, 1 < j → ((M i : ℝ) : WithTop ℝ) ≤ B.v (a i (-(j : ℤ))) :=
    fun i j hj => hmem i _ (by rw [ha, h2 i j hj])
  have hlow : ∀ i, B.v (a i (-1)) = ((n i : ℝ) : WithTop ℝ) := by
    intro i
    obtain ⟨u, hu, hu2⟩ := h1 i
    rw [← ha] at hu2
    have h3 := hmem i (a i (-1) - B.π ^ n i * u) (by rw [map_sub, hu2, sub_self])
    have h4 : B.v (B.π ^ n i * u) = ((n i : ℝ) : WithTop ℝ) := by
      rw [B.v.map_mul, AddValuation.eq_zero_of_isUnit B.v B.hv hu, add_zero]
      simpa using v_natPow (V := W) B.π B.v B.hπ (n i)
    have hlt : ((n i : ℝ) : WithTop ℝ) < ((M i : ℝ) : WithTop ℝ) := by exact_mod_cast hnM i
    refine le_antisymm ?_ ?_
    · by_contra hcon
      push Not at hcon
      have h5 := B.v.map_lt_add hcon (show _ < B.v (-(a i (-1) - B.π ^ n i * u)) by
        rw [B.v.map_neg]; exact lt_of_lt_of_le hlt h3)
      rw [neg_sub, add_sub_cancel, h4] at h5
      exact lt_irrefl _ h5
    · have h5 := B.v.map_le_add (hlt.le.trans h3) h4.ge
      rwa [sub_add_cancel] at h5
  refine theoremA'_general B.π B.hsep B.v B.hv B.hunit B.hπ B.hred f B.c B.hdist a 1
    (fun i => (M i : ℝ)) (fun i => (n i : ℝ)) ?_ hhigh ?_ ?_ (fun i => by beta_reduce; exact_mod_cast hnM i) ?_
  · intro i
    obtain ⟨ρ, h3, d, m, hd, h4, h5⟩ := hY i
    refine ExpandsMod.mono (μ := M i) (min_le_left _ _) ⟨M i, le_rfl, ?_⟩
    have hle : Ideal.span {B.π ^ M i} ≤ lvl B.v B.hv (M i) := by
      rw [Ideal.span_singleton_le_iff_mem, lvl_mem]
      exact (B.π_pow_dvd_iff _ _).1 dvd_rfl
    let θ : Quo (B.π ^ M i) →+* W ⧸ lvl B.v B.hv (M i) := Ideal.Quotient.factor hle
    refine ⟨m, d, (Y i).map θ, hd, ?_, fun j => ?_, ?_⟩
    · rw [← h4, ← mul_sub]; exact h3.mul_left _
    · change θ ((Y i).coeff j) = _
      rw [← ha]; rfl
    · have h := congrArg (fun z => HahnSeries.map z θ) h5
      simp only [map_mul_laurent, xpand_map] at h
      exact h
  · intro i j hj
    rcases eq_or_lt_of_le hj with rfl | h
    · simpa using (hlow i).ge
    · refine le_trans ?_ (hhigh i j h)
      beta_reduce
      exact_mod_cast (hnM i).le
  · exact fun i => ⟨1, le_rfl, by simpa using hlow i⟩
  · have h7 : Tendsto (fun i => min (M i - n i) (n i)) atTop atTop :=
      tendsto_atTop.2 fun b => by
        filter_upwards [tendsto_atTop.1 hn b, tendsto_atTop.1 hMn b] with i h1 h2
        exact le_min h2 h1
    refine tendsto_atTop_mono (fun i => ?_) (tendsto_natCast_atTop_atTop.comp h7)
    have h8 := hnM i
    have h10 : (n i : ℝ) + ((min (M i - n i) (n i) : ℕ) : ℝ) ≤ M i := by
      exact_mod_cast (by omega : n i + min (M i - n i) (n i) ≤ M i)
    have h11 : (n i : ℝ) + ((min (M i - n i) (n i) : ℕ) : ℝ) ≤ 2 * n i := by
      exact_mod_cast (by omega : n i + min (M i - n i) (n i) ≤ 2 * n i)
    simp only [Function.comp_apply]
    rw [le_sub_iff_add_le]
    refine le_min ?_ ?_ <;> linarith

end Crit

/-! ### Series in `x = q^{1/2}` -/

/-- Series in `x`, as `f₀ + f₁ ω` with `ω² = q`. -/
abbrev Xser (R : Type*) [CommRing R] := QuadraticAlgebra (PowerSeries R) PowerSeries.X 0

/-- The even part `∑ [x^{2n}] f q^n`. -/
def evenPart {R : Type*} [CommRing R] (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n => PowerSeries.coeff (2 * n) f

/-- The odd part `∑ [x^{2n+1}] f q^n`. -/
def oddPart {R : Type*} [CommRing R] (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n => PowerSeries.coeff (2 * n + 1) f

section evod
variable {R : Type*} [CommRing R]

lemma sum_antidiag_even (g : ℕ → ℕ → R) (n : ℕ) :
    ∑ p ∈ Finset.antidiagonal (2 * n), g p.1 p.2 =
      ∑ p ∈ Finset.antidiagonal n, g (2 * p.1) (2 * p.2) +
        ∑ i ∈ Finset.range n, g (2 * i + 1) (2 * (n - 1 - i) + 1) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ g, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    fun a b => g (2 * a) (2 * b)]
  have h : ∀ F : ℕ → R, ∑ k ∈ Finset.range (2 * n + 1), F k =
      ∑ k ∈ Finset.range (n + 1), F (2 * k) + ∑ k ∈ Finset.range n, F (2 * k + 1) := by
    intro F
    clear g
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
        ih, Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ (fun k => F (2 * k + 1)) n,
        show 2 * (n + 1) = 2 * n + 1 + 1 by ring]
      ring
  rw [h]
  congr 1
  · exact Finset.sum_congr rfl fun k _ => by rw [Nat.mul_sub]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have := Finset.mem_range.1 hk
    congr 1; omega

lemma sum_antidiag_odd (g : ℕ → ℕ → R) (n : ℕ) :
    ∑ p ∈ Finset.antidiagonal (2 * n + 1), g p.1 p.2 =
      ∑ p ∈ Finset.antidiagonal n, g (2 * p.1) (2 * p.2 + 1) +
        ∑ p ∈ Finset.antidiagonal n, g (2 * p.1 + 1) (2 * p.2) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ g, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    fun a b => g (2 * a) (2 * b + 1), Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    fun a b => g (2 * a + 1) (2 * b)]
  have h : ∀ F : ℕ → R, ∑ k ∈ Finset.range (2 * n + 1 + 1), F k =
      ∑ k ∈ Finset.range (n + 1), F (2 * k) + ∑ k ∈ Finset.range (n + 1), F (2 * k + 1) := by
    intro F
    clear g
    induction n with
    | zero => simp [Finset.sum_range_succ]
    | succ n ih =>
      rw [show 2 * (n + 1) + 1 + 1 = 2 * n + 1 + 1 + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ _ (n + 1),
        show 2 * (n + 1) = 2 * n + 1 + 1 by ring]
      ring
  rw [h]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    have := Finset.mem_range.1 hk
    congr 1; omega
  · refine Finset.sum_congr rfl fun k hk => ?_
    have := Finset.mem_range.1 hk
    congr 1; omega

lemma evenPart_mul (f g : PowerSeries R) : evenPart (f * g) =
    evenPart f * evenPart g + PowerSeries.X * (oddPart f * oddPart g) := by
  ext n
  rw [evenPart, PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    sum_antidiag_even fun a b => PowerSeries.coeff a f * PowerSeries.coeff b g, map_add,
    PowerSeries.coeff_mul]
  congr 1
  · simp [evenPart]
  · rcases n with _ | n
    · simp
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          fun a b => PowerSeries.coeff a (oddPart f) * PowerSeries.coeff b (oddPart g)]
      simp [oddPart]

lemma oddPart_mul (f g : PowerSeries R) : oddPart (f * g) =
    evenPart f * oddPart g + oddPart f * evenPart g := by
  ext n
  rw [oddPart, PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    sum_antidiag_odd fun a b => PowerSeries.coeff a f * PowerSeries.coeff b g, map_add,
    PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  simp [evenPart, oddPart]

/-- `f ↦ f₀ + f₁ ω`. -/
def evod : PowerSeries R →+* Xser R where
  toFun f := ⟨evenPart f, oddPart f⟩
  map_one' := by
    ext n
    · simp [evenPart, PowerSeries.coeff_one, QuadraticAlgebra.re_one]
    · simp [oddPart, PowerSeries.coeff_one, QuadraticAlgebra.im_one]
  map_zero' := by ext n <;> simp [evenPart, oddPart]
  map_add' f g := by ext n <;> simp [evenPart, oddPart]
  map_mul' f g := by
    ext1
    · simp only [evenPart_mul, QuadraticAlgebra.re_mul]; ring
    · simp only [oddPart_mul, QuadraticAlgebra.im_mul]; ring

@[simp] lemma evod_re (f : PowerSeries R) : (evod f).re = evenPart f := rfl
@[simp] lemma evod_im (f : PowerSeries R) : (evod f).im = oddPart f := rfl

lemma evod_injective : Function.Injective (evod (R := R)) := by
  intro f g h
  ext n
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · have := congrArg (fun z => PowerSeries.coeff k (QuadraticAlgebra.re z)) h
    simpa [evenPart] using this
  · have := congrArg (fun z => PowerSeries.coeff k (QuadraticAlgebra.im z)) h
    simpa [oddPart] using this

lemma evod_X : evod (PowerSeries.X : PowerSeries R) = ⟨0, 1⟩ := by
  ext n
  · simp only [evod_re, evenPart, PowerSeries.coeff_mk, PowerSeries.coeff_X, map_zero]
    rw [if_neg (by omega)]
  · simp only [evod_im, oddPart, PowerSeries.coeff_mk, PowerSeries.coeff_X, PowerSeries.coeff_one]
    split_ifs <;> first | rfl | omega

lemma evod_C (a : R) : evod (PowerSeries.C a) = ⟨PowerSeries.C a, 0⟩ := by
  ext n
  · simp only [evod_re, evenPart, PowerSeries.coeff_mk, PowerSeries.coeff_C]
    split_ifs <;> first | rfl | omega
  · simp only [evod_im, oddPart, PowerSeries.coeff_mk, PowerSeries.coeff_C, map_zero]
    rw [if_neg (by omega)]

end evod

/-- Laurent series in `s`, with a square root `ω` of `c + s` adjoined. -/
abbrev XLau {A : Type*} [CommRing A] (c : A) :=
  QuadraticAlgebra A⸨X⸩ (HahnSeries.C c + HahnSeries.single 1 1) 0

section LocE
variable {W : Type*} [CommRing W] {b c : W}

/-- Expansion of a series in `x`, componentwise. -/
def LocE (b c : W) (f : Xser W) (Y : XLau (mkQ b c)) : Prop :=
  Exp b c f.re Y.re ∧ Exp b c f.im Y.im

lemma LocE.add {f g : Xser W} {Y Z : XLau (mkQ b c)} (h : LocE b c f Y) (h' : LocE b c g Z) :
    LocE b c (f + g) (Y + Z) := ⟨h.1.add h'.1, h.2.add h'.2⟩

lemma LocE.neg {f : Xser W} {Y : XLau (mkQ b c)} (h : LocE b c f Y) : LocE b c (-f) (-Y) :=
  ⟨h.1.neg, h.2.neg⟩

lemma LocE.sub {f g : Xser W} {Y Z : XLau (mkQ b c)} (h : LocE b c f Y) (h' : LocE b c g Z) :
    LocE b c (f - g) (Y - Z) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact h.add h'.neg

lemma LocE.mul {f g : Xser W} {Y Z : XLau (mkQ b c)} (h : LocE b c f Y) (h' : LocE b c g Z) :
    LocE b c (f * g) (Y * Z) := by
  constructor
  · rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_mul]
    exact (h.1.mul h'.1).add ((Exp.X.mul h.2).mul h'.2)
  · rw [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_mul, zero_mul, zero_mul, zero_mul, zero_mul,
      add_zero, add_zero]
    exact (h.1.mul h'.2).add (h.2.mul h'.1)

lemma LocE.pow {f : Xser W} {Y : XLau (mkQ b c)} (h : LocE b c f Y) (n : ℕ) :
    LocE b c (f ^ n) (Y ^ n) := by
  induction n with
  | zero => exact ⟨by simpa using Exp.C (b := b) (c := c) 1, by simpa using Exp.zero⟩
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

lemma LocE.of_re {f : PowerSeries W} {Y : (Quo b)⸨X⸩} (h : Exp b c f Y) :
    LocE b c ⟨f, 0⟩ ⟨Y, 0⟩ := ⟨h, Exp.zero⟩

lemma LocE.omega : LocE b c ⟨0, 1⟩ ⟨0, 1⟩ := ⟨Exp.zero, by simpa using Exp.C (b := b) (c := c) 1⟩

lemma LocE.one : LocE b c 1 1 := ⟨by simpa using Exp.C (b := b) (c := c) 1, Exp.zero⟩

lemma LocE.natCast (n : ℕ) : LocE b c n n := by
  induction n with
  | zero => simpa using LocE.of_re (b := b) (c := c) Exp.zero
  | succ n ih => push_cast; exact ih.add .one

lemma LocE.sum {ι : Type*} (s : Finset ι) {f : ι → Xser W} {Y : ι → XLau (mkQ b c)}
    (h : ∀ i ∈ s, LocE b c (f i) (Y i)) : LocE b c (∑ i ∈ s, f i) (∑ i ∈ s, Y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using LocE.natCast (b := b) (c := c) 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma LocE.congr {f g : Xser W} {Y : XLau (mkQ b c)} (h : PowerSeries.C b ∣ f.re - g.re)
    (h' : PowerSeries.C b ∣ f.im - g.im) (H : LocE b c g Y) : LocE b c f Y :=
  ⟨H.1.congr h, H.2.congr h'⟩

/-- Inverses. -/
lemma LocE.inv [IsDomain W] [Nontrivial (Quo b)] (hA : ∀ x : Quo b, IsUnit x ∨ IsNilpotent x)
    (hb : ∀ x y : W, IsUnit x → b ∣ x - y → IsUnit y) {f g : Xser W} {Y Z : XLau (mkQ b c)}
    (h0 : IsUnit (PowerSeries.constantCoeff f.re)) (hfg : f * g = 1) (hYZ : Y * Z = 1)
    (h : LocE b c f Y) : LocE b c g Z := by
  have hn : Exp b c (f.re * f.re - PowerSeries.X * f.im * f.im)
      (Y.re * Y.re - (HahnSeries.C (mkQ b c) + HahnSeries.single 1 1) * Y.im * Y.im) := by
    rw [sub_eq_add_neg, sub_eq_add_neg]
    exact (h.1.mul h.1).add ((Exp.X.mul h.2).mul h.2).neg
  have hn0 : IsUnit (PowerSeries.constantCoeff (f.re * f.re - PowerSeries.X * f.im * f.im)) := by
    simpa using h0.mul h0
  have e1 := congrArg QuadraticAlgebra.re hfg
  have e2 := congrArg QuadraticAlgebra.im hfg
  have e3 := congrArg QuadraticAlgebra.re hYZ
  have e4 := congrArg QuadraticAlgebra.im hYZ
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_one,
    QuadraticAlgebra.im_one, zero_mul, add_zero] at e1 e2 e3 e4
  constructor
  · refine (Exp.div hA hb hn0 (h := f.re) ?_ hn h.1).2 _ ?_
    · linear_combination f.re * e1 - PowerSeries.X * f.im * e2
    · linear_combination Y.re * e3 - (HahnSeries.C (mkQ b c) + HahnSeries.single 1 1) * Y.im * e4
  · refine (Exp.div hA hb hn0 (h := -f.im) ?_ hn h.2.neg).2 _ ?_
    · linear_combination f.re * e2 - f.im * e1
    · linear_combination Y.re * e4 - Y.im * e3

end LocE

end

end HT

#print axioms HT.criterion_simple
#print axioms HT.evod
#print axioms HT.LocE.inv
