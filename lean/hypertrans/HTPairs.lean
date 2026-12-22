import HTIndep
import HTExp

/-!
# Differential independence of pairs with proportional poles

`indep_pairs`: a variant of Theorem 2.10 for series `f (i, k)`, `i ∈ {0, 1}`, `k` in a linearly ordered set.  At the
point `e²` both `f (0, k)` and `f (1, k)` have a simple pole of the same size, and the ratio of the residues is
congruent to `e ^ deg k`, `deg k` odd; the series with a smaller `k` are regular there.  At one point the pole of
`f (1, k)` is removed by subtracting a constant multiple of `f (0, k)`, and `point_bound'` applies.
-/

namespace HT

open Polynomial LaurentSeries Filter

noncomputable section

section Shear
variable {ι R : Type*} [CommRing R] [DecidableEq ι]

/-- The substitution `Y_{i₁,j} ↦ Y_{i₁,j} + r Y_{i₀,j}`. -/
def shear (i₀ i₁ : ι) (r : R) : MvPolynomial (ι × ℕ) R[X] →ₐ[R[X]] MvPolynomial (ι × ℕ) R[X] :=
  MvPolynomial.bind₁ fun p => MvPolynomial.X p +
    if p.1 = i₁ then MvPolynomial.C (C r) * MvPolynomial.X (i₀, p.2) else 0

lemma dq_iter_add_C_mul (f g : PowerSeries R) (r : R) (j : ℕ) :
    dq^[j] (f + PowerSeries.C r * g) = dq^[j] f + PowerSeries.C r * dq^[j] g := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    ext n
    simp [PowerSeries.coeff_derivative]

lemma evalADEs_shear (i₀ i₁ : ι) (r : R) (f : ι → PowerSeries R) (P : MvPolynomial (ι × ℕ) R[X]) :
    evalADEs f (shear i₀ i₁ r P) =
      evalADEs (fun l => f l + if l = i₁ then PowerSeries.C r * f i₀ else 0) P := by
  unfold evalADEs shear
  rw [← MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂Hom_bind₁, MvPolynomial.coe_eval₂Hom]
  congr 1
  funext p
  by_cases h : p.1 = i₁
  · simp only [if_pos h, map_add, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C]
    rw [dq_iter_add_C_mul]
    simp
  · simp only [if_neg h, add_zero, MvPolynomial.eval₂Hom_X']

lemma pderiv_shear {i₀ i₁ : ι} (h : i₀ ≠ i₁) (r : R) (N : ℕ) (P : MvPolynomial (ι × ℕ) R[X]) :
    MvPolynomial.pderiv (i₀, N) (shear i₀ i₁ r P) = shear i₀ i₁ r (MvPolynomial.pderiv (i₀, N) P) +
      MvPolynomial.C (C r) * shear i₀ i₁ r (MvPolynomial.pderiv (i₁, N) P) := by
  have hX : ∀ q : ι × ℕ, MvPolynomial.pderiv (i₀, N) (shear i₀ i₁ r (MvPolynomial.X q)) =
      shear i₀ i₁ r (MvPolynomial.pderiv (i₀, N) (MvPolynomial.X q)) +
      MvPolynomial.C (C r) * shear i₀ i₁ r (MvPolynomial.pderiv (i₁, N) (MvPolynomial.X q)) := by
    rintro ⟨l, j⟩
    have e : shear i₀ i₁ r (MvPolynomial.X (l, j)) = MvPolynomial.X (l, j) +
        if l = i₁ then MvPolynomial.C (C r) * MvPolynomial.X (i₀, j) else 0 := by
      rw [shear, MvPolynomial.bind₁_X_right]
    rw [e, map_add]
    by_cases h1 : l = i₁
    · subst h1
      rw [if_pos rfl, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X_of_ne (fun e => h (Prod.ext_iff.1 e).1.symm)]
      by_cases h2 : j = N
      · subst h2
        rw [MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_self, map_zero, map_one]
      · rw [MvPolynomial.pderiv_X_of_ne (fun e => h2 (Prod.ext_iff.1 e).2),
          MvPolynomial.pderiv_X_of_ne (fun e => h2 (Prod.ext_iff.1 e).2), map_zero]
    · rw [if_neg h1, map_zero, MvPolynomial.pderiv_X_of_ne (i := (i₁, N)) (fun e => h1 (Prod.ext_iff.1 e).1),
        map_zero, mul_zero]
      by_cases h2 : (l, j) = (i₀, N)
      · rw [h2, MvPolynomial.pderiv_X_self, map_one]
      · rw [MvPolynomial.pderiv_X_of_ne h2, map_zero]
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : shear i₀ i₁ r (MvPolynomial.C a) = MvPolynomial.C a := MvPolynomial.bind₁_C_right _ _
    rw [this]; simp
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p q hp =>
    simp only [map_mul, map_add, MvPolynomial.pderiv_mul, hp, hX q]
    ring

lemma vars_shear {i₀ i₁ : ι} {r : R} {P : MvPolynomial (ι × ℕ) R[X]} {p : ι × ℕ}
    (hp : p ∈ (shear i₀ i₁ r P).vars) : p ∈ P.vars ∨ p.1 = i₀ ∧ (i₁, p.2) ∈ P.vars := by
  classical
  obtain ⟨q, hq, hpq⟩ := MvPolynomial.mem_vars_bind₁ _ _ hp
  by_cases hR : Nontrivial R
  · rcases Finset.mem_union.1 (MvPolynomial.vars_add_subset _ _ hpq) with h | h
    · rw [MvPolynomial.vars_X, Finset.mem_singleton] at h
      exact Or.inl (h ▸ hq)
    · split_ifs at h with h1
      · have h2 := MvPolynomial.vars_mul _ _ h
        rw [MvPolynomial.vars_C, Finset.empty_union, MvPolynomial.vars_X, Finset.mem_singleton] at h2
        subst h2
        exact Or.inr ⟨rfl, by rw [← h1]; exact hq⟩
      · simp at h
  · have := not_nontrivial_iff_subsingleton.1 hR
    have h0 : P = 0 := Subsingleton.elim _ _
    rw [h0] at hq
    simp at hq

end Shear

section Content
variable {W : Type*} [CommRing W] [IsDomain W]

omit [IsDomain W] in
/-- The common content of two series. -/
lemma exists_content₂ {π : W} (hsep : ∀ x : W, (∀ n : ℕ, π ^ n ∣ x) → x = 0)
    {g₀ g₁ : PowerSeries W} (hg : g₀ ≠ 0 ∨ g₁ ≠ 0) :
    ∃ (α : ℕ) (w₀ w₁ : PowerSeries W), g₀ = PowerSeries.C (π ^ α) * w₀ ∧ g₁ = PowerSeries.C (π ^ α) * w₁ ∧
      ¬ (PowerSeries.C π ∣ w₀ ∧ PowerSeries.C π ∣ w₁) := by
  classical
  have hzero : ∀ g : PowerSeries W, (∀ n : ℕ, PowerSeries.C (π ^ n) ∣ g) → g = 0 := by
    intro g hcon
    ext i
    rw [map_zero]
    refine hsep _ fun n => ?_
    obtain ⟨w, hw⟩ := hcon n
    rw [hw, PowerSeries.coeff_C_mul]
    exact dvd_mul_right _ _
  have hex : ∃ n : ℕ, ¬ (PowerSeries.C (π ^ n) ∣ g₀ ∧ PowerSeries.C (π ^ n) ∣ g₁) := by
    by_contra hcon
    push Not at hcon
    rcases hg with h | h
    · exact h (hzero _ fun n => (hcon n).1)
    · exact h (hzero _ fun n => (hcon n).2)
  have h0 : Nat.find hex ≠ 0 := by
    intro h
    have := Nat.find_spec hex
    rw [h] at this
    simp at this
  obtain ⟨α, hα⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have h1 : PowerSeries.C (π ^ α) ∣ g₀ ∧ PowerSeries.C (π ^ α) ∣ g₁ := by
    by_contra h
    have := Nat.find_min' hex h
    omega
  obtain ⟨⟨w₀, hw₀⟩, ⟨w₁, hw₁⟩⟩ := h1
  refine ⟨α, w₀, w₁, hw₀, hw₁, ?_⟩
  rintro ⟨⟨w', rfl⟩, ⟨w'', rfl⟩⟩
  apply Nat.find_spec hex
  rw [hα]
  exact ⟨⟨w', by rw [hw₀, pow_succ, map_mul]; ring⟩, ⟨w'', by rw [hw₁, pow_succ, map_mul]; ring⟩⟩

/-- The generic value of `S(g)`, for `g` congruent to rational series. -/
lemma exists_generic {ι : Type*} {π : W} (hπ0 : π ≠ 0) {g : ι → PowerSeries W} {α : ℕ}
    (hg : ∀ l, ∃ ρ : PowerSeries W, PowerSeries.C (π ^ (α + 1)) ∣ g l - ρ ∧
      ∃ d n : W[X], IsUnit (d.coeff 0) ∧ (d : PowerSeries W) * ρ = n)
    (S : MvPolynomial (ι × ℕ) W[X]) {w : PowerSeries W} (hw : evalADEs g S = PowerSeries.C (π ^ α) * w) :
    ∃ d n : W[X], IsUnit (d.coeff 0) ∧ PowerSeries.C (π ^ (α + 1)) ∣ (d : PowerSeries W) * evalADEs g S -
      PowerSeries.C (π ^ α) * (n : PowerSeries W) ∧ PowerSeries.C π ∣ (d : PowerSeries W) * w - n := by
  choose ρ hρg Q₁ P₁ hQ hρ using hg
  obtain ⟨d, n', hd, hdn⟩ := exists_num_den_gen hQ hρ S
  obtain ⟨e, he⟩ := evalADEs_congr (f := g) (g := ρ)
    (fun l => by rw [← neg_sub]; exact (dvd_neg).2 (hρg l)) S
  have hn' : (n' : PowerSeries W) =
      PowerSeries.C (π ^ α) * ((d : PowerSeries W) * w + PowerSeries.C π * (d * e)) := by
    rw [← hdn, show evalADEs ρ S = evalADEs g S + PowerSeries.C (π ^ (α + 1)) * e by rw [← he]; ring,
      hw, pow_succ, map_mul]
    ring
  have hdvd : Polynomial.C (π ^ α) ∣ n' := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro l
    rw [← Polynomial.coeff_coe, hn', PowerSeries.coeff_C_mul]
    exact dvd_mul_right _ _
  obtain ⟨n₁, rfl⟩ := hdvd
  rw [Polynomial.coe_mul, Polynomial.coe_C] at hn'
  have hC0 : (PowerSeries.C (π ^ α) : PowerSeries W) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ PowerSeries.C_injective]
    exact pow_ne_zero _ hπ0
  have hn₁ := mul_left_cancel₀ hC0 hn'
  refine ⟨d, n₁, hd, ⟨-(d * e), ?_⟩, ⟨-(d * e), ?_⟩⟩
  · rw [hn₁, hw, pow_succ, map_mul]
    ring
  · rw [hn₁]; ring

omit [IsDomain W] in
/-- `t^k` with `k` odd is independent of `1` over functions of `t²`, modulo `π`. -/
lemma not_dvd_expand {π : W} {k : ℕ} (hk : Odd k) {n₀ n₁ : W[X]} (h : ¬ (C π ∣ n₀ ∧ C π ∣ n₁)) :
    ¬ C π ∣ expand W 2 n₀ + X ^ k * expand W 2 n₁ := by
  intro hd
  apply h
  rw [C_dvd_iff_dvd_coeff] at hd
  obtain ⟨m, rfl⟩ := hk
  constructor
  · rw [C_dvd_iff_dvd_coeff]
    intro i
    have := hd (i * 2)
    rw [coeff_add, coeff_expand_mul two_pos, coeff_X_pow_mul'] at this
    split_ifs at this with h1
    · rw [coeff_expand two_pos, if_neg (by omega), add_zero] at this
      exact this
    · rwa [add_zero] at this
  · rw [C_dvd_iff_dvd_coeff]
    intro i
    have := hd (i * 2 + (2 * m + 1))
    rw [coeff_add, coeff_X_pow_mul, coeff_expand_mul two_pos, coeff_expand two_pos, if_neg (by omega),
      zero_add] at this
    exact this

end Content

section Local
variable {W : Type*} [CommRing W]

/-- The expansion of `f` at `c` modulo `b` is regular. -/
def RegAt (b c : W) (f : PowerSeries W) : Prop :=
  ∃ Y : (Quo b)⸨X⸩, Exp b c f Y ∧ ∀ j : ℕ, 1 ≤ j → Y.coeff (-(j : ℤ)) = 0

/-- The expansion of `f` at `c` modulo `b` has a pole of order at most one, with residue `x`. -/
def PoleAt (b c x : W) (f : PowerSeries W) : Prop :=
  ∃ Y : (Quo b)⸨X⸩, Exp b c f Y ∧ (∀ j : ℕ, 1 < j → Y.coeff (-(j : ℤ)) = 0) ∧ Y.coeff (-1) = mkQ b x

lemma RegAt.zero (b c : W) : RegAt b c 0 := ⟨0, Exp.zero, fun _ _ => rfl⟩

/-- A combination without residue. -/
lemma PoleAt.comb {b c x y r : W} {f g : PowerSeries W} (hf : PoleAt b c x f) (hg : PoleAt b c y g)
    (h : y - r * x = 0) : RegAt b c (g - PowerSeries.C r * f) := by
  obtain ⟨Y, h1, h2, h3⟩ := hf
  obtain ⟨Z, h1', h2', h3'⟩ := hg
  refine ⟨Z + -(HahnSeries.C (mkQ b r) * Y), by rw [sub_eq_add_neg]; exact h1'.add ((Exp.C r).mul h1).neg, ?_⟩
  intro j hj
  rw [HahnSeries.coeff_add, HahnSeries.coeff_neg, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul]
  rcases eq_or_lt_of_le hj with rfl | hj
  · rw [Nat.cast_one, h3, h3', smul_eq_mul, ← map_mul, ← sub_eq_add_neg, ← map_sub, h, map_zero]
  · rw [h2 j hj, h2' j hj, smul_zero, neg_zero, add_zero]

lemma Exp.exists_rat {b c : W} {f : PowerSeries W} {Y : (Quo b)⸨X⸩} (h : Exp b c f Y) :
    ∃ ρ : PowerSeries W, PowerSeries.C b ∣ f - ρ ∧
      ∃ d n : W[X], IsUnit (d.coeff 0) ∧ (d : PowerSeries W) * ρ = n := by
  obtain ⟨ρ, h1, d, n, h2, h3, -⟩ := h
  exact ⟨ρ, h1, d, n, h2, h3⟩

lemma Exp.expandsMod [IsDomain W] (B : RootPlace W W) {M : ℕ} {c : W} {f : PowerSeries W}
    {Y : (Quo (B.π ^ M))⸨X⸩} (h : Exp (B.π ^ M) c f Y) {a : ℤ → W} (ha : ∀ j, mkQ (B.π ^ M) (a j) = Y.coeff j) :
    ExpandsMod B.π B.v B.hv f c a M := by
  obtain ⟨ρ, h3, d, m, hd, h4, h5⟩ := h
  refine ⟨M, le_rfl, ?_⟩
  have hle : Ideal.span {B.π ^ M} ≤ lvl B.v B.hv (M : ℝ) := by
    rw [Ideal.span_singleton_le_iff_mem, lvl_mem]
    exact (B.π_pow_dvd_iff _ _).1 dvd_rfl
  let θ : Quo (B.π ^ M) →+* W ⧸ lvl B.v B.hv (M : ℝ) := Ideal.Quotient.factor hle
  refine ⟨m, d, Y.map θ, hd, ?_, fun j => ?_, ?_⟩
  · rw [← h4, ← mul_sub]; exact h3.mul_left _
  · change θ (Y.coeff j) = _
    rw [← ha]; rfl
  · have h := congrArg (fun z => HahnSeries.map z θ) h5
    simp only [map_mul_laurent, xpand_map] at h
    exact h

lemma RegAt.expandsMod [IsDomain W] (B : RootPlace W W) {M : ℕ} {c : W} {f : PowerSeries W}
    (h : RegAt (B.π ^ M) c f) : ∃ a : ℤ → W, ExpandsMod B.π B.v B.hv f c a M ∧
      ∀ j : ℕ, 1 ≤ j → a (-(j : ℤ)) = 0 := by
  obtain ⟨Y, h1, h2⟩ := h
  choose a ha using fun j => Ideal.Quotient.mk_surjective (I := Ideal.span {B.π ^ M}) (Y.coeff j)
  refine ⟨fun j => if j < 0 then 0 else a j, h1.expandsMod B fun j => ?_, fun j hj => if_pos (by omega)⟩
  beta_reduce
  split_ifs with hj
  · obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -j by omega)
    rw [show j = -(i : ℤ) by omega, h2 i (by omega), map_zero]
  · exact ha j

lemma PoleAt.expandsMod [IsDomain W] (B : RootPlace W W) {M : ℕ} {c x : W} {f : PowerSeries W}
    (h : PoleAt (B.π ^ M) c x f) : ∃ a : ℤ → W, ExpandsMod B.π B.v B.hv f c a M ∧
      a (-1) = x ∧ ∀ j : ℕ, 1 < j → a (-(j : ℤ)) = 0 := by
  obtain ⟨Y, h1, h2, h3⟩ := h
  choose a ha using fun j => Ideal.Quotient.mk_surjective (I := Ideal.span {B.π ^ M}) (Y.coeff j)
  refine ⟨fun j => if j = -1 then x else if j < 0 then 0 else a j, h1.expandsMod B fun j => ?_, if_pos rfl,
    fun j hj => by beta_reduce; rw [if_neg (by omega), if_pos (by omega)]⟩
  beta_reduce
  split_ifs with hj1 hj
  · rw [hj1, h3]
  · obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -j by omega)
    rw [show j = -(i : ℤ) by omega, h2 i (by omega), map_zero]
  · exact ha j

end Local

/-- **Differential independence of pairs.** -/
theorem indep_pairs {W : Type*} [CommRing W] [IsDomain W] [CharZero W] (B : RootPlace W W)
    {κ : Type*} [LinearOrder κ] (deg : κ → ℕ) (hdeg : ∀ k, Odd (deg k))
    (f : Bool × κ → PowerSeries W) (e : ℕ → W) (he : ∀ i j, i ≠ j → B.v (e i - e j) = 0)
    (M n : κ → ℕ → ℕ) (hMn : ∀ k t, M k t ≤ 2 * n k t)
    (hlim : ∀ k, Tendsto (fun t => M k t - n k t) atTop atTop)
    (hreg : ∀ k l, l < k → ∀ i t, RegAt (B.π ^ M k t) (e t ^ 2) (f (i, l)))
    (hpole : ∀ k t, ∃ r₀ r₁ : W, IsUnit r₀ ∧ B.π ∣ r₁ - e t ^ deg k * r₀ ∧
      PoleAt (B.π ^ M k t) (e t ^ 2) (B.π ^ n k t * r₀) (f (false, k)) ∧
      PoleAt (B.π ^ M k t) (e t ^ 2) (B.π ^ n k t * r₁) (f (true, k))) :
    DiffIndep f := by
  classical
  have hπ0 : B.π ≠ 0 := by
    intro h
    have := B.hπ
    rw [h, map_zero, B.v.map_zero] at this
    exact absurd this (by simp)
  by_contra hcon
  unfold DiffIndep at hcon
  push Not at hcon
  have hex : ∃ d, ∃ P : MvPolynomial ((Bool × κ) × ℕ) W[X], P ≠ 0 ∧ evalADEs f P = 0 ∧ P.totalDegree = d := by
    obtain ⟨P, h0, h1⟩ := hcon
    exact ⟨_, P, h0, h1, rfl⟩
  obtain ⟨P, hP0, hPf, hPd⟩ := Nat.find_spec hex
  have hmin : ∀ S : MvPolynomial ((Bool × κ) × ℕ) W[X], S ≠ 0 → S.totalDegree < P.totalDegree →
      evalADEs f S ≠ 0 := by
    intro S hS0 hSd hSf
    rw [hPd] at hSd
    exact Nat.find_min hex hSd ⟨S, hS0, hSf, rfl⟩
  have hvars : P.vars.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    obtain ⟨p, rfl⟩ : ∃ p, P = MvPolynomial.C p := ⟨_, MvPolynomial.vars_eq_empty_iff_eq_C.1 h⟩
    simp only [evalADEs, MvPolynomial.eval₂_C] at hPf
    have : p = 0 := Polynomial.coe_injective W (by simpa using hPf)
    exact hP0 (by rw [this, map_zero])
  -- the largest `k` that occurs, and the highest order of a derivative with this `k`
  have hI : (P.vars.image fun p => p.1.2).Nonempty := hvars.image _
  set k := (P.vars.image fun p => p.1.2).max' hI with hk
  have hkle : ∀ p ∈ P.vars, p.1.2 ≤ k := fun p hp =>
    Finset.le_max' _ _ (Finset.mem_image_of_mem (fun p : (Bool × κ) × ℕ => p.1.2) hp)
  have hO : ((P.vars.filter fun p => p.1.2 = k).image Prod.snd).Nonempty := by
    obtain ⟨p, hp, hp2⟩ := Finset.mem_image.1 ((P.vars.image fun p => p.1.2).max'_mem hI)
    exact ⟨p.2, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hp, hp2⟩)⟩
  set N := ((P.vars.filter fun p => p.1.2 = k).image Prod.snd).max' hO with hNdef
  have hNmem : ∃ i, ((i, k), N) ∈ P.vars := by
    obtain ⟨p, hp, hp2⟩ := Finset.mem_image.1 (Finset.max'_mem _ hO)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    exact ⟨p.1.1, by rw [← h2, hNdef, ← hp2]; exact h1⟩
  have hN : ∀ p ∈ P.vars, p.1.2 = k → p.2 ≤ N := fun p hp h =>
    Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hp, h⟩))
  -- the series with a larger `k` are replaced by `0`
  set g : Bool × κ → PowerSeries W := fun l => if l.2 ≤ k then f l else 0 with hg
  have hrep : ∀ R : MvPolynomial ((Bool × κ) × ℕ) W[X], (∀ p ∈ R.vars, p.1.2 ≤ k) →
      evalADEs g R = evalADEs f R := by
    intro R hR
    refine MvPolynomial.eval₂_congr _ _ _ ?_
    intro i t hi ht
    simp only [hg]
    rw [if_pos (hR i ((MvPolynomial.mem_vars_iff_mem_support i).2 ⟨t, MvPolynomial.mem_support_iff.2 ht, hi⟩))]
  have hSvars : ∀ i, ∀ p ∈ (MvPolynomial.pderiv ((i, k), N) P).vars, p.1.2 ≤ k := by
    intro i p hp
    obtain ⟨d, hd, hdp⟩ := (MvPolynomial.mem_vars_iff_mem_support p).1 hp
    refine hkle p ((MvPolynomial.mem_vars_iff_mem_support p).2 ⟨d + Finsupp.single ((i, k), N) 1, ?_, ?_⟩)
    · rw [MvPolynomial.mem_support_iff] at hd ⊢
      rw [coeff_pderiv_gen] at hd
      exact left_ne_zero_of_mul hd
    · rw [Finsupp.mem_support_iff] at hdp ⊢
      rw [Finsupp.add_apply]; omega
  have hPg : evalADEs g P = 0 := by rw [hrep P hkle, hPf]
  set S : Bool → MvPolynomial ((Bool × κ) × ℕ) W[X] := fun i => MvPolynomial.pderiv ((i, k), N) P with hS
  have hSne : evalADEs g (S false) ≠ 0 ∨ evalADEs g (S true) ≠ 0 := by
    obtain ⟨i, hi⟩ := hNmem
    have h1 : evalADEs g (S i) ≠ 0 := by
      rw [hrep _ (hSvars i)]
      exact hmin _ (pderiv_ne_zero_gen hi) (totalDegree_pderiv_lt_gen hi)
    cases i
    · exact Or.inl h1
    · exact Or.inr h1
  clear hmin
  obtain ⟨α, w₀, w₁, hw₀, hw₁, hw⟩ := exists_content₂ B.hsep hSne
  have hsize : ∀ A : ℕ, ∀ᶠ t in atTop, n k t + A < M k t := by
    intro A
    filter_upwards [(hlim k).eventually_gt_atTop A] with t ht
    omega
  -- the generic values
  obtain ⟨d, n₀, n₁, hn₀, hn₁, hnn⟩ : ∃ d n₀ n₁ : W[X],
      PowerSeries.C (B.π ^ (α + 1)) ∣ (d : PowerSeries W) * evalADEs g (S false) -
        PowerSeries.C (B.π ^ α) * (n₀ : PowerSeries W) ∧
      PowerSeries.C (B.π ^ (α + 1)) ∣ (d : PowerSeries W) * evalADEs g (S true) -
        PowerSeries.C (B.π ^ α) * (n₁ : PowerSeries W) ∧ ¬ (C B.π ∣ n₀ ∧ C B.π ∣ n₁) := by
    obtain ⟨t, ht⟩ := (hsize (α + 1)).exists
    have hrat : ∀ l, ∃ ρ : PowerSeries W, PowerSeries.C (B.π ^ (α + 1)) ∣ g l - ρ ∧
        ∃ d n : W[X], IsUnit (d.coeff 0) ∧ (d : PowerSeries W) * ρ = n := by
      rintro ⟨i, l⟩
      have key : ∀ Y, Exp (B.π ^ M k t) (e t ^ 2) (f (i, l)) Y →
          ∃ ρ : PowerSeries W, PowerSeries.C (B.π ^ (α + 1)) ∣ f (i, l) - ρ ∧
          ∃ d n : W[X], IsUnit (d.coeff 0) ∧ (d : PowerSeries W) * ρ = n := by
        intro Y hY
        obtain ⟨ρ, h1, h2⟩ := hY.exists_rat
        exact ⟨ρ, (_root_.map_dvd PowerSeries.C (pow_dvd_pow B.π (by omega))).trans h1, h2⟩
      simp only [hg]
      split_ifs with hl
      · rcases eq_or_lt_of_le hl with h | h
        · obtain ⟨r₀, r₁, -, -, ⟨Y, hY, -⟩, ⟨Z, hZ, -⟩⟩ := hpole k t
          cases i
          · exact key Y (by rw [h]; exact hY)
          · exact key Z (by rw [h]; exact hZ)
        · obtain ⟨Y, hY, -⟩ := hreg k l h i t
          exact key _ hY
      · exact ⟨0, by simp, 1, 0, by simp, by simp⟩
    obtain ⟨d₀, m₀, hd₀, h1, h2⟩ := exists_generic hπ0 hrat (S false) hw₀
    obtain ⟨d₁, m₁, hd₁, h1', h2'⟩ := exists_generic hπ0 hrat (S true) hw₁
    have hun : ∀ d : W[X], IsUnit (d.coeff 0) → IsUnit (d : PowerSeries W) := fun d hd => by
      rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe]; exact hd
    have hu : IsUnit ((d₀ : PowerSeries W) * d₁) := (hun _ hd₀).mul (hun _ hd₁)
    have hcoe : ∀ m : W[X], C B.π ∣ m → PowerSeries.C B.π ∣ (m : PowerSeries W) := by
      rintro _ ⟨m, rfl⟩
      exact ⟨m, by rw [Polynomial.coe_mul, Polynomial.coe_C]⟩
    refine ⟨d₀ * d₁, d₁ * m₀, d₀ * m₁, ?_, ?_, ?_⟩
    · have := h1.mul_left (d₁ : PowerSeries W)
      convert this using 1
      push_cast; ring
    · have := h1'.mul_left (d₀ : PowerSeries W)
      convert this using 1
      push_cast; ring
    · rintro ⟨h3, h4⟩
      apply hw
      constructor
      · refine (hu.dvd_mul_left).1 ?_
        have := (h2.mul_left (d₁ : PowerSeries W)).add (hcoe _ h3)
        convert this using 1
        push_cast; ring
      · refine (hu.dvd_mul_left).1 ?_
        have := (h2'.mul_left (d₀ : PowerSeries W)).add (hcoe _ h4)
        convert this using 1
        push_cast; ring
  -- the valuation of `N!`
  have hfin : B.v (((1 : ℕ).ascFactorial N : ℕ) : W) ≠ ⊤ := by
    intro htop
    have hne : (((1 : ℕ).ascFactorial N : ℕ) : W) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ascFactorial_pos 0 N).ne'
    refine hne (B.hsep _ fun n => ?_)
    refine (B.π_pow_dvd_iff _ _).2 ?_
    rw [htop]; exact le_top
  obtain ⟨F, hF⟩ := WithTop.ne_top_iff_exists.1 hfin
  obtain ⟨F', hF'⟩ := exists_nat_ge F
  -- a good point
  obtain ⟨t, ht1, ht2⟩ := ((eventually_unit_value B.π B.v B.hv B.hred
    (not_dvd_expand (hdeg k) hnn) he).and (hsize (F' + α + 1))).exists
  have ht3 := hMn k t
  obtain ⟨r₀, r₁, hr₀, hr₁, hp₀, hp₁⟩ := hpole k t
  obtain ⟨u, rfl⟩ := hr₀
  set r : W := r₁ * ↑u⁻¹ with hr
  have hru : r * u = r₁ := by rw [hr, mul_assoc, Units.inv_mul, mul_one]
  have hrr : B.π ∣ r - e t ^ deg k := by
    have := hr₁.mul_right (↑u⁻¹ : W)
    convert this using 1
    rw [hr, sub_mul, mul_assoc (e t ^ deg k), Units.mul_inv, mul_one]
  set i₀ : Bool × κ := (false, k) with hi₀
  set i₁ : Bool × κ := (true, k) with hi₁
  have hne : i₀ ≠ i₁ := by simp [hi₀, hi₁]
  set f' : Bool × κ → PowerSeries W := fun l => g l - if l = i₁ then PowerSeries.C r * g i₀ else 0 with hf'
  have hf'0 : f' i₀ = f i₀ := by simp only [hf']; rw [if_neg hne, sub_zero, hg]; exact if_pos le_rfl
  have hf'g : (fun l => f' l + if l = i₁ then PowerSeries.C r * f' i₀ else 0) = g := by
    funext l
    have : f' i₀ = g i₀ := by simp only [hf']; rw [if_neg hne, sub_zero]
    rw [this]
    simp only [hf', sub_add_cancel]
  have hreg' : ∀ l, l ≠ i₀ → RegAt (B.π ^ M k t) (e t ^ 2) (f' l) := by
    rintro ⟨i, l⟩ hl
    by_cases h1 : (i, l) = i₁
    · have h2 : f' (i, l) = f i₁ - PowerSeries.C r * f i₀ := by
        simp only [hf']
        rw [if_pos h1, h1]
        simp only [hg]
        rw [if_pos le_rfl, if_pos le_rfl]
      rw [h2]
      exact hp₀.comb hp₁ (by rw [← hru]; ring)
    · have h2 : f' (i, l) = g (i, l) := by simp only [hf']; rw [if_neg h1, sub_zero]
      rw [h2]
      simp only [hg]
      split_ifs with h3
      · refine hreg k l (lt_of_le_of_ne h3 fun h4 => ?_) i t
        subst h4
        cases i
        · exact hl rfl
        · exact h1 rfl
      · exact RegAt.zero _ _
  have hexp : ∀ l, ∃ a : ℤ → W, ExpandsMod B.π B.v B.hv (f' l) (e t ^ 2) a (M k t : ℝ) ∧
      (l ≠ i₀ → ∀ j : ℕ, 1 ≤ j → a (-(j : ℤ)) = 0) ∧
      (l = i₀ → a (-1) = B.π ^ n k t * u ∧ ∀ j : ℕ, 1 < j → a (-(j : ℤ)) = 0) := by
    intro l
    by_cases hl : l = i₀
    · obtain ⟨a, h1, h2⟩ := hp₀.expandsMod B
      exact ⟨a, by rw [hl, hf'0]; exact h1, fun h => absurd hl h, fun _ => h2⟩
    · obtain ⟨a, h1, h2⟩ := (hreg' l hl).expandsMod B
      exact ⟨a, h1, fun _ => h2, fun h => absurd h hl⟩
  choose a ha ha1 ha0 using hexp
  obtain ⟨ha2, ha3⟩ := ha0 i₀ rfl
  have hva : B.v (a i₀ (-1)) = ((n k t : ℝ) : WithTop ℝ) := by
    rw [ha2, B.v.map_mul, AddValuation.eq_zero_of_isUnit B.v B.hv u.isUnit, add_zero]
    simpa using v_natPow (V := W) B.π B.v B.hπ (n k t)
  have hP' : evalADEs f' (shear i₀ i₁ r P) = 0 := by rw [evalADEs_shear, hf'g, hPg]
  have hS' : evalADEs f' (MvPolynomial.pderiv (i₀, N) (shear i₀ i₁ r P)) =
      evalADEs g (S false) + PowerSeries.C r * evalADEs g (S true) := by
    rw [pderiv_shear hne]
    have h1 : ∀ Q Q' : MvPolynomial ((Bool × κ) × ℕ) W[X],
        evalADEs f' (Q + MvPolynomial.C (C r) * Q') = evalADEs f' Q + PowerSeries.C r * evalADEs f' Q' := by
      intro Q Q'
      unfold evalADEs
      rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C]
      simp
    rw [h1, evalADEs_shear, evalADEs_shear, hf'g]
  have hval : B.v ((n₀ + C r * n₁).eval₂ (algebraMap W W) (e t ^ 2)) = 0 := by
    have h1 : (expand W 2 n₀ + X ^ deg k * expand W 2 n₁).eval₂ (algebraMap W W) (e t) =
        n₀.eval (e t ^ 2) + e t ^ deg k * n₁.eval (e t ^ 2) := by
      rw [Algebra.algebraMap_self, eval₂_id, eval_add, eval_mul, eval_pow, eval_X, expand_eval, expand_eval]
    have h2 : (n₀ + C r * n₁).eval₂ (algebraMap W W) (e t ^ 2) =
        n₀.eval (e t ^ 2) + r * n₁.eval (e t ^ 2) := by
      rw [Algebra.algebraMap_self, eval₂_id, eval_add, eval_mul, eval_C]
    rw [h1] at ht1
    rw [h2]
    have h3 := B.hunit _ ht1
    refine AddValuation.eq_zero_of_isUnit B.v B.hv ?_
    rw [B.isUnit_iff] at h3 ⊢
    intro h4
    apply h3
    have := h4.sub (hrr.mul_right (n₁.eval (e t ^ 2)))
    convert this using 1
    ring
  have h := point_bound' B.π B.v B.hv B.hunit B.hπ i₀ (f := f') (P := shear i₀ i₁ r P) (N := N)
    (fun p hp hp0 => by
      rcases vars_shear hp with h | ⟨-, h⟩
      · exact hN p h (by rw [hp0])
      · exact hN (i₁, p.2) h rfl) hP' (α := α) (d₁ := d) (n₁ := n₀ + C r * n₁)
    (by
      rw [hS']
      have := hn₀.add (hn₁.mul_left (PowerSeries.C r))
      convert this using 1
      push_cast; ring) hval (a := a) (μ := (M k t : ℝ)) (n := (n k t : ℝ)) (m := 1) ha le_rfl
    (fun j hj => by
      rcases eq_or_lt_of_le hj with rfl | hj
      · rw [Nat.cast_one, hva]
      · rw [ha3 j hj, B.v.map_zero]; exact le_top)
    (by exact_mod_cast ht3)
    (fun j hj => by rw [ha3 j hj, B.v.map_zero]; exact le_top)
    (fun l hl j hj => by rw [ha1 l hl j hj, B.v.map_zero]; exact le_top)
    (by exact_mod_cast (by omega : α + 1 ≤ n k t)) (by exact_mod_cast (by omega : α + 1 ≤ M k t))
  rw [Nat.cast_one, hva, ← hF, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe] at h
  have h5 : ((n k t + (F' + α + 1) : ℕ) : ℝ) < M k t := by exact_mod_cast ht2
  push_cast at h5
  linarith

end

end HT
#print axioms HT.indep_pairs
