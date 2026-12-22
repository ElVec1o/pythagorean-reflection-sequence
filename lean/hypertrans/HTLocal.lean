import HTCriterion
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Local computations at a point, and the criterion for `f = ∑ λ^k r_k` (Proposition 3.1)

`Pol ψ c d g h` : the rational series `g ∈ O⟦q⟧` has at `c` the expansion `s^{-d} h(s)`, `h ∈ A⟦s⟧`.
`propB` is Proposition 3.1 (`prop:B`), deduced from `theoremA'_general`.
-/

namespace HT

open Polynomial LaurentSeries Filter

noncomputable section

/-! ### `q`-adically convergent sums -/

/-- `∑_k t_k` when `q^k ∣ t_k`: the coefficient of `q^n` is that of `t_0 + ⋯ + t_n`. -/
def qsum {R : Type*} [CommRing R] (t : ℕ → PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n => PowerSeries.coeff n (∑ k ∈ Finset.range (n + 1), t k)

section qsum
variable {R : Type*} [CommRing R] {t : ℕ → PowerSeries R}

lemma coeff_eq_zero_of_X_dvd {g : PowerSeries R} {k n : ℕ} (h : PowerSeries.X ^ k ∣ g) (hn : n < k) :
    PowerSeries.coeff n g = 0 := PowerSeries.X_pow_dvd_iff.1 h n hn

lemma coeff_qsum (ht : ∀ k, PowerSeries.X ^ k ∣ t k) {n L : ℕ} (h : n < L) :
    PowerSeries.coeff n (qsum t) = ∑ k ∈ Finset.range L, PowerSeries.coeff n (t k) := by
  rw [qsum, PowerSeries.coeff_mk, map_sum]
  refine Finset.sum_subset (Finset.range_mono h) fun k _ hk => ?_
  exact coeff_eq_zero_of_X_dvd (ht k) (by simpa using hk)

/-- The sum is characterised by its `q`-adic partial sums. -/
lemma qsum_unique (ht : ∀ k, PowerSeries.X ^ k ∣ t k) {f : PowerSeries R}
    (h : ∀ L, PowerSeries.X ^ L ∣ f - ∑ k ∈ Finset.range L, t k) : f = qsum t := by
  ext n
  have := coeff_eq_zero_of_X_dvd (h (n + 1)) (Nat.lt_succ_self n)
  rw [map_sub, sub_eq_zero, map_sum] at this
  rw [this, coeff_qsum ht (Nat.lt_succ_self n)]

lemma qsum_sub_dvd (ht : ∀ k, PowerSeries.X ^ k ∣ t k) (L : ℕ) :
    PowerSeries.X ^ L ∣ qsum t - ∑ k ∈ Finset.range L, t k := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro n hn
  rw [map_sub, map_sum, coeff_qsum ht hn, sub_self]

/-- Truncation of `∑ λ^k r_k` modulo `λ^L`. -/
lemma qsum_C_dvd {r : ℕ → PowerSeries R} (hr : ∀ k, PowerSeries.X ^ k ∣ r k) (l : R) (L : ℕ) :
    PowerSeries.C (l ^ L) ∣ qsum (fun k => PowerSeries.C (l ^ k) * r k) -
      ∑ k ∈ Finset.range L, PowerSeries.C (l ^ k) * r k := by
  have ht : ∀ k, PowerSeries.X ^ k ∣ PowerSeries.C (l ^ k) * r k := fun k => (hr k).mul_left _
  refine ⟨PowerSeries.mk fun n => ∑ k ∈ Finset.Ico L (L + n + 1),
    l ^ (k - L) * PowerSeries.coeff n (r k), ?_⟩
  ext n
  rw [map_sub, coeff_qsum ht (show n < L + n + 1 by omega), map_sum,
    Finset.range_eq_Ico, Finset.range_eq_Ico,
    ← Finset.sum_Ico_consecutive _ (Nat.zero_le L) (show L ≤ L + n + 1 by omega),
    add_sub_cancel_left, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [PowerSeries.coeff_C_mul, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' (Finset.mem_Ico.1 hk).1]

lemma map_qsum {S : Type*} [CommRing S] (i : R →+* S) (t : ℕ → PowerSeries R) :
    PowerSeries.map i (qsum t) = qsum fun k => PowerSeries.map i (t k) := by
  ext n
  simp [qsum, PowerSeries.coeff_map]

end qsum

/-! ### Poles -/

section Pol
variable {O A : Type*} [CommRing O] [CommRing A] {ψ : O →+* A} {c : A}

/-- `g` is rational with expansion `s^{-d} h(s)` at `c`. -/
def Pol (ψ : O →+* A) (c : A) (d : ℕ) (g : PowerSeries O) (h : PowerSeries A) : Prop :=
  Rel ψ c g (HahnSeries.single (-(d : ℤ)) 1 * HahnSeries.ofPowerSeries ℤ A h)

lemma Pol.poly (p : O[X]) : Pol ψ c 0 (p : PowerSeries O) (xpandS ψ c p) := by
  have := Rel.poly (ψ := ψ) (c := c) p
  rw [xpand_eq] at this
  simpa [Pol] using this

lemma Pol.mul {d d' : ℕ} {g g' : PowerSeries O} {h h' : PowerSeries A} (H : Pol ψ c d g h)
    (H' : Pol ψ c d' g' h') : Pol ψ c (d + d') (g * g') (h * h') := by
  have := Rel.mul H H'
  unfold Pol
  convert this using 1
  rw [map_mul, mul_mul_mul_comm, HahnSeries.single_mul_single, one_mul]
  congr 3
  push_cast; ring

lemma Pol.one : Pol ψ c 0 1 1 := by
  simpa using Pol.poly (ψ := ψ) (c := c) 1

lemma Pol.pow {d : ℕ} {g : PowerSeries O} {h : PowerSeries A} (H : Pol ψ c d g h) (m : ℕ) :
    Pol ψ c (m * d) (g ^ m) (h ^ m) := by
  induction m with
  | zero => simpa using Pol.one
  | succ m ih => rw [pow_succ, pow_succ, Nat.succ_mul]; exact ih.mul H

lemma Pol.add {d : ℕ} {g g' : PowerSeries O} {h h' : PowerSeries A} (H : Pol ψ c d g h)
    (H' : Pol ψ c d g' h') : Pol ψ c d (g + g') (h + h') := by
  have := Rel.add H H'
  unfold Pol
  rwa [map_add, mul_add]

lemma Pol.weaken {d : ℕ} {g : PowerSeries O} {h : PowerSeries A} (H : Pol ψ c d g h) (t : ℕ) :
    Pol ψ c (d + t) g (PowerSeries.X ^ t * h) := by
  unfold Pol at H ⊢
  convert H using 1
  rw [map_mul, HahnSeries.ofPowerSeries_X_pow, ← mul_assoc, HahnSeries.single_mul_single, one_mul]
  congr 3
  push_cast; ring

lemma Pol.coeff (d : ℕ) (h : PowerSeries A) (j : ℕ) :
    ((HahnSeries.single (-(d : ℤ)) 1 : A⸨X⸩) * HahnSeries.ofPowerSeries ℤ A h).coeff (-(j : ℤ)) =
      if j ≤ d then PowerSeries.coeff (d - j) h else 0 := by
  rw [HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add]
  split_ifs with hj
  · rw [show -(j : ℤ) + d = ((d - j : ℕ) : ℤ) by omega, LaurentSeries.coeff_coe_powerSeries]
  · rw [PowerSeries.coeff_coe, if_pos (by omega)]

/-- `1/(1-q^j) = ∑_t q^{jt}`. -/
def geom (R : Type*) [CommRing R] (j : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n => if j ∣ n then 1 else 0

lemma one_sub_mul_geom {R : Type*} [CommRing R] {j : ℕ} (hj : 1 ≤ j) :
    (1 - PowerSeries.X ^ j) * geom R j = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', geom, PowerSeries.coeff_mk,
    PowerSeries.coeff_one]
  by_cases h1 : j ≤ n
  · have h3 : j ∣ n - j ↔ j ∣ n := by
      constructor
      · intro h
        have := (Nat.dvd_add_right h).2 (dvd_refl j)
        rwa [Nat.sub_add_cancel h1] at this
      · exact fun h => Nat.dvd_sub h (dvd_refl j)
    rw [if_pos h1, PowerSeries.coeff_mk, if_neg (show ¬ n = 0 by omega)]
    simp [h3]
  · rw [if_neg h1, sub_zero]
    by_cases h0 : n = 0
    · simp [h0]
    · rw [if_neg h0, if_neg fun h => h1 (Nat.le_of_dvd (by omega) h)]

lemma map_geom {R S : Type*} [CommRing R] [CommRing S] (i : R →+* S) (j : ℕ) :
    PowerSeries.map i (geom R j) = geom S j := by
  ext n
  simp only [geom, PowerSeries.coeff_map, PowerSeries.coeff_mk]
  split_ifs <;> simp

lemma xpandS_X : xpandS ψ c Polynomial.X = PowerSeries.C c + PowerSeries.X := by
  simp [xpandS, xpandP]

/-- `1/(1-q^j)` is regular at `c` when `1 - c^j` is a unit. -/
lemma Pol.geom_reg {j : ℕ} (hj : 1 ≤ j) (hu : IsUnit (1 - c ^ j)) :
    ∃ g : PowerSeries A, IsUnit g ∧ Pol ψ c 0 (geom O j) g := by
  have h0 : IsUnit (1 - (PowerSeries.C c + PowerSeries.X : PowerSeries A) ^ j) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simpa using hu
  obtain ⟨t, ht⟩ := h0
  refine ⟨↑t⁻¹, Units.isUnit _, 1 - Polynomial.X ^ j, 1, ?_, ?_, ?_⟩
  · simp [Polynomial.coeff_X_pow, show ¬ 0 = j by omega]
  · have := one_sub_mul_geom (R := O) hj
    simpa using this
  · rw [xpand_eq, RingHom.comp_apply, RingHom.comp_apply, map_sub, map_pow, xpandS_X, map_one, ← ht]
    simp only [Nat.cast_zero, neg_zero, HahnSeries.single_zero_one, one_mul, ← map_mul,
      Units.mul_inv]

/-- The simple pole of `1/(1-q^N)` at a point with `c^N = 1`: the expansion is `s^{-1} g(s)` with
`N c^{N-1} g(0) = -1`. -/
lemma Pol.geom_pole {N : ℕ} (hN : 1 ≤ N) (hc : c ^ N = 1) (hu : IsUnit (N : A)) :
    ∃ g : PowerSeries A, IsUnit g ∧ Pol ψ c 1 (geom O N) g ∧
      (N : A) * c ^ (N - 1) * PowerSeries.constantCoeff g = -1 := by
  have hcu : IsUnit c := IsUnit.of_mul_eq_one (c ^ (N - 1)) (by
    rw [← pow_succ', Nat.sub_add_cancel hN, hc])
  set x : PowerSeries A := PowerSeries.C c + PowerSeries.X with hx
  have hc0 : PowerSeries.constantCoeff x = c := by simp [hx]
  obtain ⟨T, hT⟩ : PowerSeries.X ∣ 1 - x ^ N := by
    rw [PowerSeries.X_dvd_iff, map_sub, map_one, map_pow, hc0, hc, sub_self]
  have hT0 : PowerSeries.constantCoeff T = -((N : A) * c ^ (N - 1)) := by
    have h1 : PowerSeries.coeff 1 (1 - x ^ N) = PowerSeries.constantCoeff T := by
      rw [hT, ← zero_add 1, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff]
    have h2 : PowerSeries.coeff 1 (x ^ N) = (N : A) * c ^ (N - 1) := by
      have h3 := PowerSeries.coeff_derivative (x ^ N) 0
      rw [PowerSeries.derivative_pow] at h3
      have h4 : PowerSeries.derivative A x = 1 := by rw [hx]; simp
      rw [h4, mul_one, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow, hc0] at h3
      simpa using h3.symm
    rw [← h1, map_sub, h2, PowerSeries.coeff_one]
    simp
  have hTu : IsUnit T := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hT0]
    exact (hu.mul (hcu.pow _)).neg
  obtain ⟨t, ht⟩ := hTu
  refine ⟨↑t⁻¹, Units.isUnit _, ⟨1 - Polynomial.X ^ N, 1, ?_, ?_, ?_⟩, ?_⟩
  · simp [Polynomial.coeff_X_pow, show ¬ 0 = N by omega]
  · have := one_sub_mul_geom (R := O) hN
    simpa using this
  · rw [xpand_eq, RingHom.comp_apply, RingHom.comp_apply, map_sub, map_pow, xpandS_X, map_one, ← hx,
      hT, map_mul, HahnSeries.ofPowerSeries_X, ← ht, mul_mul_mul_comm, HahnSeries.single_mul_single,
      ← map_mul, Units.mul_inv]
    simp
  · have h5 : PowerSeries.constantCoeff T * PowerSeries.constantCoeff (↑t⁻¹ : PowerSeries A) = 1 := by
      rw [← map_mul, ← ht, Units.mul_inv, map_one]
    rw [hT0] at h5
    linear_combination -h5

lemma Rel.sum {ι : Type*} (s : Finset ι) {g : ι → PowerSeries O} {y : ι → A⸨X⸩}
    (h : ∀ i ∈ s, Rel ψ c (g i) (y i)) : Rel ψ c (∑ i ∈ s, g i) (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Rel.poly (ψ := ψ) (c := c) 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma Rel.C (b : O) : Rel ψ c (PowerSeries.C b) (HahnSeries.C (ψ b)) := by
  have := Rel.poly (ψ := ψ) (c := c) (Polynomial.C b)
  simpa [xpand] using this

end Pol

/-! ### Places with infinitely many roots of unity -/

/-- A base ring `O` with uniformiser `π`, a valued ring `V ⊇ O` as in `theoremA_general`, and an infinite
sequence of points `c i ∈ V`, roots of unity of odd order `N i`, with pairwise distinct reductions. -/
structure RootPlace (O V : Type*) [CommRing O] [CommRing V] [Algebra O V] where
  π : O
  hsep : ∀ x : O, (∀ n : ℕ, π ^ n ∣ x) → x = 0
  v : AddValuation V (WithTop ℝ)
  hv : ∀ x, 0 ≤ v x
  hunit : ∀ x, v x = 0 → IsUnit x
  hπ : v (algebraMap O V π) = 1
  hred : ∀ x : O, 0 < v (algebraMap O V x) → π ∣ x
  N : ℕ → ℕ
  c : ℕ → V
  hN : ∀ i, i + 3 ≤ N i
  hodd : ∀ i, Odd (N i)
  hc : ∀ i, c i ^ N i = 1
  hNu : ∀ i, IsUnit (N i : V)
  hcu : ∀ i j, ¬ N i ∣ j → IsUnit (1 - c i ^ j)
  hdist : ∀ i j, i ≠ j → v (c i - c j) = 0

lemma AddValuation.eq_zero_of_isUnit {V : Type*} [CommRing V] (v : AddValuation V (WithTop ℝ))
    (hv : ∀ x, 0 ≤ v x) {x : V} (h : IsUnit x) : v x = 0 := by
  obtain ⟨y, hy⟩ := h.exists_right_inv
  have h2 : v x + v y = 0 := by rw [← v.map_mul, hy, v.map_one]
  refine le_antisymm ?_ (hv x)
  rw [← h2]; exact le_add_of_nonneg_right (hv _)

section PropB
variable {O V : Type*} [CommRing O] [CommRing V] [Algebra O V]

lemma v_sum_ge (v : AddValuation V (WithTop ℝ)) (hv : ∀ x, 0 ≤ v x) {ι : Type*} (s : Finset ι)
    (x : ι → V) (μ : ℝ) (h : ∀ i ∈ s, (μ : WithTop ℝ) ≤ v (x i)) :
    (μ : WithTop ℝ) ≤ v (∑ i ∈ s, x i) :=
  (lvl v hv μ).sum_mem h

/-- **Proposition 3.1.**  `f = ∑ λ^k r_k` with `λ = u π^e`, `u` a unit, `e ≥ 1`, in the sense that
`f ≡ ∑_{k<L} λ^k r_k` modulo `λ^L`.  At the point `c i`: `r_k` is regular for `k < k₁`, has a pole of
order at most `D` for `k₁ ≤ k < k₂`, and one of the polar coefficients of `r_{k₁}` is a unit. -/
theorem propB [IsDomain O] [CharZero O] (B : RootPlace O V)
    (l u : O) (e : ℕ) (hu : IsUnit u) (he : 1 ≤ e) (hl : l = u * B.π ^ e)
    (r : ℕ → PowerSeries O) (f : PowerSeries O)
    (hf : ∀ L, PowerSeries.C (l ^ L) ∣ f - ∑ k ∈ Finset.range L, PowerSeries.C (l ^ k) * r k)
    (D : ℕ) (k₁ k₂ : ℕ → ℕ) (h12 : ∀ i, k₁ i < k₂ i)
    (hk₁ : Tendsto k₁ atTop atTop) (hk₂ : Tendsto (fun i => k₂ i - k₁ i) atTop atTop)
    (ha : ∀ i, ∀ k < k₁ i, ∃ g, Pol (algebraMap O V) (B.c i) 0 (r k) g)
    (hb : ∀ i k, k₁ i ≤ k → k < k₂ i → ∃ g, Pol (algebraMap O V) (B.c i) D (r k) g ∧
      (k = k₁ i → ∃ j < D, IsUnit (PowerSeries.coeff j g))) :
    Hypertranscendental f := by
  classical
  obtain ⟨π, hsep, v, hv, hunit, hπ, hred, N, c, hN, hodd, hc, hNu, hcu, hdist⟩ := B
  simp only at hl ha hb
  have hvl : ∀ k : ℕ, v (algebraMap O V (l ^ k)) = ((e * k : ℕ) : ℝ) := by
    intro k
    rw [hl, mul_pow, ← pow_mul, map_mul, v.map_mul, v_natPow π v hπ,
      AddValuation.eq_zero_of_isUnit v hv ((hu.pow k).map _), zero_add]
  have H : ∀ i k, ∃ y : V⸨X⸩, k < k₂ i → Rel (algebraMap O V) (c i) (r k) y ∧
      (k < k₁ i → ∀ j : ℕ, 1 ≤ j → y.coeff (-(j : ℤ)) = 0) ∧
      (∀ j : ℕ, D < j → y.coeff (-(j : ℤ)) = 0) ∧
      (k = k₁ i → ∃ j : ℕ, 1 ≤ j ∧ IsUnit (y.coeff (-(j : ℤ)))) := by
    intro i k
    rcases lt_or_ge k (k₁ i) with h | h
    · obtain ⟨g, hg⟩ := ha i k h
      refine ⟨_, fun _ => ⟨hg, fun _ j hj => ?_, fun j hj => ?_, fun h' => by omega⟩⟩ <;>
      · rw [Pol.coeff, if_neg (by omega)]
    · by_cases h2 : k < k₂ i
      · obtain ⟨g, hg, hg2⟩ := hb i k h h2
        refine ⟨_, fun _ => ⟨hg, fun h' => by omega, fun j hj => ?_, fun h' => ?_⟩⟩
        · rw [Pol.coeff, if_neg (by omega)]
        · obtain ⟨j, hj, hju⟩ := hg2 h'
          refine ⟨D - j, by omega, ?_⟩
          rwa [Pol.coeff, if_pos (by omega), show D - (D - j) = j by omega]
      · exact ⟨0, fun h' => absurd h' h2⟩
  choose y hy using H
  set Y : ℕ → V⸨X⸩ := fun i => ∑ k ∈ Finset.range (k₂ i),
    HahnSeries.C (algebraMap O V (l ^ k)) * y i k with hYdef
  have hYc : ∀ i (n : ℤ), (Y i).coeff n = ∑ k ∈ Finset.range (k₂ i),
      algebraMap O V (l ^ k) * (y i k).coeff n := by
    intro i n
    rw [hYdef]
    rw [show ∀ F : ℕ → V⸨X⸩, (∑ j ∈ Finset.range (k₂ i), F j).coeff n =
      ∑ j ∈ Finset.range (k₂ i), (F j).coeff n from
        fun F => map_sum (HahnSeries.coeff.addMonoidHom _) F _]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  have hYrel : ∀ i, Rel (algebraMap O V) (c i)
      (∑ k ∈ Finset.range (k₂ i), PowerSeries.C (l ^ k) * r k) (Y i) := fun i =>
    Rel.sum _ fun k hk => (Rel.C _).mul (hy i k (Finset.mem_range.1 hk)).1
  -- polar coefficients have valuation at least `e k₁`
  have hge : ∀ i, ∀ j : ℕ, 1 ≤ j → (((e * k₁ i : ℕ) : ℝ) : WithTop ℝ) ≤ v ((Y i).coeff (-(j : ℤ))) := by
    intro i j hj
    rw [hYc]
    refine v_sum_ge v hv _ _ _ fun k hk => ?_
    rcases lt_or_ge k (k₁ i) with h | h
    · rw [(hy i k (Finset.mem_range.1 hk)).2.1 h j hj, mul_zero, v.map_zero]; exact le_top
    · rw [v.map_mul, hvl]
      refine le_trans ?_ (le_add_of_nonneg_right (hv _))
      exact_mod_cast Nat.mul_le_mul_left e h
  refine theoremA'_general π hsep v hv hunit hπ hred f c hdist (fun i => (Y i).coeff) D
    (fun i => ((e * k₂ i : ℕ) : ℝ)) (fun i => ((e * k₁ i : ℕ) : ℝ)) ?_ ?_ hge ?_ ?_ ?_
  · intro i
    obtain ⟨d, n, hd, h1, h2⟩ := hYrel i
    refine ExpandsMod.of_exact (k := e * k₂ i) (min_le_left _ _) n d (Y i) hd ?_ h2
    rw [← h1, ← mul_sub]
    refine Dvd.dvd.mul_left (dvd_trans (map_dvd PowerSeries.C ?_) (hf (k₂ i))) _
    rw [hl, mul_pow, ← pow_mul]
    exact dvd_mul_left _ _
  · intro i j hj
    beta_reduce
    rw [hYc, Finset.sum_eq_zero, v.map_zero]
    · exact le_top
    · intro k hk
      rw [(hy i k (Finset.mem_range.1 hk)).2.2.1 j hj, mul_zero]
  · intro i
    obtain ⟨j, hj, hju⟩ := (hy i (k₁ i) (h12 i)).2.2.2 rfl
    refine ⟨j, hj, le_antisymm ?_ (hge i j hj)⟩
    by_contra hcon
    push Not at hcon
    rw [hYc, ← Finset.add_sum_erase _ _ (Finset.mem_range.2 (h12 i))] at hcon
    have h3 : (((e * k₁ i : ℕ) : ℝ) : WithTop ℝ) < v (∑ k ∈ (Finset.range (k₂ i)).erase (k₁ i),
        algebraMap O V (l ^ k) * (y i k).coeff (-(j : ℤ))) := by
      refine lt_of_lt_of_le ?_ (v_sum_ge v hv _ _ ((e * (k₁ i + 1) : ℕ) : ℝ) fun k hk => ?_)
      · exact_mod_cast Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) he
      · obtain ⟨h4, h5⟩ := Finset.mem_erase.1 hk
        rcases lt_or_ge k (k₁ i) with h | h
        · rw [(hy i k (Finset.mem_range.1 h5)).2.1 h j hj, mul_zero, v.map_zero]; exact le_top
        · rw [v.map_mul, hvl]
          refine le_trans ?_ (le_add_of_nonneg_right (hv _))
          exact_mod_cast Nat.mul_le_mul_left e (by omega : k₁ i + 1 ≤ k)
    have h6 := v.map_lt_add hcon (show _ < v (-_) by rw [v.map_neg]; exact h3)
    rw [add_neg_cancel_right, v.map_mul, hvl, AddValuation.eq_zero_of_isUnit v hv hju, add_zero] at h6
    exact lt_irrefl _ h6
  · intro i
    beta_reduce
    exact_mod_cast Nat.mul_lt_mul_of_pos_left (h12 i) he
  · have h7 : Tendsto (fun i => min (k₂ i - k₁ i) (k₁ i)) atTop atTop :=
      tendsto_atTop.2 fun b => by
        filter_upwards [tendsto_atTop.1 hk₁ b, tendsto_atTop.1 hk₂ b] with i h1 h2
        exact le_min h2 h1
    refine tendsto_atTop_mono (fun i => ?_) (tendsto_natCast_atTop_atTop.comp h7)
    have h8 := h12 i
    have h9 : min (k₂ i - k₁ i) (k₁ i) ≤ e * min (k₂ i - k₁ i) (k₁ i) := Nat.le_mul_of_pos_left _ he
    have h10 : e * k₁ i + e * min (k₂ i - k₁ i) (k₁ i) ≤ e * k₂ i := by
      rw [← mul_add]; exact Nat.mul_le_mul_left e (by omega)
    have h11 : e * k₁ i + e * min (k₂ i - k₁ i) (k₁ i) ≤ 2 * (e * k₁ i) := by
      rw [two_mul]; exact Nat.add_le_add_left (Nat.mul_le_mul_left e (by omega)) _
    have h9' : ((min (k₂ i - k₁ i) (k₁ i) : ℕ) : ℝ) ≤ ((e * min (k₂ i - k₁ i) (k₁ i) : ℕ) : ℝ) := by
      exact_mod_cast h9
    have h10' : ((e * k₁ i : ℕ) : ℝ) + ((e * min (k₂ i - k₁ i) (k₁ i) : ℕ) : ℝ) ≤ ((e * k₂ i : ℕ) : ℝ) := by
      exact_mod_cast h10
    have h11' : ((e * k₁ i : ℕ) : ℝ) + ((e * min (k₂ i - k₁ i) (k₁ i) : ℕ) : ℝ) ≤
        2 * ((e * k₁ i : ℕ) : ℝ) := by
      exact_mod_cast h11
    simp only [Function.comp_apply]
    rw [le_sub_iff_add_le]
    refine le_min ?_ ?_ <;> linarith

end PropB

end

end HT

#print axioms HT.propB
