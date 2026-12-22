import HTTransfer
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Algebra.CharP.Quotient
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Complex.Basic

/-!
# A concrete instance: the Lambert series `∑_{k≥1} a^k q^k / (1 - q^k)`, `a ∈ ℤ`, `a ≠ 0, ±1`

This is Corollary C2 of the report for integers `a`.  It is deduced from `theoremA` itself, with
`O = V = W(𝔽̄_p)` (a discrete valuation ring of characteristic zero), `p` a prime factor of `a`, and the
Teichmüller lifts of primitive `N`-th roots of unity, `N ≡ 1 mod p`, as points.  It therefore also shows that
the hypotheses of `theoremA` are satisfiable.
-/

namespace HT

open Polynomial LaurentSeries Filter

noncomputable section

/-! ### The series over an arbitrary ring -/

/-- `∑_{n≥1} (∑_{d ∣ n} a^d) q^n = ∑_{k≥1} a^k q^k/(1-q^k)`. -/
def lambert {R : Type*} [CommRing R] (a : R) : PowerSeries R :=
  PowerSeries.mk fun n => ∑ d ∈ n.divisors, a ^ d

/-- `q^j/(1-q^j) = ∑_{t≥1} q^{jt}`. -/
def geomS (R : Type*) [CommRing R] (j : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n => if j ∈ n.divisors then 1 else 0

lemma one_sub_mul_geomS {R : Type*} [CommRing R] {j : ℕ} (hj : 1 ≤ j) :
    (1 - PowerSeries.X ^ j) * geomS R j = PowerSeries.X ^ j := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow, geomS,
    PowerSeries.coeff_mk]
  simp only [PowerSeries.coeff_mk, Nat.mem_divisors]
  by_cases h1 : j ≤ n
  · rw [if_pos h1]
    by_cases h2 : n = j
    · subst h2
      simp [show n ≠ 0 by omega]
    · have h3 : j ∣ n - j ↔ j ∣ n := by
        constructor
        · intro h
          have := (Nat.dvd_add_right h).2 (dvd_refl j)
          rwa [Nat.sub_add_cancel h1] at this
        · exact fun h => Nat.dvd_sub h (dvd_refl j)
      rw [if_neg h2]
      simp only [h3, show n - j ≠ 0 by omega, show n ≠ 0 by omega, ne_eq, not_false_eq_true,
        and_true, sub_self]
  · rw [if_neg h1, sub_zero, if_neg (show ¬ n = j by omega), if_neg]
    rintro ⟨h2, h3⟩
    exact h1 (Nat.le_of_dvd (by omega) h2)

/-- The common denominator `∏_{0<j<L} (1 - q^j)`. -/
def den (R : Type*) [CommRing R] (L : ℕ) : R[X] := ∏ j ∈ Finset.Ico 1 L, (1 - Polynomial.X ^ j)

/-- The numerator of `∑_{0<j<L} a^j q^j/(1-q^j)`. -/
def num {R : Type*} [CommRing R] (a : R) (L : ℕ) : R[X] :=
  ∑ j ∈ Finset.Ico 1 L, Polynomial.C (a ^ j) *
    (Polynomial.X ^ j * ∏ i ∈ (Finset.Ico 1 L).erase j, (1 - Polynomial.X ^ i))

lemma den_coeff_zero {R : Type*} [CommRing R] (L : ℕ) : (den R L).coeff 0 = 1 := by
  rw [den, Polynomial.coeff_zero_prod]
  refine Finset.prod_eq_one fun j hj => ?_
  have : j ≠ 0 := by have := (Finset.mem_Ico.1 hj).1; omega
  simp [Polynomial.coeff_X_pow, this.symm]

/-- Any solution of `(1 - x^j) w_j = x^j` gives the value of `num/den` at `x`. -/
lemma den_mul_sum {R E : Type*} [CommRing R] [CommRing E] (φ : R[X] →+* E) (a : R) (L : ℕ)
    (w : ℕ → E) (hw : ∀ j ∈ Finset.Ico 1 L, φ (1 - Polynomial.X ^ j) * w j = φ (Polynomial.X ^ j)) :
    φ (den R L) * ∑ j ∈ Finset.Ico 1 L, φ (Polynomial.C (a ^ j)) * w j = φ (num a L) := by
  rw [Finset.mul_sum, num, map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [den, ← Finset.mul_prod_erase _ _ hj, φ.map_mul, φ.map_mul, φ.map_mul, ← hw j hj]
  ring

lemma lambert_congr {R : Type*} [CommRing R] (a : R) (L : ℕ) :
    PowerSeries.C (a ^ L) ∣
      ((den R L : R[X]) : PowerSeries R) * lambert a - ((num a L : R[X]) : PowerSeries R) := by
  have h1 := den_mul_sum (Polynomial.coeToPowerSeries.ringHom (R := R)) a L (geomS R) (by
    intro j hj
    have := one_sub_mul_geomS (R := R) (Finset.mem_Ico.1 hj).1
    simpa using this)
  simp only [Polynomial.coeToPowerSeries.ringHom_apply] at h1
  rw [← h1, ← mul_sub]
  refine Dvd.dvd.mul_left ?_ _
  refine ⟨PowerSeries.mk fun n => ∑ d ∈ n.divisors with L ≤ d, a ^ (d - L), ?_⟩
  ext n
  rw [map_sub, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, lambert, PowerSeries.coeff_mk,
    Finset.mul_sum]
  have h2 : ∑ j ∈ Finset.Ico 1 L, PowerSeries.coeff n
      (((Polynomial.C (a ^ j) : R[X]) : PowerSeries R) * geomS R j) =
      ∑ d ∈ n.divisors with ¬ L ≤ d, a ^ d := by
    have h3 : ∀ j, PowerSeries.coeff n
        (((Polynomial.C (a ^ j) : R[X]) : PowerSeries R) * geomS R j) =
        if j ∈ n.divisors then a ^ j else 0 := by
      intro j
      rw [Polynomial.coe_C, PowerSeries.coeff_C_mul, geomS, PowerSeries.coeff_mk]
      split_ifs <;> simp
    simp only [h3]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h', by omega⟩
    · rintro ⟨h, h'⟩; exact ⟨⟨Nat.pos_of_mem_divisors h, by omega⟩, h⟩
  rw [h2, ← Finset.sum_filter_add_sum_filter_not n.divisors (fun d => L ≤ d) (fun d => a ^ d),
    add_sub_cancel_right]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← pow_add, Nat.add_sub_cancel' (Finset.mem_filter.1 hd).2]

/-! ### The expansion at a root of unity -/

/-- Over a ring `W` with `ζ^N = 1`, `N` and all `1 - ζ^j` (`0<j<2N`, `j ≠ N`) invertible, the truncated
Lambert series has an expansion at `ζ` with a simple pole, of residue `a^N` times a unit. -/
lemma exists_expansion {W : Type*} [CommRing W] (a ζ : W) (N : ℕ) (hN : 1 ≤ N) (hζ : ζ ^ N = 1)
    (hNu : IsUnit (N : W)) (hu : ∀ j, 1 ≤ j → j < 2 * N → j ≠ N → IsUnit (1 - ζ ^ j)) :
    ∃ Y : W⸨X⸩, xpand (RingHom.id W) ζ (den W (2 * N)) * Y =
        xpand (RingHom.id W) ζ (num a (2 * N)) ∧
      (∃ u : W, IsUnit u ∧ Y.coeff (-1) = a ^ N * u) ∧ ∀ j : ℕ, 1 < j → Y.coeff (-(j : ℤ)) = 0 := by
  classical
  have hζu : IsUnit ζ := IsUnit.of_mul_eq_one (ζ ^ (N - 1)) (by
    rw [← pow_succ', Nat.sub_add_cancel hN, hζ])
  set x : PowerSeries W := xpandS (RingHom.id W) ζ Polynomial.X with hx
  have hxe : x = PowerSeries.C ζ + PowerSeries.X := by simp [hx, xpandS, xpandP]
  have hpoly : ∀ p : W[X], xpand (RingHom.id W) ζ p =
      HahnSeries.ofPowerSeries ℤ W (xpandS (RingHom.id W) ζ p) := by
    intro p; rw [xpand_eq]; rfl
  have hc0 : PowerSeries.constantCoeff x = ζ := by simp [hxe]
  -- the regular terms
  have hreg : ∀ j, 1 ≤ j → j < 2 * N → j ≠ N → ∃ g : PowerSeries W, (1 - x ^ j) * g = x ^ j := by
    intro j h1 h2 h3
    have : IsUnit (1 - x ^ j) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, map_pow, hc0]
      exact hu j h1 h2 h3
    obtain ⟨t, ht⟩ := this
    exact ⟨↑t⁻¹ * x ^ j, by rw [← ht, ← mul_assoc, Units.mul_inv, one_mul]⟩
  choose! g hg using hreg
  -- the polar term
  obtain ⟨T, hT⟩ : PowerSeries.X ∣ 1 - x ^ N := by
    rw [PowerSeries.X_dvd_iff, map_sub, map_one, map_pow, hc0, hζ, sub_self]
  have hT0 : PowerSeries.constantCoeff T = -((N : W) * ζ ^ (N - 1)) := by
    have h1 : PowerSeries.coeff 1 (1 - x ^ N) = PowerSeries.constantCoeff T := by
      rw [hT, ← zero_add 1, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff]
    have h2 : PowerSeries.coeff 1 (x ^ N) = (N : W) * ζ ^ (N - 1) := by
      have h3 := PowerSeries.coeff_derivative (x ^ N) 0
      rw [PowerSeries.derivative_pow] at h3
      have h4 : PowerSeries.derivative W x = 1 := by rw [hxe]; simp
      rw [h4, mul_one, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow, hc0] at h3
      simpa using h3.symm
    rw [← h1, map_sub, h2, PowerSeries.coeff_one]
    simp
  have hTu : IsUnit T := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hT0]
    exact (hNu.mul (hζu.pow _)).neg
  obtain ⟨t, ht⟩ := hTu
  set P₀ : PowerSeries W := ↑t⁻¹ * x ^ N with hP₀
  set w : ℕ → W⸨X⸩ := fun j => if j = N then HahnSeries.single (-1) 1 * HahnSeries.ofPowerSeries ℤ W P₀
    else HahnSeries.ofPowerSeries ℤ W (g j) with hw
  have hxp : ∀ j, xpandS (RingHom.id W) ζ (1 - Polynomial.X ^ j) = 1 - x ^ j := by
    intro j; rw [map_sub, map_one, map_pow]
  have hcoeff : ∀ i : ℤ, i < 0 →
      (∑ j ∈ Finset.Ico 1 (2 * N), xpand (RingHom.id W) ζ (Polynomial.C (a ^ j)) * w j).coeff i =
        a ^ N * (HahnSeries.ofPowerSeries ℤ W P₀).coeff (i + 1) := by
    intro i hi
    rw [show ∀ F : ℕ → W⸨X⸩, (∑ j ∈ Finset.Ico 1 (2 * N), F j).coeff i =
      ∑ j ∈ Finset.Ico 1 (2 * N), (F j).coeff i from
        fun F => map_sum (HahnSeries.coeff.addMonoidHom _) F _]
    have hC : ∀ j, xpand (RingHom.id W) ζ (Polynomial.C (a ^ j)) = HahnSeries.C (a ^ j) := by
      intro j
      generalize a ^ j = b
      simp [xpand]
    rw [Finset.sum_eq_single_of_mem N (Finset.mem_Ico.2 ⟨hN, by omega⟩)]
    · rw [hC, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
      have hwN : w N = HahnSeries.single (-1) 1 * HahnSeries.ofPowerSeries ℤ W P₀ := if_pos rfl
      rw [hwN, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add]
    · intro j _ hj
      rw [hC, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
      simp only [hw]
      rw [if_neg hj, PowerSeries.coeff_coe, if_pos hi, mul_zero]
  refine ⟨∑ j ∈ Finset.Ico 1 (2 * N), xpand (RingHom.id W) ζ (Polynomial.C (a ^ j)) * w j,
    den_mul_sum _ a _ w ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hj
    rw [hpoly, hpoly, hxp, map_pow (xpandS (RingHom.id W) ζ), ← hx]
    simp only [hw]
    split_ifs with h
    · subst h
      rw [hT, map_mul, HahnSeries.ofPowerSeries_X]
      have h3 : T * P₀ = x ^ j := by
        rw [hP₀, ← ht, ← mul_assoc, Units.mul_inv, one_mul]
      calc _ = (HahnSeries.single 1 1 * HahnSeries.single (-1) 1) *
            (HahnSeries.ofPowerSeries ℤ W T * HahnSeries.ofPowerSeries ℤ W P₀) := by ring
        _ = _ := by
            rw [← map_mul, h3, HahnSeries.single_mul_single]
            simp
    · rw [← map_mul, hg j h1 h2 h]
  · refine ⟨PowerSeries.constantCoeff P₀, ?_, ?_⟩
    · rw [hP₀, map_mul, map_pow, hc0, hζ, mul_one]
      exact (Units.isUnit t⁻¹).map _
    · rw [hcoeff (-1) (by omega), neg_add_cancel]
      congr 1
      have := LaurentSeries.coeff_coe_powerSeries P₀ 0
      rw [Nat.cast_zero] at this
      rw [this, PowerSeries.coeff_zero_eq_constantCoeff]
  · intro j hj
    rw [hcoeff _ (by omega), PowerSeries.coeff_coe, if_pos (by omega), mul_zero]

/-! ### Discrete valuation rings with their valuation in `ℝ ∪ {∞}` -/

section DVR

variable {W : Type*} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]

/-- The normalised valuation of a discrete valuation ring, with values in `ℝ ∪ {∞}`. -/
def realVal (W : Type*) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] :
    AddValuation W (WithTop ℝ) :=
  (IsDiscreteValuationRing.addVal W).map
    (AddMonoidHom.withTopMap (Nat.castAddMonoidHom ℝ)) rfl
    (by
      have h : Monotone (Nat.castAddMonoidHom ℝ : ℕ → ℝ) := Nat.mono_cast
      exact h.withTop_map)

lemma realVal_unit_mul_pow {ϖ : W} (hϖ : Irreducible ϖ) (u : W) (hu : IsUnit u) (n : ℕ) :
    realVal W (u * ϖ ^ n) = ((n : ℝ) : WithTop ℝ) := by
  obtain ⟨u, rfl⟩ := hu
  have h := IsDiscreteValuationRing.addVal_def' u hϖ n
  change (AddMonoidHom.withTopMap (Nat.castAddMonoidHom ℝ))
    (IsDiscreteValuationRing.addVal W (↑u * ϖ ^ n)) = _
  rw [h]; rfl

lemma realVal_nonneg (x : W) : 0 ≤ realVal W x := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible W
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx hϖ
    rw [realVal_unit_mul_pow hϖ _ u.isUnit]
    exact_mod_cast Nat.cast_nonneg (α := ℝ) n

lemma realVal_isUnit (x : W) (h : realVal W x = 0) : IsUnit x := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible W
  rcases eq_or_ne x 0 with rfl | hx
  · rw [AddValuation.map_zero] at h; exact absurd h (by simp)
  · obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx hϖ
    rw [realVal_unit_mul_pow hϖ _ u.isUnit] at h
    have : n = 0 := by exact_mod_cast h
    subst this
    simp

lemma realVal_of_isUnit (x : W) (h : IsUnit x) : realVal W x = 0 := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible W
  have := realVal_unit_mul_pow hϖ x h 0
  simpa using this

end DVR

/-! ### Witt vectors -/

section Witt

variable (p : ℕ) [hp : Fact p.Prime] (k : Type*) [Field k] [CharP k p]

local notation "𝕎" => WittVector p k

lemma witt_isUnit_natCast [PerfectRing k p] {n : ℕ} (hn : ¬ p ∣ n) : IsUnit ((n : ℕ) : 𝕎) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  have h : (WittVector.constantCoeff (n : 𝕎) : k) = n := map_natCast _ n
  change (WittVector.constantCoeff (n : 𝕎) : k) ≠ 0
  rw [h, Ne, CharP.cast_eq_zero_iff k p]
  exact hn

lemma witt_charZero [PerfectRing k p] : CharZero 𝕎 := by
  refine charZero_of_inj_zero fun n hn => ?_
  by_contra h0
  rw [← Nat.ordProj_mul_ordCompl_eq_self n p, Nat.cast_mul, Nat.cast_pow] at hn
  rcases mul_eq_zero.1 hn with h | h
  · exact pow_ne_zero _ (WittVector.irreducible p (k := k)).ne_zero h
  · exact (witt_isUnit_natCast p k (Nat.not_dvd_ordCompl hp.out h0)).ne_zero h

/-- The Lambert series with integer parameter divisible by `p` over `W(k)`, `k` algebraically closed
of characteristic `p`.  Every hypothesis of `theoremA` is checked here. -/
theorem lambert_witt [IsAlgClosed k] (a : ℤ) (ha0 : a ≠ 0) (hpa : (p : ℤ) ∣ a) :
    Hypertranscendental (lambert (a : 𝕎)) := by
  classical
  have := witt_charZero p k
  have hirr : Irreducible (p : 𝕎) := WittVector.irreducible p
  have hchar : CharP (𝕎 ⧸ Ideal.span {(p : 𝕎)}) p := CharP.quotient 𝕎 p hirr.not_isUnit
  have hp1 := hp.out.one_lt
  -- `a = u p^e` with `u` a unit and `e ≥ 1`
  obtain ⟨e, u, hau⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    (Int.cast_ne_zero.2 ha0 : (a : 𝕎) ≠ 0) hirr
  have he : 1 ≤ e := by
    by_contra h
    have h0 : e = 0 := by omega
    rw [h0, pow_zero, mul_one] at hau
    apply hirr.not_isUnit
    obtain ⟨b, hb⟩ := hpa
    have : (p : 𝕎) ∣ (a : 𝕎) := ⟨(b : 𝕎), by rw [hb]; push_cast; rfl⟩
    exact isUnit_of_dvd_unit this (hau ▸ u.isUnit)
  -- the points
  let N : ℕ → ℕ := fun i => p * (i + 1) + 1
  have hN1 : ∀ i, 1 ≤ N i := fun i => by simp [N]
  have hNi : ∀ i, i ≤ N i := fun i => by
    simp only [N]; nlinarith
  have hNp : ∀ i, ¬ p ∣ N i := fun i h => by
    have := (Nat.dvd_add_right (dvd_mul_right p (i + 1))).1 h
    exact hp.out.one_lt.ne' (Nat.dvd_one.1 this)
  have hNinj : ∀ i j, N i = N j → i = j := fun i j h => by
    simp only [N] at h
    have := Nat.eq_of_mul_eq_mul_left hp.out.pos (Nat.add_right_cancel h)
    omega
  have hroot : ∀ i, ∃ ξ : k, IsPrimitiveRoot ξ (N i) := fun i => by
    have : NeZero ((N i : ℕ) : k) := ⟨by rw [Ne, CharP.cast_eq_zero_iff k p]; exact hNp i⟩
    exact HasEnoughRootsOfUnity.exists_primitiveRoot k (N i)
  choose ξ hξ using hroot
  let c : ℕ → 𝕎 := fun i => WittVector.teichmuller p (ξ i)
  have hc0 : ∀ i, WittVector.constantCoeff (c i) = ξ i := fun i =>
    WittVector.teichmuller_coeff_zero p (ξ i)
  have hcN : ∀ i, c i ^ N i = 1 := fun i => by
    change WittVector.teichmuller p (ξ i) ^ N i = 1
    rw [← map_pow, (hξ i).pow_eq_one, map_one]
  have hunit1 : ∀ i j, 1 ≤ j → j < 2 * N i → j ≠ N i → IsUnit (1 - c i ^ j) := by
    intro i j h1 h2 h3
    apply WittVector.isUnit_of_coeff_zero_ne_zero
    change WittVector.constantCoeff (1 - c i ^ j) ≠ 0
    rw [map_sub, map_one, map_pow, hc0, sub_ne_zero]
    intro h
    obtain ⟨t, ht⟩ := (hξ i).dvd_of_pow_eq_one j h.symm
    have h4 : t = 1 := by
      have h5 : t < 2 := by
        by_contra h6
        have : N i * 2 ≤ N i * t := Nat.mul_le_mul_left _ (by omega)
        omega
      have h7 : t ≠ 0 := by rintro rfl; omega
      omega
    rw [h4, mul_one] at ht
    exact h3 ht
  have hexist := fun i => exists_expansion (a : 𝕎) (c i) (N i) (hN1 i) (hcN i)
    (witt_isUnit_natCast p k (hNp i)) (hunit1 i)
  choose Y hY hres hhigh using hexist
  have hvres : ∀ i, realVal 𝕎 ((Y i).coeff (-1)) = (((e * N i : ℕ) : ℝ) : WithTop ℝ) := by
    intro i
    obtain ⟨w, hw, hYw⟩ := hres i
    rw [hYw, hau, mul_pow, ← pow_mul, show (↑u ^ N i * (p : 𝕎) ^ (e * N i)) * w =
      (↑u ^ N i * w) * (p : 𝕎) ^ (e * N i) by ring]
    exact realVal_unit_mul_pow hirr _ ((u.isUnit.pow _).mul hw) _
  refine theoremA (O := 𝕎) (V := 𝕎) (p : 𝕎) hirr p (realVal 𝕎) realVal_nonneg realVal_isUnit
    ?_ (lambert (a : 𝕎)) c ?_ (fun i => (Y i).coeff) (fun _ => 1)
    (fun i => ((e * N i : ℕ) : ℝ)) (fun i => ((2 * (e * N i) : ℕ) : ℝ)) (fun i => ((e * N i : ℕ) : ℝ))
    ?_ (fun _ => le_rfl) ?_ ?_ ?_ ?_
  · have := realVal_unit_mul_pow hirr 1 isUnit_one 1
    simpa using this
  · -- distinct reductions
    intro i j hij
    apply realVal_of_isUnit
    apply WittVector.isUnit_of_coeff_zero_ne_zero
    change WittVector.constantCoeff (c i - c j) ≠ 0
    rw [map_sub, hc0, hc0, sub_ne_zero]
    intro h
    apply hij
    apply hNinj
    rw [(hξ i).eq_orderOf, (hξ j).eq_orderOf, h]
  · -- expansions
    intro i
    refine ExpandsMod.of_exact (k := 2 * (e * N i)) (min_le_left _ _) (num (a : 𝕎) (2 * N i))
      (den 𝕎 (2 * N i)) (Y i) (by rw [den_coeff_zero]; exact isUnit_one) ?_ (hY i)
    refine dvd_trans (map_dvd PowerSeries.C ?_) (lambert_congr (a : 𝕎) (2 * N i))
    rw [hau, mul_pow, ← pow_mul, show e * (2 * N i) = 2 * (e * N i) by ring]
    exact dvd_mul_left _ _
  · intro i
    have := hvres i
    simpa using this
  · intro i j hj
    beta_reduce
    rw [hhigh i j hj, AddValuation.map_zero]
    exact le_top
  · intro i j hj
    rcases eq_or_lt_of_le hj with rfl | h
    · have := hvres i
      rw [Nat.cast_one, this]
    · beta_reduce
      rw [hhigh i j h, AddValuation.map_zero]
      exact le_top
  · -- `min(M, 2n) - κ - ℓ(1) = e N - const`
    refine tendsto_atTop_mono (f := fun i : ℕ => (i : ℝ) - ell (realVal 𝕎) p 1) ?_ ?_
    · intro i
      have h1 : (i : ℝ) ≤ ((e * N i : ℕ) : ℝ) := by
        exact_mod_cast (hNi i).trans (Nat.le_mul_of_pos_left _ he)
      have h2 : min (((2 * (e * N i) : ℕ) : ℝ)) (2 * ((e * N i : ℕ) : ℝ)) =
          2 * ((e * N i : ℕ) : ℝ) := by
        rw [min_eq_right]; push_cast; exact le_rfl
      simp only [h2]
      linarith
    · exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

end Witt

/-! ### Conclusion over `ℂ` -/

lemma map_lambert {R S : Type*} [CommRing R] [CommRing S] (i : R →+* S) (a : R) :
    PowerSeries.map i (lambert a) = lambert (i a) := by
  ext n
  simp [lambert, PowerSeries.coeff_map]

/-- **Instance.**  For every integer `a ≠ 0, 1, -1` and every field `L` of characteristic `0`, the series
`∑_{n≥1} (∑_{d∣n} a^d) q^n = ∑_{k≥1} a^k q^k/(1-q^k)` satisfies no algebraic differential equation
over `L(q)`. -/
theorem lambert_hypertranscendental (L : Type*) [Field L] [CharZero L] (a : ℤ) (h0 : a ≠ 0)
    (h1 : a ≠ 1) (h2 : a ≠ -1) : Hypertranscendental (lambert (a : L)) := by
  obtain ⟨p, hp, hpa⟩ : ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ a := by
    obtain ⟨p, hp, hpa⟩ := Nat.exists_prime_and_dvd (n := a.natAbs) (by omega)
    exact ⟨p, hp, Int.natCast_dvd.2 hpa⟩
  have : Fact p.Prime := ⟨hp⟩
  have h := lambert_witt p (AlgebraicClosure (ZMod p)) a h0 hpa
  have := witt_charZero p (AlgebraicClosure (ZMod p))
  let W := WittVector p (AlgebraicClosure (ZMod p))
  have : CharZero (FractionRing W) := charZero_of_injective_algebraMap
    (IsFractionRing.injective W (FractionRing W))
  have h3 := Hypertranscendental.transfer (O := W) (K := FractionRing W) (F := ℚ) (L := L)
    (f := lambert (a : W)) (f₀ := lambert (a : ℚ))
    (by rw [map_lambert, map_lambert, map_intCast, map_intCast]) h
  rwa [map_lambert, map_intCast] at h3

/-- The case `a = 2` over `ℂ`, written out. -/
theorem lambert_two_complex :
    Hypertranscendental (PowerSeries.mk fun n => ∑ d ∈ n.divisors, (2 : ℂ) ^ d) := by
  have := lambert_hypertranscendental ℂ 2 (by norm_num) (by norm_num) (by norm_num)
  simpa [lambert] using this

end

end HT

#print axioms HT.lambert_witt
#print axioms HT.lambert_hypertranscendental
#print axioms HT.lambert_two_complex
