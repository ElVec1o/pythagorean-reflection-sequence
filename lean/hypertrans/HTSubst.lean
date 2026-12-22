import HTPairs
import Mathlib.RingTheory.PowerSeries.Expand

/-!
# The substitution `q ↦ q^k` and expansions at `c`, `c^k`

`Rel.expand`: Lemma S of the report.  If `g` has at `c^k` the expansion `u(s) + p s⁻¹ v(s)`, then `g(q^k)` has at `c`
the expansion `u(t) + p s⁻¹ w(s) v(t)`, `t = (c+s)^k - c^k`, `w = s/t`, when `k` and `c` are units.
-/

namespace HT

open Polynomial LaurentSeries

noncomputable section

section Subst
variable {O A : Type*} [CommRing O] [CommRing A]

lemma coe_expand {k : ℕ} (hk : k ≠ 0) (p : O[X]) :
    ((Polynomial.expand O k p : O[X]) : PowerSeries O) = PowerSeries.expand k hk (p : PowerSeries O) := by
  ext n
  rw [Polynomial.coeff_coe, Polynomial.coeff_expand (Nat.pos_of_ne_zero hk), PowerSeries.coeff_expand,
    Polynomial.coeff_coe]

theorem Rel.expand {ψ : O →+* A} {c : A} {k : ℕ} (hk : k ≠ 0) (hku : IsUnit (k : A)) (hc : IsUnit c) :
    ∃ (φ : PowerSeries A →+* PowerSeries A) (w : PowerSeries A),
      (∀ f, PowerSeries.constantCoeff (φ f) = PowerSeries.constantCoeff f) ∧
      (k : A) * c ^ (k - 1) * PowerSeries.constantCoeff w = 1 ∧
      ∀ (g : PowerSeries O) (u v : PowerSeries A) (p : A),
        Rel ψ (c ^ k) g (HahnSeries.ofPowerSeries ℤ A u +
          HahnSeries.single (-1) p * HahnSeries.ofPowerSeries ℤ A v) →
        Rel ψ c (PowerSeries.expand k hk g) (HahnSeries.ofPowerSeries ℤ A (φ u) +
          HahnSeries.single (-1) p * HahnSeries.ofPowerSeries ℤ A (w * φ v)) := by
  set x : PowerSeries A := PowerSeries.C c + PowerSeries.X with hx
  have hc0 : PowerSeries.constantCoeff x = c := by simp [hx]
  obtain ⟨T, hT⟩ : PowerSeries.X ∣ x ^ k - PowerSeries.C (c ^ k) := by
    rw [PowerSeries.X_dvd_iff, map_sub, map_pow, hc0, PowerSeries.constantCoeff_C, sub_self]
  have hT0 : PowerSeries.constantCoeff T = (k : A) * c ^ (k - 1) := by
    have h1 : PowerSeries.coeff 1 (x ^ k - PowerSeries.C (c ^ k)) = PowerSeries.constantCoeff T := by
      rw [hT, ← zero_add 1, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff]
    have h3 := PowerSeries.coeff_derivative (x ^ k) 0
    rw [PowerSeries.derivative_pow] at h3
    have h4 : PowerSeries.derivative A x = 1 := by rw [hx]; simp
    rw [h4, mul_one, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow, hc0] at h3
    rw [← h1, map_sub, PowerSeries.coeff_C, if_neg one_ne_zero, sub_zero]
    simpa using h3.symm
  have hTu : IsUnit T := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hT0]
    exact hku.mul (hc.pow _)
  obtain ⟨w, hw⟩ := hTu.exists_right_inv
  set t : PowerSeries A := x ^ k - PowerSeries.C (c ^ k) with ht
  have ht0 : PowerSeries.constantCoeff t = 0 := by rw [hT, map_mul, PowerSeries.constantCoeff_X, zero_mul]
  have hs : PowerSeries.HasSubst t := PowerSeries.HasSubst.of_constantCoeff_zero' ht0
  let φ : PowerSeries A →+* PowerSeries A := (PowerSeries.substAlgHom (R := A) hs).toRingHom
  have hφX : φ PowerSeries.X = t := PowerSeries.substAlgHom_X hs
  have hφC : ∀ a, φ (PowerSeries.C a) = PowerSeries.C a := fun a =>
    (PowerSeries.substAlgHom (R := A) hs).commutes a
  have hφ0 : ∀ f, PowerSeries.constantCoeff (φ f) = PowerSeries.constantCoeff f := by
    intro f
    obtain ⟨g, hg⟩ : PowerSeries.X ∣ f - PowerSeries.C (PowerSeries.constantCoeff f) := by
      rw [PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, sub_self]
    have h1 := congrArg (fun z => PowerSeries.constantCoeff (φ z)) hg
    simp only [map_sub, map_mul, hφX, hφC, ht0, zero_mul, PowerSeries.constantCoeff_C] at h1
    exact sub_eq_zero.1 h1
  have hxp : ∀ p : O[X], xpandS ψ c (Polynomial.expand O k p) = φ (xpandS ψ (c ^ k) p) := by
    intro p
    have : (xpandS ψ c).comp (Polynomial.expand O k).toRingHom = φ.comp (xpandS ψ (c ^ k)) := by
      apply Polynomial.ringHom_ext
      · intro a
        have h1 : ∀ c : A, xpandS ψ c (Polynomial.C a) = PowerSeries.C (ψ a) := fun c => by simp [xpandS, xpandP]
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.expand_C, h1, hφC]
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.expand_X, map_pow,
          xpandS_X, map_add, hφC, hφX, ht, hx]
        ring
    exact congrArg (fun F : O[X] →+* PowerSeries A => F p) this
  refine ⟨φ, w, hφ0, ?_, ?_⟩
  · rw [← hT0, ← map_mul, hw, map_one]
  · intro g u v p ⟨d, n, hd, h1, h2⟩
    have hsX : (HahnSeries.single (-1) p : A⸨X⸩) = HahnSeries.single (-1) 1 * HahnSeries.ofPowerSeries ℤ A
        (PowerSeries.C p) := by
      rw [HahnSeries.ofPowerSeries_C, HahnSeries.C_apply, HahnSeries.single_mul_single, add_zero, one_mul]
    have hinv : (HahnSeries.single (-1) 1 : A⸨X⸩) * HahnSeries.ofPowerSeries ℤ A PowerSeries.X = 1 := by
      rw [HahnSeries.ofPowerSeries_X, HahnSeries.single_mul_single]; simp
    refine ⟨Polynomial.expand O k d, Polynomial.expand O k n, ?_, ?_, ?_⟩
    · rw [Polynomial.coeff_expand (Nat.pos_of_ne_zero hk), if_pos (dvd_zero _), Nat.zero_div]; exact hd
    · rw [coe_expand hk, coe_expand hk, ← map_mul, h1]
    · rw [xpand_eq, RingHom.comp_apply, RingHom.comp_apply, hsX] at h2 ⊢
      rw [hxp, hxp]
      set D := xpandS ψ (c ^ k) d
      set M := xpandS ψ (c ^ k) n
      have h3 : D * (PowerSeries.X * u + PowerSeries.C p * v) = PowerSeries.X * M := by
        apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
        simp only [map_mul, map_add]
        linear_combination HahnSeries.ofPowerSeries ℤ A PowerSeries.X * h2 -
          HahnSeries.ofPowerSeries ℤ A D * HahnSeries.ofPowerSeries ℤ A (PowerSeries.C p) *
            HahnSeries.ofPowerSeries ℤ A v * hinv
      have h4 := congrArg φ h3
      simp only [map_mul, map_add, hφX, hφC, hT] at h4
      have h5 : φ D * (PowerSeries.X * φ u + PowerSeries.C p * (w * φ v)) = PowerSeries.X * φ M := by
        linear_combination w * h4 - (φ D * PowerSeries.X * φ u - PowerSeries.X * φ M) * hw
      have h6 := congrArg (HahnSeries.ofPowerSeries ℤ A) h5
      simp only [map_mul, map_add] at h6 ⊢
      linear_combination HahnSeries.single (-1) 1 * h6 - (HahnSeries.ofPowerSeries ℤ A (φ D) *
        HahnSeries.ofPowerSeries ℤ A (φ u) - HahnSeries.ofPowerSeries ℤ A (φ M)) * hinv

end Subst

section Local
variable {W : Type*} [CommRing W]

lemma laurent_split {A : Type*} [CommRing A] (Y : A⸨X⸩) (h : ∀ j : ℕ, 1 < j → Y.coeff (-(j : ℤ)) = 0) :
    Y = HahnSeries.ofPowerSeries ℤ A (PowerSeries.mk fun n => Y.coeff n) +
      HahnSeries.single (-1) (Y.coeff (-1)) * HahnSeries.ofPowerSeries ℤ A 1 := by
  ext i
  rw [map_one, mul_one, HahnSeries.coeff_add, HahnSeries.coeff_single]
  rcases lt_trichotomy i (-1) with h1 | h1 | h1
  · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -i by omega)
    rw [PowerSeries.coeff_coe, if_pos (by omega), if_neg (by omega), add_zero,
      show i = -(j : ℤ) by omega, h j (by omega)]
  · rw [PowerSeries.coeff_coe, if_pos (by omega), if_pos h1, zero_add, h1]
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i by omega)
    rw [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_mk, if_neg (by omega), add_zero]

lemma coeff_split {A : Type*} [CommRing A] (u v : PowerSeries A) (p : A) :
    (∀ j : ℕ, 1 < j → (HahnSeries.ofPowerSeries ℤ A u +
      HahnSeries.single (-1) p * HahnSeries.ofPowerSeries ℤ A v).coeff (-(j : ℤ)) = 0) ∧
    (HahnSeries.ofPowerSeries ℤ A u +
      HahnSeries.single (-1) p * HahnSeries.ofPowerSeries ℤ A v).coeff (-1) =
        p * PowerSeries.constantCoeff v := by
  have h3 : ∀ n : ℤ, (HahnSeries.single (-1) p *
      HahnSeries.ofPowerSeries ℤ A v).coeff n = p * (HahnSeries.ofPowerSeries ℤ _ v).coeff (n + 1) := by
    intro n
    have := HahnSeries.coeff_single_mul_add (r := p) (x := HahnSeries.ofPowerSeries ℤ _ v)
      (a := n + 1) (b := (-1 : ℤ))
    rwa [add_neg_cancel_right] at this
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [HahnSeries.coeff_add, h3, PowerSeries.coeff_coe, PowerSeries.coeff_coe, if_pos (by omega),
      if_pos (by omega), mul_zero, add_zero]
  · rw [HahnSeries.coeff_add, h3, PowerSeries.coeff_coe, if_pos (by omega), zero_add, neg_add_cancel,
      PowerSeries.coeff_coe, if_neg (by omega)]
    simp

/-- The residue is divided by `k c^{k-1}`. -/
theorem PoleAt.expand {b c x y : W} {f : PowerSeries W} {k : ℕ} (hk : k ≠ 0) (hc : IsUnit c)
    (hy : (k : W) * c ^ (k - 1) * y = 1) (h : PoleAt b (c ^ k) x f) :
    PoleAt b c (x * y) (PowerSeries.expand k hk f) := by
  obtain ⟨Y, ⟨ρ, ⟨z, hz⟩, h1⟩, h2, h3⟩ := h
  have hku : IsUnit ((k : ℕ) : Quo b) := by
    have h4 := congrArg (mkQ b) hy
    rw [map_mul, map_mul, map_natCast, map_one, mul_assoc] at h4
    exact IsUnit.of_mul_eq_one _ h4
  obtain ⟨φ, w, -, hw, H⟩ := Rel.expand (ψ := mkQ b) (c := mkQ b c) hk hku (hc.map _)
  rw [laurent_split Y h2, map_pow] at h1
  have h5 := H _ _ _ _ h1
  obtain ⟨h6, h7⟩ := coeff_split (φ (PowerSeries.mk fun n => Y.coeff n)) (w * φ 1) (Y.coeff (-1))
  refine ⟨_, ⟨PowerSeries.expand k hk ρ, ⟨PowerSeries.expand k hk z, ?_⟩, h5⟩, h6, ?_⟩
  · rw [← map_sub, hz, map_mul, PowerSeries.expand_C]
  · rw [h7, h3, map_one φ, mul_one, map_mul (mkQ b)]
    congr 1
    have h4 := congrArg (mkQ b) hy
    rw [map_mul, map_mul, map_natCast, map_pow, map_one] at h4
    calc PowerSeries.constantCoeff w = PowerSeries.constantCoeff w * ((k : Quo b) * mkQ b c ^ (k - 1) * mkQ b y) := by
          rw [h4, mul_one]
      _ = ((k : Quo b) * mkQ b c ^ (k - 1) * PowerSeries.constantCoeff w) * mkQ b y := by ring
      _ = mkQ b y := by rw [hw, one_mul]

lemma PoleAt.mono {a b c x : W} (h : a ∣ b) {f : PowerSeries W} (H : PoleAt b c x f) : PoleAt a c x f := by
  obtain ⟨Y, ⟨ρ, h1, h2⟩, h3, h4⟩ := H
  let θ : Quo b →+* Quo a := Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.2 h)
  refine ⟨Y.map θ, ⟨ρ, (_root_.map_dvd PowerSeries.C h).trans h1, h2.map θ⟩, fun j hj => ?_, ?_⟩
  · rw [HahnSeries.map_coeff, h3 j hj]; exact map_zero θ
  · rw [HahnSeries.map_coeff, h4]; rfl

/-- A pole whose residue vanishes modulo `b`. -/
lemma PoleAt.regAt {b c x : W} (h : b ∣ x) {f : PowerSeries W} (H : PoleAt b c x f) : RegAt b c f := by
  obtain ⟨Y, h1, h3, h4⟩ := H
  refine ⟨Y, h1, fun j hj => ?_⟩
  rcases eq_or_lt_of_le hj with rfl | hj
  · rw [Nat.cast_one, h4, mkQ_eq_zero h]
  · exact h3 j hj

end Local

end

end HT
#print axioms HT.PoleAt.expand
