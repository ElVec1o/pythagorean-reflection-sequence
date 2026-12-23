import HTLJ3

/-!
# HTLJ4: helpers for the local inequality
-/

namespace HT.LJ

open Polynomial LaurentSeries HT

noncomputable section

/-- A discrete valuation ring with uniformiser `π`, in the form used here. -/
structure Pl (W : Type*) [CommRing W] where
  π : W
  hπ0 : π ≠ 0
  hsep : ∀ x : W, (∀ n : ℕ, π ^ n ∣ x) → x = 0
  hred : ∀ y : W, ¬ π ∣ y → IsUnit y
  hnu : ¬ IsUnit π

section Helpers
variable {W : Type*} [CommRing W]

lemma Pl.unit_or_nilp (pl : Pl W) (μ : ℕ) (x : W ⧸ Ideal.span {pl.π ^ μ}) :
    IsUnit x ∨ IsNilpotent x := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  by_cases h : pl.π ∣ x
  · right
    refine ⟨μ, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact pow_dvd_pow_of_dvd h μ
  · exact Or.inl ((pl.hred x h).map _)

lemma Pl.nontrivial (pl : Pl W) {μ : ℕ} (hμ : 1 ≤ μ) :
    Nontrivial (W ⧸ Ideal.span {pl.π ^ μ}) := by
  refine Ideal.Quotient.nontrivial_iff.2 fun h => ?_
  rw [Ideal.span_singleton_eq_top] at h
  exact pl.hnu ((isUnit_pow_iff (by omega)).1 h)

lemma polPart_eq {A : Type*} [CommRing A] (ψ : W →+* A) (j : ℕ) (x : W) (a : ℕ → A) (N : ℕ)
    (hN : 1 ≤ N) (ha : ∀ k, k ≠ N → a k = 0) :
    polPart ψ j x a (2 * N) = ψ (x ^ N * (N : W) ^ j) * a N := by
  unfold polPart
  rw [Finset.sum_eq_single N]
  · intro k _ hk; rw [ha k hk, mul_zero]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

lemma polPart_small {A : Type*} [CommRing A] (ψ : W →+* A) (j : ℕ) (x : W) (a : ℕ → A) (N M : ℕ)
    (hM : M ≤ N) (ha : ∀ k, k ≠ N → a k = 0) : polPart ψ j x a M = 0 := by
  unfold polPart
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [ha k (by have := Finset.mem_range.1 hk; omega), mul_zero]

lemma regPart_sub {A : Type*} [CommRing A] (ψ : W →+* A) (j : ℕ) (x π : W) (R : ℕ → PowerSeries A)
    (M L : ℕ) (hML : M ≤ L) (hx : ∀ k, M ≤ k → π ^ M ∣ x ^ k) :
    PowerSeries.C (ψ (π ^ M)) ∣ regPart ψ j x R L - regPart ψ j x R M := by
  unfold regPart
  rw [← Finset.sum_sdiff (Finset.range_mono hML), add_sub_cancel_right]
  refine Finset.dvd_sum fun k hk => ?_
  have hk' : M ≤ k := by
    have := Finset.mem_sdiff.1 hk
    have h2 := Finset.mem_range.1 this.1
    by_contra h3
    exact this.2 (Finset.mem_range.2 (by omega))
  obtain ⟨t, ht⟩ := hx k hk'
  refine ⟨PowerSeries.C (ψ (t * (k : W) ^ j)) * R k, ?_⟩
  rw [ht, mul_assoc, map_mul, map_mul, map_mul, mul_assoc]

lemma eval_reg {A ι : Type*} [CommRing A] (ψ : W →+* A) (c : A) (g : ι → PowerSeries A)
    (R : MvPolynomial (ι × ℕ) W[X]) :
    MvPolynomial.eval₂ (xpand ψ c) (fun p : ι × ℕ => HT.D^[p.2]
        (HahnSeries.ofPowerSeries ℤ A (g p.1))) R =
      HahnSeries.ofPowerSeries ℤ A (MvPolynomial.eval₂ (xpandS ψ c)
        (fun p : ι × ℕ => (PowerSeries.derivative A)^[p.2] (g p.1)) R) := by
  rw [MvPolynomial.eval₂_comp_left (HahnSeries.ofPowerSeries ℤ A), ← xpand_eq]
  congr 1
  funext p
  exact D_iter_ofPS (g p.1) p.2

lemma kappa_congr {A ι : Type*} [CommRing A] (ψ : W →+* A) (c : A) (g g0 : ι → PowerSeries A) (ε : A)
    (h : ∀ l, PowerSeries.C ε ∣ g l - g0 l) (S : MvPolynomial (ι × ℕ) W[X]) :
    ∃ t : A, PowerSeries.constantCoeff (MvPolynomial.eval₂ (xpandS ψ c)
        (fun p : ι × ℕ => (PowerSeries.derivative A)^[p.2] (g p.1)) S) =
      PowerSeries.constantCoeff (MvPolynomial.eval₂ (xpandS ψ c)
        (fun p : ι × ℕ => (PowerSeries.derivative A)^[p.2] (g0 p.1)) S) + ε * t := by
  have hJ := eval₂_sub_mem' (xpandS ψ c) (Ideal.span {PowerSeries.C ε})
    (fun p : ι × ℕ => (PowerSeries.derivative A)^[p.2] (g0 p.1))
    (fun p : ι × ℕ => (PowerSeries.derivative A)^[p.2] (g p.1)) (fun p => by
      rw [Ideal.mem_span_singleton]
      obtain ⟨l, t⟩ := p
      induction t with
      | zero => exact h l
      | succ t ih =>
        beta_reduce at ih ⊢
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        obtain ⟨w, hw⟩ := ih
        refine ⟨(PowerSeries.derivative A) w, ?_⟩
        rw [← map_sub, hw, Derivation.leibniz]
        simp) S
  rw [Ideal.mem_span_singleton] at hJ
  obtain ⟨F, hF⟩ := hJ
  refine ⟨PowerSeries.constantCoeff F, ?_⟩
  have := congrArg PowerSeries.constantCoeff hF
  rw [map_sub, map_mul, PowerSeries.constantCoeff_C] at this
  linear_combination this

end Helpers

end

end HT.LJ
