import HTLJ8
import Mathlib.NumberTheory.PrimesCongruentOne

/-!
# HTLJ9: Lagrange + Vandermonde: coefficients of `Pn` are highly divisible
-/

namespace HT.LJ

open Polynomial HT

noncomputable section

variable {W : Type*} [CommRing W] [IsDomain W] [CharZero W]

lemma lam_cong (pl : Pl W) (p : ℕ) (hπ : pl.π = (p : W)) {u : W} {T M Ne s j : ℕ}
    (hTu : pl.π ^ M ∣ u ^ T - 1) (hpT : p ^ M ∣ T) :
    pl.π ^ M ∣ u ^ (Ne + T * s) * (((Ne + T * s : ℕ) : W)) ^ j - u ^ Ne * (Ne : W) ^ j := by
  have h1 : pl.π ^ M ∣ u ^ (Ne + T * s) - u ^ Ne := period_sub hTu
  have h2 : pl.π ^ M ∣ (((Ne + T * s : ℕ) : W)) ^ j - (Ne : W) ^ j := by
    refine Dvd.dvd.trans ?_ (sub_dvd_pow_sub_pow _ _ j)
    have : (((Ne + T * s : ℕ) : W)) - (Ne : W) = ((T * s : ℕ) : W) := by push_cast; ring
    rw [this, hπ, ← Nat.cast_pow]
    exact map_dvd (Nat.castRingHom W) (Dvd.dvd.mul_right hpT s)
  have : u ^ (Ne + T * s) * (((Ne + T * s : ℕ) : W)) ^ j - u ^ Ne * (Ne : W) ^ j =
      (u ^ (Ne + T * s) - u ^ Ne) * (((Ne + T * s : ℕ) : W)) ^ j +
        u ^ Ne * ((((Ne + T * s : ℕ) : W)) ^ j - (Ne : W) ^ j) := by ring
  rw [this]
  exact dvd_add (Dvd.dvd.mul_right h1 _) (Dvd.dvd.mul_left h2 _)

theorem coeff_bound (pl : Pl W) (p : ℕ) (hp : p.Prime) (hπ : pl.π = (p : W))
    {ι : Type*} [DecidableEq ι] (B : Finset ι) (u : ι → W) (hu : ∀ i ∈ B, u i ≠ 0)
    (hdist : ∀ i ∈ B, ∀ k ∈ B, i ≠ k → u i ^ p ≠ u k ^ p)
    (hper : ∀ M, ∃ T, 0 < T ∧ p ^ M ∣ T ∧ ∀ i ∈ B, pl.π ^ M ∣ u i ^ T - 1)
    (hroots : ∀ N, ¬ p ∣ N → 1 ≤ N → ∃ Z : Finset W, Z.card = Nat.totient N ∧
      (∀ z ∈ Z, z ^ N = 1 ∧ ∀ m, ¬ N ∣ m → IsUnit (1 - z ^ m)) ∧
      ∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → IsUnit (a - b))
    (j : ℕ) (asc : W) (hasc : asc ≠ 0) :
    ∃ δ : ℕ, ∀ (M : ℕ) (Pn : ι → W[X]),
      (∀ N : ℕ, M ≤ N → ¬ p ∣ N → ∀ ζ : W, ζ ^ N = 1 → (∀ m, ¬ N ∣ m → IsUnit (1 - ζ ^ m)) →
        pl.π ^ M ∣ asc * ∑ i ∈ B, (Pn i).eval ζ * (u i ^ N * (N : W) ^ j)) →
      ∀ i ∈ B, ∀ t, pl.π ^ (M - δ) ∣ (Pn i).coeff t := by
  classical
  set r := B.card with hr
  set a : Fin r → ι := fun c => (B.equivFin.symm c : ι) with ha
  have haB : ∀ c, a c ∈ B := fun c => (B.equivFin.symm c).2
  have hainj : Function.Injective a := fun c d h =>
    B.equivFin.symm.injective (Subtype.ext h)
  set u' : Fin r → W := fun c => u (a c) with hu'
  have hD : (Lam p j u').det ≠ 0 := by
    rw [det_Lam]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · refine Finset.prod_ne_zero_iff.2 fun e _ => pow_ne_zero _ ?_
      exact_mod_cast (by omega : 1 + p * (e : ℕ) ≠ 0)
    · exact Finset.prod_ne_zero_iff.2 fun c _ => hu _ (haB c)
    · refine Matrix.det_vandermonde_ne_zero_iff.2 fun c d hcd => ?_
      by_contra hne
      exact hdist _ (haB c) _ (haB d) (fun h => hne (hainj h)) hcd
  obtain ⟨δ, D'', hD'', hDe⟩ := exists_val pl (mul_ne_zero hD hasc)
  refine ⟨δ, fun M Pn hloc i hi t => ?_⟩
  by_cases hMδ : M ≤ δ
  · rw [Nat.sub_eq_zero_of_le hMδ]; simp
  push Not at hMδ
  have hM1 : 1 ≤ M := by omega
  obtain ⟨T, hT0, hpT, hTu⟩ := hper M
  set dP := B.sup fun i => (Pn i).natDegree with hdP
  obtain ⟨ℓ, hℓp, hℓgt, hℓmod⟩ := Nat.exists_prime_gt_modEq_one (dP + M + p * r + 1) hT0.ne'
  have hpT' : p ∣ T := (dvd_pow_self p (by omega)).trans hpT
  have hℓp1 : ℓ ≡ 1 [MOD p] := Nat.ModEq.of_dvd hpT' hℓmod
  have hℓnp : ¬ p ∣ ℓ := fun h => by
    have h2 := (Nat.modEq_zero_iff_dvd.2 h).symm.trans hℓp1
    unfold Nat.ModEq at h2
    rw [Nat.zero_mod, Nat.mod_eq_of_lt hp.one_lt] at h2
    exact absurd h2 (by omega)
  obtain ⟨c', hc'⟩ : T ∣ ℓ - 1 := (Nat.modEq_iff_dvd' hℓp.one_lt.le).1 hℓmod.symm
  have hℓ1 : ℓ = 1 + T * c' := by
    have := hℓp.one_lt; omega
  -- for each row `e`
  have hrow : ∀ e : Fin r, pl.π ^ M ∣ ∑ c, (Lam p j u') e c * (asc * (Pn (a c)).coeff t) := by
    intro e
    set Ne : ℕ := 1 + p * (e : ℕ) with hNe
    set N : ℕ := Ne * ℓ with hN
    have hNe0 : 0 < Ne := by omega
    have hNeℓ : Ne < ℓ := by
      have : (e : ℕ) < r := e.2
      have : p * (e : ℕ) ≤ p * r := Nat.mul_le_mul_left _ this.le
      omega
    have hNnp : ¬ p ∣ N := fun h => by
      rcases hp.dvd_mul.1 h with h1 | h1
      · have := (Nat.dvd_add_right (dvd_mul_right p (e : ℕ))).1 (by rwa [hNe, add_comm] at h1)
        exact hp.one_lt.ne' (Nat.dvd_one.1 this)
      · exact hℓnp h1
    have hN1 : 1 ≤ N := Nat.mul_pos hNe0 hℓp.pos
    obtain ⟨Z, hZc, hZr, hZd⟩ := hroots N hNnp hN1
    have hcop : Nat.Coprime ℓ Ne := (Nat.Prime.coprime_iff_not_dvd hℓp).2
      (Nat.not_dvd_of_pos_of_lt hNe0 hNeℓ)
    have hφ : ℓ - 1 ≤ Nat.totient N := by
      rw [hN, Nat.totient_mul hcop.symm, Nat.totient_prime hℓp]
      exact Nat.le_mul_of_pos_left _ (Nat.totient_pos.2 hNe0)
    set F : W[X] := ∑ i ∈ B, Polynomial.C (asc * (u i ^ Ne * (Ne : W) ^ j)) * Pn i with hF
    have hNs : N = Ne + T * (Ne * c') := by rw [hN, hℓ1]; ring
    have hlam : ∀ i ∈ B, pl.π ^ M ∣ u i ^ N * (N : W) ^ j - u i ^ Ne * (Ne : W) ^ j := by
      intro i hi
      rw [hNs]
      exact lam_cong pl p hπ (hTu i hi) hpT
    have hev : ∀ z ∈ Z, pl.π ^ M ∣ F.eval z := by
      intro z hz
      obtain ⟨hz1, hz2⟩ := hZr z hz
      have h1 := hloc N (by have : ℓ ≤ N := Nat.le_mul_of_pos_left _ hNe0; omega) hNnp z hz1 hz2
      have h2 : asc * ∑ i ∈ B, (Pn i).eval z * (u i ^ N * (N : W) ^ j) - F.eval z =
          asc * ∑ i ∈ B, (Pn i).eval z * (u i ^ N * (N : W) ^ j - u i ^ Ne * (Ne : W) ^ j) := by
        rw [hF, Polynomial.eval_finsetSum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Polynomial.eval_mul, Polynomial.eval_C]
        ring
      have h3 : pl.π ^ M ∣ asc * ∑ i ∈ B, (Pn i).eval z * (u i ^ N * (N : W) ^ j - u i ^ Ne * (Ne : W) ^ j) :=
        Dvd.dvd.mul_left (Finset.dvd_sum fun i hi => Dvd.dvd.mul_left (hlam i hi) _) _
      rw [← h2] at h3
      exact (dvd_sub_right h1).1 h3
    have hdeg : F.degree < (Z.card : WithBot ℕ) := by
      have h1 : F.natDegree ≤ dP := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
        exact (Polynomial.natDegree_C_mul_le _ _).trans (Finset.le_sup (f := fun i => (Pn i).natDegree) hi)
      have h2 : F.degree ≤ dP := Polynomial.degree_le_of_natDegree_le h1
      refine lt_of_le_of_lt h2 ?_
      exact_mod_cast (by omega : dP < Z.card)
    have hcoef := coeff_dvd_of_eval (pl.π ^ M) Z F hZd hdeg hev t
    have hre : ∀ g : ι → W, ∑ c : Fin r, g (a c) = ∑ i ∈ B, g i := fun g => by
      rw [← Finset.sum_coe_sort B g]
      exact Equiv.sum_comp B.equivFin.symm (fun i : B => g i)
    have hFc : F.coeff t = ∑ c : Fin r, (Lam p j u') e c * (asc * (Pn (a c)).coeff t) := by
      rw [hF, Polynomial.finsetSum_coeff, ← hre]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Polynomial.coeff_C_mul]
      simp only [Lam, hu']
      have : u (a c) ^ Ne = u (a c) * (u (a c) ^ p) ^ (e : ℕ) := by
        rw [hNe, pow_add, pow_one, pow_mul]
      rw [this]
      ring
    rw [← hFc]; exact hcoef
  have hdvd := det_dvd_of_mulVec (Lam p j u') (fun c => asc * (Pn (a c)).coeff t) (pl.π ^ M)
    (fun e => hrow e) (B.equivFin ⟨i, hi⟩)
  have hai : a (B.equivFin ⟨i, hi⟩) = i := by simp [ha]
  rw [hai, ← mul_assoc, hDe] at hdvd
  exact dvd_of_dvd_mul_val pl hD'' hMδ.le hdvd

end

end HT.LJ

#print axioms HT.LJ.coeff_bound
