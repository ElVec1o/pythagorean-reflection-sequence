import HTLJ1
import HTLJ2

/-!
# HTLJ3: global rationality over a fixed denominator, and comparison of rational functions with their
local expansions

`RatQ Q F`: some power of `Q` times `F` is a polynomial.  Closed under sums, products, derivatives and
therefore under differential polynomials in rational series with denominators dividing a power of `Q`.
-/

namespace HT.LJ

open Polynomial LaurentSeries HT

noncomputable section

section RatQ
variable {W : Type*} [CommRing W]

def RatQ (Q : W[X]) (F : PowerSeries W) : Prop :=
  ∃ (e : ℕ) (P : W[X]), (Q : PowerSeries W) ^ e * F = P

lemma RatQ.mono {Q : W[X]} {F : PowerSeries W} (h : RatQ Q F) :
    ∃ e, ∀ e', e ≤ e' → ∃ P : W[X], (Q : PowerSeries W) ^ e' * F = P := by
  obtain ⟨e, P, hP⟩ := h
  refine ⟨e, fun e' he' => ⟨Q ^ (e' - e) * P, ?_⟩⟩
  rw [Polynomial.coe_mul, Polynomial.coe_pow, ← hP, ← mul_assoc, ← pow_add,
    Nat.sub_add_cancel he']

lemma RatQ.poly (Q : W[X]) (p : W[X]) : RatQ Q (p : PowerSeries W) := ⟨0, p, by simp⟩

lemma RatQ.add {Q : W[X]} {F G : PowerSeries W} (hF : RatQ Q F) (hG : RatQ Q G) :
    RatQ Q (F + G) := by
  obtain ⟨e1, h1⟩ := hF.mono
  obtain ⟨e2, h2⟩ := hG.mono
  obtain ⟨P1, hP1⟩ := h1 (max e1 e2) (le_max_left _ _)
  obtain ⟨P2, hP2⟩ := h2 (max e1 e2) (le_max_right _ _)
  exact ⟨max e1 e2, P1 + P2, by rw [mul_add, hP1, hP2]; simp⟩

lemma RatQ.mul {Q : W[X]} {F G : PowerSeries W} (hF : RatQ Q F) (hG : RatQ Q G) :
    RatQ Q (F * G) := by
  obtain ⟨e1, P1, hP1⟩ := hF
  obtain ⟨e2, P2, hP2⟩ := hG
  exact ⟨e1 + e2, P1 * P2, by
    rw [Polynomial.coe_mul, ← hP1, ← hP2, pow_add]; ring⟩

lemma RatQ.deriv {Q : W[X]} {F : PowerSeries W} (hF : RatQ Q F) : RatQ Q (PowerSeries.derivative W F) := by
  obtain ⟨e, P, hP⟩ := hF
  refine ⟨e + 1, Q * Polynomial.derivative P - (e : W[X]) * Polynomial.derivative Q * P, ?_⟩
  have h1 : PowerSeries.derivative W ((Q : PowerSeries W) ^ e * F) =
      PowerSeries.derivative W (P : PowerSeries W) := by rw [hP]
  rw [Derivation.leibniz, PowerSeries.derivative_coe] at h1
  rcases e with _ | e
  · simp only [pow_zero, one_mul, smul_eq_mul] at h1
    simp only [zero_add, pow_one, Nat.cast_zero, zero_mul, sub_zero, Polynomial.coe_mul]
    simp only [Derivation.map_one_eq_zero, mul_zero, add_zero] at h1
    rw [h1]
  · rw [Derivation.leibniz_pow, PowerSeries.derivative_coe] at h1
    simp only [smul_eq_mul, nsmul_eq_mul] at h1
    simp only [Nat.add_sub_cancel] at h1
    rw [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_mul,
      ← h1, ← hP]
    push_cast
    have hc : ∀ n : ℕ, (((n : W[X]) : PowerSeries W)) = (n : PowerSeries W) := fun n =>
      map_natCast (Polynomial.coeToPowerSeries.ringHom (R := W)) n
    simp only [hc]
    ring

lemma RatQ.iter {Q : W[X]} {F : PowerSeries W} (hF : RatQ Q F) (t : ℕ) :
    RatQ Q ((PowerSeries.derivative W)^[t] F) := by
  induction t with
  | zero => exact hF
  | succ t ih => rw [Function.iterate_succ_apply']; exact ih.deriv

lemma RatQ.sum {ι : Type*} {Q : W[X]} (s : Finset ι) {F : ι → PowerSeries W}
    (h : ∀ i ∈ s, RatQ Q (F i)) : RatQ Q (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using RatQ.poly Q 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma ratQ_evalADEs {ι : Type*} (Q : W[X]) (T : ι → PowerSeries W) (hT : ∀ l, RatQ Q (T l))
    (S : MvPolynomial (ι × ℕ) W[X]) : RatQ Q (evalADEs T S) := by
  unfold evalADEs
  induction S using MvPolynomial.induction_on with
  | C a => simpa using RatQ.poly Q a
  | add p q hp hq => rw [MvPolynomial.eval₂_add]; exact hp.add hq
  | mul_X p i hp =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    exact hp.mul ((hT i.1).iter i.2)

/-- The common denominator `∏_{1 ≤ k < M} (1 - q^k)`. -/
def Qden (W : Type*) [CommRing W] (M : ℕ) : W[X] := ∏ k ∈ Finset.Ico 1 M, (1 - Polynomial.X ^ k)

lemma Qden_coeff_zero (M : ℕ) : (Qden W M).coeff 0 = 1 := by
  unfold Qden
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
  refine Finset.prod_eq_one fun k hk => ?_
  have := (Finset.mem_Ico.1 hk).1
  simp [zero_pow (by omega : k ≠ 0)]

lemma trunc_ratQ (j : ℕ) (x : W) (M : ℕ) : RatQ (Qden W M) (trunc j x M) := by
  unfold trunc
  refine RatQ.sum _ fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  by_cases h0 : k = 0
  · subst h0
    simp only [if_true, mul_zero]
    simpa using RatQ.poly (Qden W M) 0
  · rw [if_neg h0]
    refine RatQ.mul (by
      have h := RatQ.poly (Qden W M) (Polynomial.C (x ^ k * (k : W) ^ j))
      rwa [Polynomial.coe_C] at h) ?_
    refine ⟨1, (∏ m ∈ (Finset.Ico 1 M).erase k, (1 - Polynomial.X ^ m)) * Polynomial.X ^ k, ?_⟩
    have hmem : k ∈ Finset.Ico 1 M := Finset.mem_Ico.2 ⟨by omega, hk'⟩
    have hQ : Qden W M = (1 - Polynomial.X ^ k) * ∏ m ∈ (Finset.Ico 1 M).erase k,
        (1 - Polynomial.X ^ m) := (Finset.mul_prod_erase _ _ hmem).symm
    have h1 := HT.one_sub_mul_geom (R := W) (j := k) (by omega)
    rw [pow_one, hQ, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_pow,
      Polynomial.coe_X, Polynomial.coe_one]
    calc _ = ((∏ m ∈ (Finset.Ico 1 M).erase k, (1 - Polynomial.X ^ m) : W[X]) : PowerSeries W) *
          PowerSeries.X ^ k * ((1 - PowerSeries.X ^ k) * HT.geom W k) := by ring
      _ = _ := by rw [h1, mul_one]

/-- A rational series has a rational expansion: if `Qp g = Pp` then `Qp(c+s) y = Pp(c+s)`. -/
lemma Rel.of_poly {W A : Type*} [CommRing W] [CommRing A] [Nontrivial A]
    (hA : ∀ x : A, IsUnit x ∨ IsNilpotent x) {ψ : W →+* A} {c : A} {g : PowerSeries W}
    {y : A⸨X⸩} (h : Rel ψ c g y) {Qp Pp : W[X]} (hQ : (Qp : PowerSeries W) * g = Pp) :
    xpand ψ c Qp * y = xpand ψ c Pp := by
  obtain ⟨d, n, hd, h1, h2⟩ := h
  have h3 : d * Pp = Qp * n := by
    apply Polynomial.coe_injective
    rw [Polynomial.coe_mul, Polynomial.coe_mul, ← hQ, ← h1]
    ring
  obtain ⟨u, hu⟩ := isUnit_xpand hA ψ c d hd
  have h4 : xpand ψ c d * (xpand ψ c Qp * y) = xpand ψ c d * xpand ψ c Pp := by
    rw [mul_left_comm, h2, ← map_mul, ← map_mul, ← h3]
  exact (Units.isUnit u).mul_right_inj.1 (by rw [hu]; exact h4)

end RatQ

end

end HT.LJ
