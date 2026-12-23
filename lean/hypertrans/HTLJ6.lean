import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# HTLJ6: two finite arguments

* `coeff_dvd_of_eval`: a polynomial of small degree whose values at enough points with unit differences
  are divisible by `m` has all coefficients divisible by `m`.
* `lemmaV`: for units `u_i` with distinct `p`-th powers, the matrix `(N_e^j u_i^{N_e})`, `N_e = 1 + p e`, has
  nonzero determinant `D`; so `m ∣ ∑_i λ_{e,i} y_i` for all `e` gives `m ∣ D y_i`.
-/

namespace HT.LJ

open Polynomial

noncomputable section

section Lagrange
variable {W : Type*} [CommRing W] [IsDomain W]

lemma coeff_dvd_of_eval (m : W) :
    ∀ (Z : Finset W) (F : W[X]), (∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → IsUnit (a - b)) →
      F.degree < (Z.card : WithBot ℕ) → (∀ z ∈ Z, m ∣ F.eval z) → ∀ t, m ∣ F.coeff t := by
  classical
  intro Z
  induction Z using Finset.induction_on with
  | empty =>
    intro F _ hdeg _ t
    have : F = 0 := by
      by_contra h
      rw [Polynomial.degree_eq_natDegree h] at hdeg
      simp at hdeg
    simp [this]
  | insert a Z ha ih =>
    intro F hunit hdeg hev t
    rw [Finset.card_insert_of_notMem ha] at hdeg
    set G : W[X] := F /ₘ (X - C a) with hG
    have hdec : (X - C a) * G + C (F.eval a) = F := by
      have := Polynomial.modByMonic_add_div F (X - C a)
      rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at this
      rw [hG, add_comm]; exact this
    have hFa : m ∣ F.eval a := hev a (Finset.mem_insert_self a Z)
    have hGdeg : G.degree < (Z.card : WithBot ℕ) := by
      by_cases hG0 : G = 0
      · rw [hG0]; simp
      · have h1 : ((X - C a) * G).degree = 1 + G.degree := by
          rw [Polynomial.degree_mul, Polynomial.degree_X_sub_C]
        have h2 : ((X - C a) * G).degree < ((Z.card + 1 : ℕ) : WithBot ℕ) := by
          have hh : (X - C a) * G = F - C (F.eval a) := by
            linear_combination hdec
          rw [hh]
          refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hdeg ?_)
          refine lt_of_le_of_lt Polynomial.degree_C_le ?_
          exact_mod_cast Nat.succ_pos _
        rw [h1] at h2
        obtain ⟨d, hd⟩ : ∃ d : ℕ, G.degree = d := ⟨G.natDegree, Polynomial.degree_eq_natDegree hG0⟩
        rw [hd] at h2 ⊢
        have h3 : 1 + d < Z.card + 1 := by exact_mod_cast h2
        exact_mod_cast (by omega : d < Z.card)
    have hGev : ∀ z ∈ Z, m ∣ G.eval z := by
      intro z hz
      have h1 : F.eval z = (z - a) * G.eval z + F.eval a := by
        conv_lhs => rw [← hdec]
        simp
      have h2 : m ∣ (z - a) * G.eval z := by
        have := hev z (Finset.mem_insert_of_mem hz)
        rw [h1] at this
        exact (dvd_add_left hFa).1 this
      have hne : z ≠ a := fun h => ha (h ▸ hz)
      have hu := hunit z (Finset.mem_insert_of_mem hz) a (Finset.mem_insert_self a Z) hne
      exact (hu.dvd_mul_left).1 h2
    have hGc := ih G (fun x hx y hy => hunit x (Finset.mem_insert_of_mem hx) y
      (Finset.mem_insert_of_mem hy)) hGdeg hGev
    rw [← hdec, Polynomial.coeff_add, Polynomial.coeff_C]
    rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    refine dvd_add (dvd_sub ?_ ?_) ?_
    · rcases t with _ | t
      · simp
      · rw [Polynomial.coeff_X_mul]; exact hGc t
    · exact Dvd.dvd.mul_left (hGc t) _
    · split_ifs
      · exact hFa
      · exact dvd_zero _

end Lagrange

section Matrix
variable {W : Type*} [CommRing W]

lemma det_dvd_of_mulVec {r : ℕ} (Λ : Matrix (Fin r) (Fin r) W) (y : Fin r → W) (m : W)
    (h : ∀ e, m ∣ (Λ.mulVec y) e) (i : Fin r) : m ∣ Λ.det * y i := by
  have h1 : (Λ.adjugate).mulVec (Λ.mulVec y) = Λ.det • y := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have h2 := congrFun h1 i
  rw [Matrix.mulVec, dotProduct] at h2
  simp only [Pi.smul_apply, smul_eq_mul] at h2
  rw [← h2]
  exact Finset.dvd_sum fun e _ => Dvd.dvd.mul_left (h e) _

/-- the matrix `Λ_{e,i} = (1 + p e)^j u_i (u_i^p)^e` has determinant `(∏ (1+pe)^j)(∏ u_i) Vandermonde(u^p)`. -/
def Lam (p j : ℕ) {r : ℕ} (u : Fin r → W) : Matrix (Fin r) (Fin r) W :=
  fun e i => (((1 + p * (e : ℕ) : ℕ) : W)) ^ j * (u i * (u i ^ p) ^ (e : ℕ))

lemma det_Lam (p j : ℕ) {r : ℕ} (u : Fin r → W) :
    (Lam p j u).det = (∏ e : Fin r, (((1 + p * (e : ℕ) : ℕ) : W)) ^ j) * (∏ i, u i) *
      (Matrix.vandermonde fun i => u i ^ p).det := by
  have : Lam p j u = Matrix.diagonal (fun e : Fin r => (((1 + p * (e : ℕ) : ℕ) : W)) ^ j) *
      (Matrix.transpose (Matrix.vandermonde fun i => u i ^ p) * Matrix.diagonal u) := by
    ext e i
    simp [Lam, Matrix.mul_apply, Matrix.vandermonde_apply, Matrix.diagonal_apply, mul_comm]
  rw [this, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, Matrix.det_transpose]
  ring

end Matrix

end

end HT.LJ
