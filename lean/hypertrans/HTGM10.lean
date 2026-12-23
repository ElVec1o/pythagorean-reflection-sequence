import HTClosed
import SF3

/-!
# HTGM10: the series `f(κ x^m)`, their three-term relation, and `x`-adic uniqueness

Pure power series; nothing about groups.  `S k e = serK k e τ' = f(κ x^{e-2})` (so `S k 2 = φ_0`, `S k 1 = φ_{-1}`),
`g k a = x^a f(κ x^{2a})`, `h k a = x^a f(κ x^{2a-1})`.

* `S_rec`: equation (6.2) `f(z/q) + q f(qz) = (1 + q - (1-q) z) f(z)` at `z = κ x^e`, `e ≥ 1`.
* `g_rec`, `h_rec`: the same for `g`, `h`.
* `g_one`, `h_one`: `g 1 = x r g 0`, `h 1 = x o h 0` with `r = ρ(κ)`, `o = ρ(κ/x)` of `HTClosed`.
* `local_unique`: a solution of `x (D_{p+1} + D_{p-1}) = e_p D_p` (`p ∈ ℤ`), all `e_p` with constant term `1`, is `0`.
-/

namespace HTGM

open PowerSeries HT

noncomputable section

variable {R : Type*} [CommRing R]

/-! ### `dbl` as a ring homomorphism -/

lemma dblHom_apply (f : PowerSeries R) : dblHom R f = dbl f := rfl

lemma dbl_one : dbl (1 : PowerSeries R) = 1 := map_one (dblHom R)

lemma dbl_X_pow (n : ℕ) : dbl ((X : PowerSeries R) ^ n) = X ^ (2 * n) := by
  rw [← dblHom_apply, map_pow, dblHom_X, ← pow_mul]

lemma dbl_sum {ι : Type*} (s : Finset ι) (f : ι → PowerSeries R) :
    ∑ i ∈ s, dbl (f i) = dbl (∑ i ∈ s, f i) := (map_sum (dblHom R) f s).symm

/-! ### Cauchy product of `x`-adically convergent sums -/

lemma qsum_mul_qsum {t u : ℕ → PowerSeries R} (ht : ∀ k, X ^ k ∣ t k) (hu : ∀ k, X ^ k ∣ u k) :
    qsum t * qsum u = qsum fun n => ∑ i ∈ Finset.range (n + 1), t i * u (n - i) := by
  refine qsum_unique (fun n => Finset.dvd_sum fun i hi => ?_) fun L => ?_
  · have hi' := Finset.mem_range.1 hi
    have := mul_dvd_mul (ht i) (hu (n - i))
    rwa [← pow_add, Nat.add_sub_cancel' (by omega)] at this
  · rw [Finset.sum_range_diag_flip L fun i j => t i * u j]
    have h1 : X ^ L ∣ (qsum t - ∑ i ∈ Finset.range L, t i) * qsum u := (qsum_sub_dvd ht L).mul_right _
    have h2 : X ^ L ∣ ∑ i ∈ Finset.range L, t i * (qsum u - ∑ j ∈ Finset.range (L - i), u j) := by
      refine Finset.dvd_sum fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      have := mul_dvd_mul (ht i) (qsum_sub_dvd hu (L - i))
      rwa [← pow_add, Nat.add_sub_cancel' (by omega)] at this
    have := h1.add h2
    convert this using 1
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.mul_sum]
    ring

/-- the `j`-th term of `serK k e τ'` -/
def Tm (k : R) (e j : ℕ) : PowerSeries R := C (k ^ j) * (dbl (tau R j) * X ^ (e * j))

lemma serK_dvd (k : R) {e : ℕ} (he : 1 ≤ e) (a : ℕ → PowerSeries R) (j : ℕ) :
    X ^ j ∣ C (k ^ j) * (dbl (a j) * X ^ (e * j)) :=
  Dvd.dvd.mul_left (Dvd.dvd.mul_left (pow_dvd_pow _ (Nat.le_mul_of_pos_left j he)) _) _

/-- product of two series `∑ κ^j a_j(x²) x^{ej}` -/
lemma serK_mul (k : R) {e : ℕ} (he : 1 ≤ e) (a b c : ℕ → PowerSeries R)
    (h : ∀ n, ∑ i ∈ Finset.range (n + 1), a i * b (n - i) = X ^ n * c n) :
    serK k e a * serK k e b = serK k (e + 2) c := by
  rw [serK, serK, serK, qsum_mul_qsum (serK_dvd k he a) (serK_dvd k he b)]
  refine qsum_congr fun n => ?_
  have hs : ∀ i ∈ Finset.range (n + 1), C (k ^ i) * (dbl (a i) * X ^ (e * i)) *
      (C (k ^ (n - i)) * (dbl (b (n - i)) * X ^ (e * (n - i)))) =
        C (k ^ n) * X ^ (e * n) * dbl (a i * b (n - i)) := by
    intro i hi
    have hi' : i ≤ n := by have := Finset.mem_range.1 hi; omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi'
    rw [Nat.add_sub_cancel_left, dbl_mul, pow_add, map_mul, mul_add, pow_add]
    ring
  rw [Finset.sum_congr rfl hs, ← Finset.mul_sum, dbl_sum, h n, dbl_mul, dbl_X_pow]
  ring

/-! ### The series `S k e = f(κ x^{e-2})` -/

/-- `f(κ x^{e-2})`, `f(z) = ∑ τ_n z^n` -/
def S (k : R) (e : ℕ) : PowerSeries R := serK k e (tau R)

lemma S_eq (k : R) (e : ℕ) : S k e = qsum (Tm k e) := rfl

lemma Tm_dvd (k : R) {e : ℕ} (he : 1 ≤ e) (j : ℕ) : X ^ j ∣ Tm k e j := serK_dvd k he (tau R) j

lemma dbl_tau_succ (n : ℕ) : dbl (tau R (n + 1)) * ((1 - X ^ (2 * (n + 1))) * (1 - X ^ (2 * (n + 2)))) =
    -((1 - X ^ 2) * X ^ (2 * n)) * dbl (tau R n) := by
  have := congrArg (dblHom R) (tau_succ R n)
  simp only [map_mul, map_sub, map_one, map_pow, map_neg, dblHom_X] at this
  simp only [dblHom_apply, ← pow_mul] at this
  exact this

/-- equation (6.2) at `z = κ x^e` -/
lemma S_rec (k : R) {e : ℕ} (he : 1 ≤ e) :
    S k e + X ^ 2 * S k (e + 4) = (1 + X ^ 2 - (1 - X ^ 2) * C k * X ^ e) * S k (e + 2) := by
  have d0 := Tm_dvd k he
  have d4 := Tm_dvd k (show 1 ≤ e + 4 by omega)
  have d2 := Tm_dvd k (show 1 ≤ e + 2 by omega)
  have hB : X ^ 2 * S k (e + 4) = qsum fun j => X ^ 2 * Tm k (e + 4) j := qsum_mul_left d4 _
  have hC1 : (1 + X ^ 2) * S k (e + 2) = qsum fun j => (1 + X ^ 2) * Tm k (e + 2) j := qsum_mul_left d2 _
  have hC2 : ((1 - X ^ 2) * C k * X ^ e) * S k (e + 2) =
      qsum fun j => ((1 - X ^ 2) * C k * X ^ e) * Tm k (e + 2) j := qsum_mul_left d2 _
  have hu : qsum (fun j => Tm k e j + X ^ 2 * Tm k (e + 4) j - (1 + X ^ 2) * Tm k (e + 2) j) =
      S k e + X ^ 2 * S k (e + 4) - (1 + X ^ 2) * S k (e + 2) := by
    rw [qsum_sub (fun j => (d0 j).add ((d4 j).mul_left _)) (fun j => (d2 j).mul_left _),
      qsum_add d0 (fun j => (d4 j).mul_left _), ← hB, ← hC1]
    rfl
  have hu' : ∀ j, X ^ j ∣ Tm k e j + X ^ 2 * Tm k (e + 4) j - (1 + X ^ 2) * Tm k (e + 2) j :=
    fun j => ((d0 j).add ((d4 j).mul_left _)).sub ((d2 j).mul_left _)
  have h0 : Tm k e 0 + X ^ 2 * Tm k (e + 4) 0 - (1 + X ^ 2) * Tm k (e + 2) 0 = 0 := by
    simp only [Tm, tau_zero, dbl_one, pow_zero, mul_zero, map_one]
    ring
  have hstep : ∀ j, (Tm k e (j + 1) + X ^ 2 * Tm k (e + 4) (j + 1) - (1 + X ^ 2) * Tm k (e + 2) (j + 1)) +
      ((1 - X ^ 2) * C k * X ^ e) * Tm k (e + 2) j = 0 := by
    intro j
    have hd := dbl_tau_succ (R := R) j
    simp only [Tm, map_pow]
    linear_combination (C k ^ (j + 1) * X ^ (e * (j + 1))) * hd
  have hsum : qsum (fun j => Tm k e j + X ^ 2 * Tm k (e + 4) j - (1 + X ^ 2) * Tm k (e + 2) j) +
      qsum (fun j => ((1 - X ^ 2) * C k * X ^ e) * Tm k (e + 2) j) = 0 := by
    rw [qsum_succ hu', h0, zero_add,
      ← qsum_add (fun j => (pow_dvd_pow _ (Nat.le_succ j)).trans (hu' (j + 1))) (fun j => (d2 j).mul_left _),
      qsum_congr hstep, qsum_zero']
  rw [hu, ← hC2] at hsum
  linear_combination hsum

lemma const_S (k : R) (e : ℕ) : constantCoeff (S k e) = 1 := by
  rw [S, constantCoeff_serK, tau_zero, map_one]

lemma rp_tau (n : ℕ) : ∑ i ∈ Finset.range (n + 1), rp R i * tau R (n - i) = X ^ n * tau R n := by
  have := congrArg (PowerSeries.coeff n) (Rz_mul_Fz R)
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_rescale,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i j =>
      PowerSeries.coeff i (Rz R) * PowerSeries.coeff j (Fz R)] at this
  simpa [rp, Fz] using this

/-- `ρ(κ x^{e-2}) f(κ x^{e-2}) = f(κ x^e)` -/
lemma rho_mul_S (k : R) {e : ℕ} (he : 1 ≤ e) : serK k e (rp R) * S k e = S k (e + 2) :=
  serK_mul k he _ _ _ rp_tau

/-! ### The sequences `g`, `h` -/

/-- `g_a = x^a f(κ x^{2a})` -/
def g (k : R) (a : ℕ) : PowerSeries R := X ^ a * S k (2 * a + 2)
/-- `h_a = x^a f(κ x^{2a-1})` -/
def h (k : R) (a : ℕ) : PowerSeries R := X ^ a * S k (2 * a + 1)

lemma g_rec (k : R) (a : ℕ) : X * (g k a + g k (a + 2)) =
    (1 + X ^ 2 - (1 - X ^ 2) * C k * X ^ (2 * (a + 1))) * g k (a + 1) := by
  have := S_rec k (e := 2 * a + 2) (by omega)
  simp only [g]
  rw [show 2 * (a + 2) + 2 = 2 * a + 2 + 4 by ring, show 2 * (a + 1) + 2 = 2 * a + 2 + 2 by ring]
  linear_combination X ^ (a + 1) * this

lemma h_rec (k : R) (a : ℕ) : X * (h k a + h k (a + 2)) =
    (1 + X ^ 2 - (1 - X ^ 2) * C k * X ^ (2 * a + 1)) * h k (a + 1) := by
  have := S_rec k (e := 2 * a + 1) (by omega)
  simp only [h]
  rw [show 2 * (a + 2) + 1 = 2 * a + 1 + 4 by ring, show 2 * (a + 1) + 1 = 2 * a + 1 + 2 by ring]
  linear_combination X ^ (a + 1) * this

lemma g_one (k : R) : g k 1 = X * rS k * g k 0 := by
  have := rho_mul_S k (e := 2) (by omega)
  simp only [g, rS]
  linear_combination -X * this

lemma h_one (k : R) : h k 1 = X * oS k * h k 0 := by
  have := rho_mul_S k (e := 1) (by omega)
  simp only [h, oS]
  linear_combination -X * this

lemma const_g0 (k : R) : constantCoeff (g k 0) = 1 := by simp [g, const_S]
lemma const_h0 (k : R) : constantCoeff (h k 0) = 1 := by simp [h, const_S]

lemma g_dvd (k : R) (a : ℕ) : X ^ a ∣ g k a := Dvd.intro _ rfl
lemma h_dvd (k : R) (a : ℕ) : X ^ a ∣ h k a := Dvd.intro _ rfl

/-! ### `x`-adic uniqueness -/

/-- A solution of the homogeneous three-term equation on `ℤ` whose diagonal has constant term `1` vanishes. -/
theorem local_unique {D e : ℤ → PowerSeries R} (he : ∀ p, constantCoeff (e p) = 1)
    (h : ∀ p, X * (D (p + 1) + D (p - 1)) = e p * D p) : ∀ p, D p = 0 := by
  have key : ∀ n p, X ^ n ∣ D p := by
    intro n
    induction n with
    | zero => intro p; simp
    | succ n ih =>
      intro p
      have hu : IsUnit (e p) := by
        rw [PowerSeries.isUnit_iff_constantCoeff, he p]; exact isUnit_one
      have h1 : X ^ (n + 1) ∣ X * (D (p + 1) + D (p - 1)) := by
        rw [pow_succ']
        exact mul_dvd_mul_left _ ((ih _).add (ih _))
      rw [h p] at h1
      exact (hu.dvd_mul_left).1 h1
  exact fun p => eq_zero_of_dvd fun n => key n p

end

end HTGM

#print axioms HTGM.S_rec
#print axioms HTGM.g_rec
#print axioms HTGM.h_rec
#print axioms HTGM.g_one
#print axioms HTGM.h_one
#print axioms HTGM.local_unique
