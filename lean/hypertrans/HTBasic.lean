import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.Polynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Laurent-series algebra used by the differential-transcendence criterion

`A` is a commutative ring (later `V / {v ≥ μ}`), `A⸨X⸩` its Laurent series in `s = q - c`.
-/

namespace HT

open Polynomial LaurentSeries

noncomputable section

variable {O A : Type*} [CommRing O] [CommRing A]

/-- `d/ds` on Laurent series. -/
abbrev D : A⸨X⸩ →ₗ[A] A⸨X⸩ := LaurentSeries.derivative A

lemma D_coeff (x : A⸨X⸩) (n : ℤ) : (D x).coeff n = ((n + 1 : ℤ) : A) * x.coeff (n + 1) := by
  simp [D]

/-- The substitution `q ↦ c + s` on polynomials, with values in Laurent series in `s`. -/
def xpand (ψ : O →+* A) (c : A) : O[X] →+* A⸨X⸩ :=
  Polynomial.eval₂RingHom (HahnSeries.C.comp ψ) (HahnSeries.C c + HahnSeries.single 1 1)

/-- The same substitution, with values in polynomials in `s`. -/
def xpandP (ψ : O →+* A) (c : A) : O[X] →+* A[X] :=
  Polynomial.eval₂RingHom (Polynomial.C.comp ψ) (Polynomial.C c + Polynomial.X)

/-- The same substitution, with values in power series in `s`. -/
def xpandS (ψ : O →+* A) (c : A) : O[X] →+* PowerSeries A :=
  (Polynomial.coeToPowerSeries.ringHom).comp (xpandP ψ c)

lemma xpand_eq (ψ : O →+* A) (c : A) :
    xpand ψ c = (HahnSeries.ofPowerSeries ℤ A).comp (xpandS ψ c) := by
  apply Polynomial.ringHom_ext
  · intro a
    simp [xpand, xpandS, xpandP]
  · simp [xpand, xpandS, xpandP]

lemma xpandS_constantCoeff (ψ : O →+* A) (c : A) (p : O[X]) :
    PowerSeries.constantCoeff (xpandS ψ c p) = p.eval₂ ψ c := by
  have : (PowerSeries.constantCoeff (R := A)).comp (xpandS ψ c) = Polynomial.eval₂RingHom ψ c := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [xpandS, xpandP]
    · simp [xpandS, xpandP]
  exact congrArg (fun F : O[X] →+* A => F p) this

lemma xpandP_eval (ψ : O →+* A) (c : A) (p : O[X]) :
    (xpandP ψ c p).eval (-c) = ψ (p.coeff 0) := by
  have : (Polynomial.evalRingHom (-c)).comp (xpandP ψ c) =
      ψ.comp (Polynomial.constantCoeff) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [xpandP]
    · simp [xpandP]
  exact congrArg (fun F : O[X] →+* A => F p) this

/-- Change of coefficient ring for the substitution `q ↦ c + s`. -/
lemma xpand_map {B : Type*} [CommRing B] (θ : A →+* B) (ψ : O →+* A) (c : A) (p : O[X]) :
    (xpand ψ c p).map θ = xpand (θ.comp ψ) (θ c) p := by
  have hS : ∀ g : PowerSeries A, (HahnSeries.ofPowerSeries ℤ A g).map θ =
      HahnSeries.ofPowerSeries ℤ B (PowerSeries.map θ g) := by
    intro g
    ext i
    rw [HahnSeries.map_coeff, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
    split_ifs
    · exact map_zero θ
    · rw [PowerSeries.coeff_map]
  rw [xpand_eq, xpand_eq, RingHom.comp_apply, RingHom.comp_apply, hS]
  congr 1
  have : (PowerSeries.map θ).comp (xpandS ψ c) = xpandS (θ.comp ψ) (θ c) := by
    apply Polynomial.ringHom_ext
    · intro x
      simp [xpandS, xpandP]
    · simp [xpandS, xpandP]
  exact congrArg (fun F : O[X] →+* PowerSeries B => F p) this

lemma map_mul_laurent {B : Type*} [CommRing B] (θ : A →+* B) (x y : A⸨X⸩) :
    (x * y).map θ = x.map θ * y.map θ := by
  have := HahnSeries.map_mul (θ : A →ₙ+* B) (x := x) (y := y)
  ext i
  exact congrArg (fun z => HahnSeries.coeff z i) this

lemma D_C_mul (b : A) (y : A⸨X⸩) : D (HahnSeries.C b * y) = HahnSeries.C b * D y := by
  ext n
  rw [D_coeff, HahnSeries.C_mul_eq_smul, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
    HahnSeries.coeff_smul, D_coeff]
  simp only [smul_eq_mul]
  ring

lemma coeff_s_mul (y : A⸨X⸩) (n : ℤ) :
    ((HahnSeries.single 1 1 : A⸨X⸩) * y).coeff n = y.coeff (n - 1) := by
  rw [HahnSeries.coeff_single_mul, one_mul]

lemma D_s_mul (y : A⸨X⸩) :
    D ((HahnSeries.single 1 1 : A⸨X⸩) * y) = y + HahnSeries.single 1 1 * D y := by
  ext n
  rw [D_coeff, HahnSeries.coeff_add, coeff_s_mul, coeff_s_mul, D_coeff]
  simp only [add_sub_cancel_right, sub_add_cancel]
  push_cast
  ring

lemma D_xpand_mul (ψ : O →+* A) (c : A) (p : O[X]) (y : A⸨X⸩) :
    D (xpand ψ c p * y) = xpand ψ c (Polynomial.derivative p) * y + xpand ψ c p * D y := by
  induction p using Polynomial.induction_on generalizing y with
  | C a => simp [xpand, -LaurentSeries.derivative_apply]
  | add p q hp hq =>
    simp only [map_add, add_mul, hp, hq]
    ring
  | monomial n a ih =>
    have hX : xpand ψ c Polynomial.X = HahnSeries.C c + HahnSeries.single 1 1 := by simp [xpand]
    have e : (Polynomial.C a * Polynomial.X ^ (n + 1) : O[X]) =
        Polynomial.C a * Polynomial.X ^ n * Polynomial.X := by ring
    have h1 : xpand ψ c (Polynomial.C a * Polynomial.X ^ (n + 1)) =
        xpand ψ c (Polynomial.C a * Polynomial.X ^ n) *
          (HahnSeries.C c + HahnSeries.single 1 1) := by rw [e, map_mul, hX]
    have h2 : xpand ψ c (Polynomial.derivative (Polynomial.C a * Polynomial.X ^ (n + 1))) =
        xpand ψ c (Polynomial.derivative (Polynomial.C a * Polynomial.X ^ n)) *
          (HahnSeries.C c + HahnSeries.single 1 1) +
        xpand ψ c (Polynomial.C a * Polynomial.X ^ n) := by
      have h3 : Polynomial.derivative (Polynomial.C a * Polynomial.X ^ n * Polynomial.X) =
          Polynomial.derivative (Polynomial.C a * Polynomial.X ^ n) * Polynomial.X +
            Polynomial.C a * Polynomial.X ^ n := by
        rw [Polynomial.derivative_mul, Polynomial.derivative_X, mul_one]
      rw [e, h3, (xpand ψ c).map_add, (xpand ψ c).map_mul, hX]
    rw [h1, h2, mul_assoc, ih, add_mul (HahnSeries.C c), map_add, D_C_mul, D_s_mul]
    ring

lemma D_ofPS (g : PowerSeries A) :
    D (HahnSeries.ofPowerSeries ℤ A g) =
      HahnSeries.ofPowerSeries ℤ A (PowerSeries.derivative A g) := by
  ext n
  rw [D_coeff]
  rcases lt_trichotomy n (-1) with h | h | h
  · rw [PowerSeries.coeff_coe, PowerSeries.coeff_coe, if_pos (by omega), if_pos (by omega),
      mul_zero]
  · subst h
    rw [PowerSeries.coeff_coe (i := (-1 : ℤ)), if_pos (by omega)]
    simp
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n by omega)
    rw [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_derivative]
    have : ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, LaurentSeries.coeff_coe_powerSeries]
    push_cast
    ring

lemma D_iter_ofPS (g : PowerSeries A) (j : ℕ) :
    D^[j] (HahnSeries.ofPowerSeries ℤ A g) =
      HahnSeries.ofPowerSeries ℤ A ((PowerSeries.derivative A)^[j] g) := by
  induction j generalizing g with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, D_ofPS, ih]

/-- Coefficients of an iterated derivative at the lowest place. -/
lemma D_iter_coeff (x : A⸨X⸩) (j : ℕ) (n : ℤ) :
    ∃ z : ℤ, (D^[j] x).coeff n = (z : A) * x.coeff (n + j) := by
  induction j generalizing n with
  | zero => exact ⟨1, by simp⟩
  | succ j ih =>
    obtain ⟨z, hz⟩ := ih (n + 1)
    refine ⟨(n + 1) * z, ?_⟩
    rw [Function.iterate_succ_apply', D_coeff, hz]
    push_cast
    rw [show n + 1 + (j : ℤ) = n + (j + 1) by ring]
    ring

/-- Exact coefficient of `(d/ds)^N` of the pole of order `m`:
`± m (m+1) ⋯ (m+N-1) · x_{-m}`. -/
lemma D_iter_coeff_low (x : A⸨X⸩) (m N : ℕ) :
    (D^[N] x).coeff (-((m : ℤ) + N)) =
      (-1) ^ N * ((m.ascFactorial N : ℕ) : A) * x.coeff (-(m : ℤ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Function.iterate_succ_apply', D_coeff]
    have : -((m : ℤ) + ((N + 1 : ℕ) : ℤ)) + 1 = -((m : ℤ) + N) := by push_cast; ring
    rw [this, ih, Nat.ascFactorial_succ]
    push_cast
    ring

/-! ### Supports and coefficient ideals -/

lemma coeffs_mul {J₁ J₂ : Ideal A} {x y : A⸨X⸩} (hx : ∀ i, x.coeff i ∈ J₁)
    (hy : ∀ i, y.coeff i ∈ J₂) (i : ℤ) : (x * y).coeff i ∈ J₁ * J₂ := by
  rw [HahnSeries.coeff_mul]
  exact Ideal.sum_mem _ fun ij _ => Ideal.mul_mem_mul (hx _) (hy _)

/-- Laurent series all of whose coefficients lie in `J`. -/
def coeffIdeal (J : Ideal A) : Ideal A⸨X⸩ where
  carrier := {x | ∀ i, x.coeff i ∈ J}
  zero_mem' := fun i => by simp
  add_mem' := fun {x y} hx hy i => by
    rw [HahnSeries.coeff_add]; exact J.add_mem (hx i) (hy i)
  smul_mem' := fun z x hx i => by
    have := coeffs_mul (J₁ := ⊤) (J₂ := J) (x := z) (y := x) (fun _ => trivial) hx i
    exact Ideal.mul_le_left this

lemma mem_coeffIdeal {J : Ideal A} {x : A⸨X⸩} : x ∈ coeffIdeal J ↔ ∀ i, x.coeff i ∈ J := Iff.rfl

lemma coeff_ps_mul (g : PowerSeries A) (x : A⸨X⸩) (e : ℤ) (hx : ∀ i < e, x.coeff i = 0) :
    (HahnSeries.ofPowerSeries ℤ A g * x).coeff e =
      PowerSeries.constantCoeff g * x.coeff e := by
  have key : x = HahnSeries.single e 1 *
      HahnSeries.ofPowerSeries ℤ A (PowerSeries.mk fun n => x.coeff (e + n)) := by
    ext i
    rw [HahnSeries.coeff_single_mul, one_mul]
    by_cases h : i < e
    · rw [hx i h, PowerSeries.coeff_coe, if_pos (by omega)]
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i - e by omega)
      rw [hk, LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_mk, ← hk]
      congr 1
      ring
  conv_lhs => rw [key]
  rw [mul_left_comm, ← map_mul, HahnSeries.coeff_single_mul, one_mul, sub_self]
  have := LaurentSeries.coeff_coe_powerSeries
    (g * PowerSeries.mk fun n => x.coeff (e + n)) 0
  rw [Nat.cast_zero] at this
  rw [this]
  simp

/-! ### Units -/

/-- A power series over a ring in which every element is a unit or nilpotent, with at least one
unit coefficient, is invertible as a Laurent series. -/
lemma isUnit_ofPS (hA : ∀ x : A, IsUnit x ∨ IsNilpotent x) (u : PowerSeries A)
    (hu : ∃ n, IsUnit (PowerSeries.coeff n u)) : IsUnit (HahnSeries.ofPowerSeries ℤ A u) := by
  classical
  let n := Nat.find hu
  have hn : IsUnit (PowerSeries.coeff n u) := Nat.find_spec hu
  have hlt : ∀ i < n, IsNilpotent (PowerSeries.coeff i u) := fun i hi =>
    (hA _).resolve_left (Nat.find_min hu hi)
  have hnil : IsNilpotent (PowerSeries.trunc n u) := by
    rw [Polynomial.isNilpotent_iff]
    intro i
    rw [PowerSeries.coeff_trunc]
    split_ifs with h
    · exact hlt i h
    · exact IsNilpotent.zero
  let w : PowerSeries A := PowerSeries.mk fun i => PowerSeries.coeff (i + n) u
  have hw : IsUnit w := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simpa [w] using hn
  have hdec : u = w * PowerSeries.X ^ n + (PowerSeries.trunc n u : PowerSeries A) :=
    PowerSeries.eq_shift_mul_X_pow_add_trunc n u
  rw [hdec, map_add]
  have h1 : IsUnit (HahnSeries.ofPowerSeries ℤ A (w * PowerSeries.X ^ n)) := by
    rw [map_mul]
    refine (hw.map _).mul ?_
    rw [HahnSeries.ofPowerSeries_X_pow]
    refine IsUnit.of_mul_eq_one (HahnSeries.single (-(n : ℤ)) 1) ?_
    simp [HahnSeries.single_mul_single]
  have h2 : IsNilpotent (HahnSeries.ofPowerSeries ℤ A (PowerSeries.trunc n u : PowerSeries A)) :=
    (hnil.map (Polynomial.coeToPowerSeries.ringHom (R := A))).map (HahnSeries.ofPowerSeries ℤ A)
  exact h2.isUnit_add_left_of_commute h1 (Commute.all _ _)

/-- Lemma 2 at finite level: a polynomial with invertible constant term in `q` becomes a unit
in Laurent series in `s = q - c`, for every centre `c`. -/
lemma isUnit_xpand [Nontrivial A] (hA : ∀ x : A, IsUnit x ∨ IsNilpotent x) (ψ : O →+* A) (c : A)
    (d : O[X]) (hd : IsUnit (d.coeff 0)) : IsUnit (xpand ψ c d) := by
  rw [xpand_eq]
  apply isUnit_ofPS hA
  by_contra hcon
  push Not at hcon
  have hall : ∀ n, IsNilpotent ((xpandP ψ c d).coeff n) := fun n => by
    refine (hA _).resolve_left ?_
    simpa [xpandS] using hcon n
  have h1 : IsNilpotent (xpandP ψ c d) := Polynomial.isNilpotent_iff.2 hall
  have h2 := h1.map (Polynomial.evalRingHom (-c))
  rw [Polynomial.coe_evalRingHom, xpandP_eval] at h2
  exact (hd.map ψ).not_isNilpotent h2 

/-! ### Taylor's formula with square-zero increments -/

lemma taylor_sq_zero {R E : Type*} [CommRing R] [CommRing E] (φ : R →+* E) (s : Finset ℕ)
    (u h : ℕ → E) (hh : ∀ i ∈ s, ∀ j ∈ s, h i * h j = 0) (h0 : ∀ j ∉ s, h j = 0)
    (P : MvPolynomial ℕ R) :
    MvPolynomial.eval₂ φ (fun j => u j + h j) P =
      MvPolynomial.eval₂ φ u P +
        ∑ j ∈ s, MvPolynomial.eval₂ φ u (MvPolynomial.pderiv j P) * h j := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [MvPolynomial.eval₂_add, hp, hq, map_add, add_mul, Finset.sum_add_distrib]
    ring
  | mul_X p i hp =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, hp, MvPolynomial.pderiv_mul,
      MvPolynomial.eval₂_add, add_mul, Finset.sum_add_distrib]
    have e1 : ∑ j ∈ s, MvPolynomial.eval₂ φ u p *
        MvPolynomial.eval₂ φ u (MvPolynomial.pderiv j (MvPolynomial.X i)) * h j =
        MvPolynomial.eval₂ φ u p * h i := by
      by_cases hi : i ∈ s
      · rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj
          rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hj)]
          simp
        · exact fun h => absurd hi h
      · rw [h0 i hi, mul_zero]
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [MvPolynomial.pderiv_X_of_ne (fun e => hi (by rw [e]; exact hj))]
        simp
    have e2 : (∑ j ∈ s, MvPolynomial.eval₂ φ u (MvPolynomial.pderiv j p) * h j) * h i = 0 := by
      rw [Finset.sum_mul]
      refine Finset.sum_eq_zero fun j hj => ?_
      by_cases hi : i ∈ s
      · rw [mul_assoc, hh j hj i hi, mul_zero]
      · rw [h0 i hi, mul_zero]
    have e3 : ∑ j ∈ s, MvPolynomial.eval₂ φ u (MvPolynomial.pderiv j p) * u i * h j =
        (∑ j ∈ s, MvPolynomial.eval₂ φ u (MvPolynomial.pderiv j p) * h j) * u i := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1, e3]
    linear_combination e2

/-- First-order version: changing the arguments by elements of an ideal changes the value by an
element of the ideal. -/
lemma eval₂_sub_mem {R E : Type*} [CommRing R] [CommRing E] (φ : R →+* E) (J : Ideal E)
    (u w : ℕ → E) (hJ : ∀ j, w j - u j ∈ J) (P : MvPolynomial ℕ R) :
    MvPolynomial.eval₂ φ w P - MvPolynomial.eval₂ φ u P ∈ J := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [MvPolynomial.eval₂_add]
    have := J.add_mem hp hq
    convert this using 1; ring
  | mul_X p i hp =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    have := J.add_mem (J.mul_mem_right (w i) hp)
      (J.mul_mem_left (MvPolynomial.eval₂ φ u p) (hJ i))
    convert this using 1; ring

end

end HT
