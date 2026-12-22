import HTParity
import HTTransfer
import HKParity

/-!
# Closure: from the full series to a decimated one
-/

namespace HK

open HT

noncomputable section

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [CharZero K]

/-- If `r u = s f` with nonzero polynomials `r`, `s`, and `u` satisfies no equation, neither does `f`. -/
lemma of_poly_mul {u f : PowerSeries K} (hu : Hypertranscendental u) {r s : Polynomial K} (hr : r ≠ 0)
    (h : (r : PowerSeries K) * u = (s : PowerSeries K) * f) : Hypertranscendental f := by
  by_contra hcon
  obtain ⟨t, ht, htd, hf⟩ := exists_finite_closed hcon
  have h1 : Cl t ((r : PowerSeries K) * u) := by rw [h]; exact (Cl.poly t s).mul hf
  have h2 : Cl t u := IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero
    (by rwa [Ne, Polynomial.coe_eq_zero_iff])) (Cl.poly t r) h1
  exact not_indep ht (fun j => Cl.dq_iter htd h2 j) ((ht_iff u).1 hu)

/-- Decimation: `∑ a(8j+5) s^(j+1)`, up to polynomial factors, controls `∑ a(n) z^n`. -/
lemma of_decimation {a : ℕ → K} {u : PowerSeries K} (hu : Hypertranscendental u) {r s : Polynomial K} (hr : r ≠ 0)
    (h : (r : PowerSeries K) * u = (s : PowerSeries K) *
      PowerSeries.mk fun j => if j = 0 then 0 else a (8 * (j - 1) + 5)) :
    Hypertranscendental (PowerSeries.mk a) := by
  have h1 := of_poly_mul hu hr h
  have h2 : Hypertranscendental (((Polynomial.X ^ 3 : Polynomial K) : PowerSeries K) * PowerSeries.mk a) := by
    refine .of_evenPart (.of_evenPart (.of_evenPart ?_))
    convert h1 using 1
    ext j
    simp only [evenPart, PowerSeries.coeff_mk, Polynomial.coe_pow, Polynomial.coe_X, PowerSeries.coeff_X_pow_mul']
    rcases j with _ | j
    · simp
    · rw [if_pos (by omega), if_neg (by omega)]
      congr 1; omega
  exact of_poly_mul (r := 1) (s := Polynomial.X ^ 3) h2 one_ne_zero (by rw [Polynomial.coe_one, one_mul])

/-- From integers to any field of characteristic zero. -/
lemma ht_int_cast {h : PowerSeries ℤ} (hh : Hypertranscendental h) :
    Hypertranscendental (PowerSeries.map (Int.castRingHom K) h) := by
  have h1 := (Hypertranscendental.fraction (K := ℚ) hh).extend (L := K)
  convert h1 using 1
  ext n
  simp

end

end HK
