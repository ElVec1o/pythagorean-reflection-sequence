import HTUVField
import HTParity

/-!
# Theorem 4.7 (`thm:U`) for the closed forms (4.5): `U` and `V` satisfy no algebraic differential equation

`F_m(x²)` is `dbl (FF 2 m)`.  The series are characterised by the closed form; `closedU_exists` and
`closedV_exists` show that they exist.
-/

namespace HT

open Polynomial

noncomputable section

set_option linter.unusedSectionVars false

section Main
variable {L : Type} [Field L] [CharZero L]

local notation "x" => (PowerSeries.X : PowerSeries L)
/-- `A = F_1(x²)`. -/
abbrev Ax (L : Type) [Field L] : PowerSeries L := dbl (FF (2 : L) 1)
/-- `B = F_{-1}(x²)`. -/
abbrev Bx (L : Type) [Field L] : PowerSeries L := dbl (FF (2 : L) (-1))
/-- `C = F_0(x²)`. -/
abbrev Cx (L : Type) [Field L] : PowerSeries L := dbl (FF (2 : L) 0)
/-- `E = F_2(x²)`. -/
abbrev Ex (L : Type) [Field L] : PowerSeries L := dbl (FF (2 : L) 2)

/-- The closed form of `V`: `x C (2G_V)² V = (1+x)² N_V`. -/
def IsClosedV (V : PowerSeries L) : Prop :=
  LV x (Ax L) (Bx L) (Cx L) V = RV x (Ax L) (Bx L) (Cx L) (Ex L)

/-- The closed form of `U`: `x C (2G_U)² U = (1+x)² N_U`. -/
def IsClosedU (U : PowerSeries L) : Prop :=
  LU x (Ax L) (Bx L) (Cx L) U = RU x (Ax L) (Bx L) (Cx L) (Ex L)

lemma evod_FF (e : ℕ) : evod (dbl (FF (2 : L) ((e : ℤ) - 1))) = algebraMap _ (Xser L) (1 + 2 * FP L e) := by
  rw [← FF_eq]; exact evod_dbl _

lemma om_sq : (⟨0, 1⟩ : Xser L) ^ 2 = algebraMap (PowerSeries L) (Xser L) PowerSeries.X := by
  ext1
  · rw [sq, QuadraticAlgebra.re_mul]
    change 0 * 0 + PowerSeries.X * 1 * 1 = PowerSeries.X
    ring
  · rw [sq, QuadraticAlgebra.im_mul]
    change (0 : PowerSeries L) * 1 + 1 * 0 + 0 * 1 * 1 = 0
    ring

/-- The even part of `H` from the closed form. -/
lemma even_of_closed {c g n0 n1 : PowerSeries L} {H : PowerSeries L}
    (h : (⟨0, 1⟩ : Xser L) * algebraMap _ (Xser L) c * algebraMap _ (Xser L) g ^ 2 * evod H =
      (1 + ⟨0, 1⟩) ^ 2 * (algebraMap _ (Xser L) n0 + ⟨0, 1⟩ * algebraMap _ (Xser L) n1)) :
    c * g ^ 2 * evenPart H = 2 * n0 + (1 + PowerSeries.X) * n1 := by
  have e1 : (⟨0, 1⟩ : Xser L) * algebraMap _ (Xser L) c * algebraMap _ (Xser L) g ^ 2 * evod H =
      (c * g ^ 2) • (⟨0, 1⟩ * evod H) := by
    rw [Algebra.smul_def, map_mul, map_pow]; ring
  have e2 : (1 + ⟨0, 1⟩ : Xser L) ^ 2 * (algebraMap _ (Xser L) n0 + ⟨0, 1⟩ * algebraMap _ (Xser L) n1) =
      algebraMap _ (Xser L) ((1 + PowerSeries.X) * n0 + 2 * PowerSeries.X * n1) +
      (2 * n0 + (1 + PowerSeries.X) * n1) • ⟨0, 1⟩ := by
    rw [Algebra.smul_def]
    simp only [map_add, map_mul, map_one, map_ofNat]
    linear_combination (algebraMap _ (Xser L) n0 + ⟨0, 1⟩ * algebraMap _ (Xser L) n1 +
      2 * algebraMap _ (Xser L) n1) * om_sq (L := L)
  rw [e1, e2] at h
  have h3 := congrArg QuadraticAlgebra.im h
  rw [QuadraticAlgebra.im_smul, QuadraticAlgebra.im_mul, QuadraticAlgebra.im_add, QuadraticAlgebra.im_smul,
    show ∀ r : PowerSeries L, (algebraMap (PowerSeries L) (Xser L) r).im = 0 from fun _ => rfl] at h3
  simpa using h3

lemma ht_of_even (𝓕 : Forms) {H : PowerSeries L}
    (h : (1 + 2 * FP L 1) * (2 * 𝓕.G PowerSeries.X (FP L 2) (FP L 0)) ^ 2 * evenPart H =
      2 * 𝓕.X PowerSeries.X (FP L 2) (FP L 0) (FP L 1) (FP L 3)) : Hypertranscendental H := by
  refine Hypertranscendental.of_evenPart ((PhiS_hypertranscendental 𝓕).of_smul (r := 2) two_ne_zero ?_)
  have hd : denS 𝓕 L ≠ 0 := fun h0 => by
    have := denS_const 𝓕 (R := L)
    rw [h0, map_zero] at this
    exact zero_ne_one this
  apply mul_right_cancel₀ hd
  rw [PhiS_spec, map_ofNat]
  have h2 : (2 : PowerSeries L) ≠ 0 := by
    intro h0
    have := congrArg PowerSeries.constantCoeff h0
    rw [map_ofNat, map_zero] at this
    exact two_ne_zero this
  apply mul_left_cancel₀ h2
  unfold numS denS
  linear_combination h

lemma evod_letters : evod (Ax L) = algebraMap _ (Xser L) (1 + 2 * FP L 2) ∧
    evod (Bx L) = algebraMap _ (Xser L) (1 + 2 * FP L 0) ∧
    evod (Cx L) = algebraMap _ (Xser L) (1 + 2 * FP L 1) ∧
    evod (Ex L) = algebraMap _ (Xser L) (1 + 2 * FP L 3) := by
  have hA := evod_FF (L := L) 2
  have hB := evod_FF (L := L) 0
  have hC := evod_FF (L := L) 1
  have hE := evod_FF (L := L) 3
  norm_num at hA hB hC hE
  simp only [map_add, map_mul, map_one, map_ofNat]
  exact ⟨hA, hB, hC, hE⟩

/-- **Theorem 4.7 for `V`** (in closed form). -/
theorem V_hypertranscendental {V : PowerSeries L} (h : IsClosedV V) : Hypertranscendental V := by
  refine ht_of_even formsV ?_
  obtain ⟨hA, hB, hC, hE⟩ := evod_letters (L := L)
  have h1 := congrArg evod h
  rw [map_LV, map_RV, hA, hB, hC, hE, evod_X, LV_split _ _ _ _ _ om_sq, RV_split _ _ _ _ _ _ om_sq] at h1
  have h2 := even_of_closed h1
  rw [XV_eq, ← GV_eq] at h2
  exact h2

/-- **Theorem 4.7 for `U`** (in closed form). -/
theorem U_hypertranscendental {U : PowerSeries L} (h : IsClosedU U) : Hypertranscendental U := by
  refine ht_of_even formsU ?_
  obtain ⟨hA, hB, hC, hE⟩ := evod_letters (L := L)
  have h1 := congrArg evod h
  rw [map_LU, map_RU, hA, hB, hC, hE, evod_X, LU_split _ _ _ _ _ om_sq, RU_split _ _ _ _ _ _ om_sq] at h1
  have h2 := even_of_closed h1
  rw [XU_eq, ← GU_eq] at h2
  exact h2

/-- The closed forms define power series. -/
lemma exists_quot {d n : PowerSeries L} (hd : PowerSeries.constantCoeff d ≠ 0)
    (hn : PowerSeries.constantCoeff n = 0) : ∃ H : PowerSeries L, x * d * H = n := by
  obtain ⟨m, rfl⟩ := PowerSeries.X_dvd_iff.2 hn
  exact ⟨d⁻¹ * m, by rw [mul_assoc, ← mul_assoc d, PowerSeries.mul_inv_cancel _ hd, one_mul]⟩

lemma const_dbl (f : PowerSeries L) : PowerSeries.constantCoeff (dbl f) = PowerSeries.constantCoeff f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, dbl, PowerSeries.coeff_mk]; simp

lemma const_letters : PowerSeries.constantCoeff (Ax L) = 1 ∧ PowerSeries.constantCoeff (Cx L) = 1 ∧
    PowerSeries.constantCoeff (Ex L) = 1 := by
  have h : ∀ e : ℕ, 1 ≤ e → PowerSeries.constantCoeff (FF (2 : L) ((e : ℤ) - 1)) = 1 := by
    intro e he
    rw [FF_eq, map_add, map_mul, FP_const e he, mul_zero, add_zero, map_one]
  have hA := h 2 (by omega)
  have hC := h 1 (by omega)
  have hE := h 3 (by omega)
  norm_num at hA hC hE
  exact ⟨(const_dbl _).trans hA, (const_dbl _).trans hC, (const_dbl _).trans hE⟩

theorem closedV_exists : ∃ V : PowerSeries L, IsClosedV V := by
  obtain ⟨hA, hC, hE⟩ := const_letters (L := L)
  obtain ⟨H, hH⟩ := exists_quot (L := L) (d := Cx L * ((2 - x ^ 2) * Ax L + x ^ 2 * Bx L) ^ 2)
    (n := (1 + x) ^ 2 * NVp x (Ax L) (Bx L) (Cx L) (Ex L)) (by simp [hA, hC, map_ofNat])
    (by rw [map_mul, map_NVp, hA, hC, hE, PowerSeries.constantCoeff_X]; unfold NVp R1p; ring)
  exact ⟨H, by rw [IsClosedV, RV, ← hH, LV]; ring⟩

theorem closedU_exists : ∃ U : PowerSeries L, IsClosedU U := by
  obtain ⟨hA, hC, hE⟩ := const_letters (L := L)
  obtain ⟨H, hH⟩ := exists_quot (L := L) (d := Cx L * ((2 + x ^ 2 - 2 * (x ^ 2) ^ 2) * Ax L + x ^ 2 * Bx L) ^ 2)
    (n := (1 + x) ^ 2 * NUp x (Ax L) (Bx L) (Cx L) (Ex L)) (by simp [hA, hC, map_ofNat])
    (by rw [map_mul, map_NUp, hA, hC, hE, PowerSeries.constantCoeff_X]; unfold NUp R1p; ring)
  exact ⟨H, by rw [IsClosedU, RU, ← hH, LU]; ring⟩

end Main

end

end HT
#print axioms HT.U_hypertranscendental
#print axioms HT.V_hypertranscendental
#print axioms HT.closedU_exists
#print axioms HT.closedV_exists
