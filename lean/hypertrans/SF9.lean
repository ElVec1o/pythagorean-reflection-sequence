import SF8
import SF3
import HTForms

/-!
# SF9: the closed forms of `U = W(x, x²)` and `V = W(x, 1)`
-/

namespace HT

open PowerSeries

noncomputable section

set_option linter.unusedSectionVars false

section Poly
variable {R : Type*} [CommRing R]

lemma RHSF_U (x a p e c : R) :
    RHSF x (x ^ 2) a p e c = (1 - x ^ 2) ^ 2 * NUp x a (a - 2 * p) c e := by
  unfold RHSF NUp R1p; ring

lemma RHSF_V (x a p e c : R) : RHSF x 1 a p e c = (1 - x ^ 2) ^ 2 * NVp x a (a - 2 * p) c e := by
  unfold RHSF NVp R1p; ring

end Poly

variable {A : Type*} [CommRing A]

lemma one_sub_X_ne [Nontrivial A] : (1 - X : PowerSeries A) ≠ 0 := by
  intro h
  have := congrArg constantCoeff h
  simp at this

lemma ladder_vals : (ladderF A).a 0 = dbl (FF 2 1) ∧ (ladderF A).b 0 = dbl (FF 2 2) ∧
    (ladderF A).C = dbl (FF 2 0) ∧ (ladderF A).a 0 - 2 * (ladderF A).p 0 = dbl (FF 2 (-1)) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  have h := ladderF_B (A := A)
  have h1 : (ladderF A).a 0 = dblHom A (FF 2 1) := rfl
  have h2 : dbl (FF (2 : A) (-1)) = dblHom A (FF 2 (-1)) := rfl
  rw [h1, h2]; linear_combination h

/-- **The closed form of `U`.** -/
theorem closedU_arr (A : Type*) [CommRing A] [IsDomain A] [CharZero A] :
    LU X (dbl (FF (2 : A) 1)) (dbl (FF 2 (-1))) (dbl (FF 2 0)) (diagφ A Warr) =
      RU X (dbl (FF (2 : A) 1)) (dbl (FF 2 (-1))) (dbl (FF 2 0)) (dbl (FF 2 2)) := by
  have h := (diagTr A).master (ladderF A)
  obtain ⟨ha, hb, hc, hB⟩ := ladder_vals (A := A)
  change 4 * X * (1 - X) ^ 2 * _ * _ ^ 2 * diagφ A Warr = _ at h
  rw [show (diagTr A).y = X ^ 2 from rfl, RHSF_U] at h
  rw [← ha, ← hb, ← hc, ← hB, LU, RU]
  apply mul_left_cancel₀ (pow_ne_zero 2 (one_sub_X_ne (A := A)))
  linear_combination h

/-! ### `y = 1` -/

section V
variable (L : Type*) [Field L] [CharZero L]

/-- `∑_n (∑_m W n m) x^n`; the inner sums are finite. -/
def Vser : PowerSeries L := PowerSeries.mk fun n => ((∑ m ∈ Finset.range (n + 2), Warr n m : ℤ) : L)

variable (hW : ∀ n m, n + 2 ≤ m → Warr n m = 0)

/-- `W` in `L[y]⟦x⟧`. -/
def Wpoly : PowerSeries (Polynomial L) :=
  PowerSeries.mk fun n => ∑ m ∈ Finset.range (n + 2), Polynomial.C ((Warr n m : ℤ) : L) * Polynomial.X ^ m

/-- `L[y]⟦x⟧ → L⟦y⟧⟦x⟧`. -/
def iotaP : PowerSeries (Polynomial L) →+* PowerSeries (PowerSeries L) :=
  PowerSeries.map (Polynomial.coeToPowerSeries.ringHom)

lemma iotaP_inj : Function.Injective (iotaP L) := by
  intro f g h
  ext1 n
  have := congrArg (coeff n) h
  simp only [iotaP, coeff_map] at this
  exact Polynomial.coe_injective L this

include hW in
lemma iotaP_W : iotaP L (Wpoly L) = (genTr L).φ Warr := by
  ext n m
  simp only [iotaP, Wpoly, coeff_map, coeff_mk, genTr]
  rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [hW n m (by simpa using h), Int.cast_zero]

lemma map_dF {R S : Type*} [CommRing R] [CommRing S] (i : R →+* S) (m : ℤ) :
    PowerSeries.map i (dbl (FF 2 m)) = dbl (FF 2 m) := by
  rw [map_dbl, map_FF, map_ofNat]

lemma map_TT {R S : Type*} [CommRing R] [CommRing S] (i : R →+* S) (m : ℕ) :
    PowerSeries.map i (TT R m) = TT S m := by
  simp [TT, map_qsum, map_qinv, map_ofNat]

lemma map_p0 {R S : Type*} [CommRing R] [CommRing S] (i : R →+* S) :
    PowerSeries.map i ((ladderF R).p 0) = (ladderF S).p 0 := by
  change PowerSeries.map i (Q R ^ 0 * dbl (TT R 1)) = Q S ^ 0 * dbl (TT S 1)
  rw [map_mul, map_dbl, map_TT]; simp

lemma map_RHSF {R S : Type*} [CommRing R] [CommRing S] (i : R →+* S) (x y a p e c : R) :
    i (RHSF x y a p e c) = RHSF (i x) (i y) (i a) (i p) (i e) (i c) := by
  simp only [RHSF, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]

include hW in
/-- The scalar formula in `L[y]⟦x⟧`. -/
lemma master_poly : 4 * X * (1 - X) ^ 2 * (ladderF (Polynomial L)).C *
    ((1 - X ^ 2 * PowerSeries.C Polynomial.X) * (ladderF (Polynomial L)).a 0 -
      X ^ 2 * ((ladderF (Polynomial L)).p 0 - (ladderF (Polynomial L)).a 0)) ^ 2 * Wpoly L =
    RHSF X (PowerSeries.C Polynomial.X) ((ladderF (Polynomial L)).a 0) ((ladderF (Polynomial L)).p 0)
      ((ladderF (Polynomial L)).b 0) (ladderF (Polynomial L)).C := by
  have : CharZero (PowerSeries L) := charZero_of_injective_algebraMap (R := L) (A := PowerSeries L)
    PowerSeries.C_injective
  apply iotaP_inj L
  have h := (genTr L).master (ladderF (PowerSeries L))
  have ha : iotaP L ((ladderF (Polynomial L)).a 0) = (ladderF (PowerSeries L)).a 0 := map_dF _ _
  have hb : iotaP L ((ladderF (Polynomial L)).b 0) = (ladderF (PowerSeries L)).b 0 := map_dF _ _
  have hc : iotaP L (ladderF (Polynomial L)).C = (ladderF (PowerSeries L)).C := map_dF _ _
  have hp : iotaP L ((ladderF (Polynomial L)).p 0) = (ladderF (PowerSeries L)).p 0 := map_p0 _
  have hx : iotaP L X = X := PowerSeries.map_X _
  have hy : iotaP L (PowerSeries.C Polynomial.X) = (genTr L).y := by
    rw [iotaP, PowerSeries.map_C]
    change PowerSeries.C ((Polynomial.X : Polynomial L) : PowerSeries L) = PowerSeries.C X
    rw [Polynomial.coe_X]
  rw [map_RHSF]
  simp only [map_mul, map_sub, map_pow, map_ofNat, map_one]
  rw [ha, hb, hc, hp, hx, hy, iotaP_W L hW]
  exact h

include hW in
/-- **The closed form of `V = W(x, 1)`.** -/
theorem closedV_arr :
    LV X (dbl (FF (2 : L) 1)) (dbl (FF 2 (-1))) (dbl (FF 2 0)) (Vser L) =
      RV X (dbl (FF (2 : L) 1)) (dbl (FF 2 (-1))) (dbl (FF 2 0)) (dbl (FF 2 2)) := by
  let e : PowerSeries (Polynomial L) →+* PowerSeries L := PowerSeries.map (Polynomial.evalRingHom 1)
  have h := congrArg e (master_poly L hW)
  have ha : e ((ladderF (Polynomial L)).a 0) = (ladderF L).a 0 := map_dF _ _
  have hb : e ((ladderF (Polynomial L)).b 0) = (ladderF L).b 0 := map_dF _ _
  have hc : e (ladderF (Polynomial L)).C = (ladderF L).C := map_dF _ _
  have hp : e ((ladderF (Polynomial L)).p 0) = (ladderF L).p 0 := map_p0 _
  have hx : e X = X := PowerSeries.map_X _
  have hy : e (PowerSeries.C Polynomial.X) = 1 := by
    change PowerSeries.map _ _ = _
    rw [PowerSeries.map_C]; simp
  have hw : e (Wpoly L) = Vser L := by
    ext n
    change coeff n (PowerSeries.map _ _) = _
    rw [coeff_map, Wpoly, Vser, coeff_mk, coeff_mk, map_sum, Int.cast_sum]
    exact Finset.sum_congr rfl fun m _ => by simp
  rw [map_RHSF] at h
  simp only [map_mul, map_sub, map_pow, map_ofNat, map_one] at h
  rw [ha, hb, hc, hp, hx, hy, hw, RHSF_V] at h
  obtain ⟨ha', hb', hc', hB⟩ := ladder_vals (A := L)
  rw [← ha', ← hb', ← hc', ← hB, LV, RV]
  apply mul_left_cancel₀ (pow_ne_zero 2 (one_sub_X_ne (A := L)))
  linear_combination h

end V

end

end HT
#print axioms HT.closedU_arr
#print axioms HT.closedV_arr
