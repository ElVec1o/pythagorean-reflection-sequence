import SF2
import HTFm
import HTNil

/-!
# SF3: the ladder relations between the series `F_m`

`Ladder A` lists the relations; `ladderF` is the ladder made of `F_m(x²)` and
`T_m = (1-q) ∑ (-2(1-q))^k q^{k²+mk}/(q;q)_{2k+1}`.
-/

namespace HT

open PowerSeries

noncomputable section

section T
variable {R : Type*} [CommRing R]

/-- `T_m`. -/
def TT (R : Type*) [CommRing R] (m : ℕ) : PowerSeries R :=
  (1 - X) * qsum fun k => (-2 * (1 - X)) ^ k * X ^ (k ^ 2 + m * k) * qinv R (2 * k + 1)

lemma TT_dvd (m k : ℕ) : X ^ k ∣ (-2 * (1 - X)) ^ k * X ^ (k ^ 2 + m * k) * qinv R (2 * k + 1) := by
  refine ((pow_dvd_pow _ ?_).mul_left _).mul_right _
  nlinarith [Nat.zero_le (m * k), Nat.le_self_pow two_ne_zero k]

lemma rF_nat (m k : ℕ) : rF R (m : ℤ) k =
    (-1) ^ k * (1 - X) ^ k * X ^ (k ^ 2 + m * k) * qinv R (2 * k) := by
  rw [rF]; congr 2

lemma FF_nat (m : ℕ) : FF (2 : R) (m : ℤ) = qsum fun k => PowerSeries.C (2 ^ k) * rF R (m : ℤ) k := by
  have h : ∀ k, X ^ k ∣ PowerSeries.C (2 ^ k) * rF R (m : ℤ) k := by
    intro k
    rw [rF_nat]
    refine (((pow_dvd_pow _ ?_).mul_left _).mul_right _).mul_left _
    nlinarith [Nat.zero_le (m * k), Nat.le_self_pow two_ne_zero k]
  rw [qsum_succ h, FF, qsum_mul_left fun l => (rF_dvd (by omega) l).mul_left _]
  simp only [pow_zero, map_one, one_mul]
  congr 1
  exact qsum_congr fun k => by rw [pow_succ', map_mul]; ring

/-- (L2) -/
lemma TT_sub (m : ℕ) : TT R m - X * TT R (m + 2) = (1 - X) * FF (2 : R) (m : ℤ) := by
  rw [TT, TT, FF_nat, mul_left_comm, ← mul_sub, qsum_mul_left (TT_dvd _),
    ← qsum_sub (TT_dvd m) fun k => (TT_dvd (m + 2) k).mul_left _]
  congr 1
  refine qsum_congr fun k => ?_
  rw [rF_nat, ← qinv_succ (2 * k), map_pow, map_ofNat, mul_pow, neg_pow]
  ring

/-- (L1), with `m = e - 1`. -/
lemma FF_sub (e : ℕ) : FF (2 : R) ((e : ℤ) + 1) - FF (2 : R) ((e : ℤ) - 1) = 2 * X ^ e * TT R (e + 1) := by
  have h1 : ∀ m : ℤ, -1 ≤ m → ∀ l, X ^ l ∣ PowerSeries.C ((2 : R) ^ l) * rF R m (l + 1) :=
    fun m hm l => (rF_dvd hm l).mul_left _
  rw [FF, FF, rF_zero, rF_zero, add_sub_add_left_eq_sub, ← mul_sub,
    ← qsum_sub (h1 _ (by omega)) (h1 _ (by omega)), TT, map_ofNat, mul_assoc]
  congr 1
  rw [← mul_assoc, qsum_mul_left (TT_dvd _)]
  refine qsum_congr fun l => ?_
  have e1 : ((((l + 1 : ℕ) : ℤ)) ^ 2 + ((e : ℤ) - 1) * ((l + 1 : ℕ) : ℤ)).toNat = e + (l ^ 2 + (e + 1) * l) := by
    rw [show ((((l + 1 : ℕ) : ℤ)) ^ 2 + ((e : ℤ) - 1) * ((l + 1 : ℕ) : ℤ)) =
      ((e + (l ^ 2 + (e + 1) * l) : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
  have e2 : ((((l + 1 : ℕ) : ℤ)) ^ 2 + ((e : ℤ) + 1) * ((l + 1 : ℕ) : ℤ)).toNat =
      e + (l ^ 2 + (e + 1) * l) + (2 * l + 1 + 1) := by
    rw [show ((((l + 1 : ℕ) : ℤ)) ^ 2 + ((e : ℤ) + 1) * ((l + 1 : ℕ) : ℤ)) =
      ((e + (l ^ 2 + (e + 1) * l) + (2 * l + 1 + 1) : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
  rw [rF, rF, e1, e2, show 2 * (l + 1) = 2 * l + 1 + 1 by ring, ← qinv_succ (2 * l + 1), map_pow, map_ofNat,
    mul_pow, neg_pow (2 : PowerSeries R) l]
  ring

end T

section Dbl
variable {A : Type*} [CommRing A]

lemma dbl_mul (f g : PowerSeries A) : dbl (f * g) = dbl f * dbl g := by
  apply evod_injective
  rw [map_mul, evod_dbl, evod_dbl, evod_dbl]
  ext1 <;> simp

/-- `f ↦ f(x²)`. -/
def dblHom (A : Type*) [CommRing A] : PowerSeries A →+* PowerSeries A where
  toFun := dbl
  map_one' := evod_injective (by rw [evod_dbl, map_one]; rfl)
  map_mul' := dbl_mul
  map_zero' := by ext n; simp [dbl]
  map_add' f g := by ext n; simp only [dbl, coeff_mk, map_add]; split_ifs <;> simp

lemma dblHom_X : dblHom A X = Q A := by
  ext n
  change coeff n (dbl X) = _
  rw [dbl, coeff_mk, coeff_X, coeff_X_pow]
  split_ifs <;> first | rfl | omega

lemma const_dblHom (f : PowerSeries A) : constantCoeff (dblHom A f) = constantCoeff f := by
  change constantCoeff (dbl f) = _
  rw [← coeff_zero_eq_constantCoeff_apply, dbl, coeff_mk]; simp

lemma FF_const (m : ℕ) : constantCoeff (FF (2 : A) (m : ℤ)) = 1 := by
  rw [FF_nat, ← coeff_zero_eq_constantCoeff_apply, qsum, coeff_mk]
  simp [rF_nat, qinv]

/-- The ladder of the series `F_m(x²)`. -/
def ladderF (A : Type*) [CommRing A] : Ladder A where
  p s := Q A ^ s * dblHom A (TT A (2 * s + 1))
  h s := Q A ^ s * dblHom A (TT A (2 * s + 3))
  a s := dblHom A (FF 2 ((2 * s + 1 : ℕ) : ℤ))
  r s := Q A ^ (s + 1) * dblHom A (TT A (2 * s + 2))
  b s := dblHom A (FF 2 ((2 * s + 2 : ℕ) : ℤ))
  C := dblHom A (FF 2 0)
  hh s := by rw [pow_succ, show 2 * (s + 1) + 1 = 2 * s + 3 by ring]; ring
  hp s := by
    have := congrArg (dblHom A) (TT_sub (R := A) (2 * s + 1))
    simp only [map_sub, map_mul, map_one, dblHom_X] at this
    rw [show 2 * (s + 1) + 1 = 2 * s + 1 + 2 by ring, pow_succ]
    linear_combination Q A ^ s * this
  ha s := by
    have := congrArg (dblHom A) (FF_sub (R := A) (2 * s + 2))
    simp only [map_sub, map_mul, map_pow, map_ofNat, dblHom_X] at this
    rw [show (((2 * s + 2 : ℕ) : ℤ) + 1) = ((2 * (s + 1) + 1 : ℕ) : ℤ) by push_cast; ring,
      show (((2 * s + 2 : ℕ) : ℤ) - 1) = ((2 * s + 1 : ℕ) : ℤ) by push_cast; ring] at this
    rw [show 2 * (s + 1) + 1 = 2 * s + 2 + 1 by ring] at this ⊢
    linear_combination this
  hr s := by
    have := congrArg (dblHom A) (TT_sub (R := A) (2 * s + 2))
    simp only [map_sub, map_mul, map_one, dblHom_X] at this
    rw [show 2 * (s + 1) + 2 = 2 * s + 2 + 2 by ring, pow_succ _ (s + 1)]
    linear_combination Q A ^ (s + 1) * this
  hb s := by
    have := congrArg (dblHom A) (FF_sub (R := A) (2 * s + 3))
    simp only [map_sub, map_mul, map_pow, map_ofNat, dblHom_X] at this
    rw [show (((2 * s + 3 : ℕ) : ℤ) + 1) = ((2 * (s + 1) + 2 : ℕ) : ℤ) by push_cast; ring,
      show (((2 * s + 3 : ℕ) : ℤ) - 1) = ((2 * s + 2 : ℕ) : ℤ) by push_cast; ring] at this
    rw [show 2 * (s + 1) + 2 = 2 * s + 3 + 1 by ring] at this ⊢
    linear_combination this
  hC := by
    have := congrArg (dblHom A) (FF_sub (R := A) 1)
    simp only [map_sub, map_mul, map_pow, map_ofNat, dblHom_X] at this
    norm_num at this ⊢
    linear_combination -this
  dp s := dvd_mul_right _ _
  dh s := dvd_mul_right _ _
  dr s := (pow_dvd_pow _ (Nat.le_succ s)).mul_right _
  ca := by rw [const_dblHom, FF_const]
  cC := by rw [const_dblHom]; exact_mod_cast FF_const (A := A) 0

/-- `A - B = 2 p_0`. -/
lemma ladderF_B : dblHom A (FF 2 1) - dblHom A (FF 2 (-1)) = 2 * (ladderF A).p 0 := by
  have := congrArg (dblHom A) (FF_sub (R := A) 0)
  simp only [map_sub, map_mul, map_pow, map_ofNat, dblHom_X] at this
  norm_num [ladderF] at this ⊢
  linear_combination this

end Dbl

end

end HT
#print axioms HT.ladderF
#print axioms HT.ladderF_B
