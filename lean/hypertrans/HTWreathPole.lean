import HTWreathLoc

/-!
# Proposition 5.10 (`prop:residue`): the pole of the closed form at a root of unity of odd order

Everything regular is lifted to `XReg c = W⟦s⟧[ω]`, `ω² = c + s`.
-/

namespace HT

open LaurentSeries Filter

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {W : Type*} [CommRing W]

/-- Reduction modulo `b`. -/
def redh (b c : W) : XReg c →+* XReg (mkQ b c) := qmap (PowerSeries.map (mkQ b)) (by simp)

/-- `κ x^e` in `W⟦s⟧[ω]`. -/
def tt (c k : W) (e : ℕ) : XReg c := ⟨PowerSeries.C k, 0⟩ * ⟨0, 1⟩ ^ e

/-- The truncated sum `∑_{j<L} f_j (κ x^e)^j`. -/
def SS (c k : W) (e L : ℕ) (f : PowerSeries (PowerSeries W)) : XReg c :=
  EN (algebraMap (PowerSeries W) (XReg c)) (tt c k e) L f

lemma redh_k (b c k : W) : redh b c ⟨PowerSeries.C k, 0⟩ = kR b c k := by
  ext1
  · exact PowerSeries.map_C _ _
  · exact map_zero _

lemma redh_x (b c : W) : redh b c ⟨0, 1⟩ = xR b c := by
  ext1
  · exact map_zero _
  · exact map_one _

lemma redh_SS (b c k : W) (e L : ℕ) (f : PowerSeries (PowerSeries W)) :
    redh b c (SS c k e L f) = EN (redX b c) (tK b c k e) L f := by
  rw [SS, EN_map]
  have h1 : (redh b c).comp (algebraMap (PowerSeries W) (XReg c)) = redX b c := by
    ext1 g
    ext1
    · rfl
    · exact map_zero _
  have h2 : redh b c (tt c k e) = tK b c k e := by
    rw [tt, map_mul, map_pow, redh_k, redh_x]; rfl
  rw [h1, h2]

lemma tK_pow (b c k : W) (e n : ℕ) : tK b c k e ^ n = kR b c (k ^ n) * xR b c ^ (e * n) := by
  rw [← kR_pow, pow_mul]; exact mul_pow _ _ _

lemma tK_pow_zero {b c k : W} (e : ℕ) {n : ℕ} (h : b ∣ k ^ n) : tK b c k e ^ n = 0 := by
  rw [tK_pow, kR_eq_zero h, zero_mul]

/-- Units of `W⟦s⟧[ω]` are stable under multiples of `κ`, `π ∣ κ`. -/
lemma isUnit_add_k [IsDomain W] (B : RootPlace W W) {c k : W} (hk : B.π ∣ k) {a : XReg c} (ha : IsUnit a)
    (y : XReg c) : IsUnit (a + ⟨PowerSeries.C k, 0⟩ * y) := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, PowerSeries.isUnit_iff_constantCoeff, B.isUnit_iff] at ha ⊢
  intro h
  apply ha
  have e : PowerSeries.constantCoeff (QuadraticAlgebra.norm a) =
      PowerSeries.constantCoeff (QuadraticAlgebra.norm (a + ⟨PowerSeries.C k, 0⟩ * y)) -
      k * PowerSeries.constantCoeff (2 * a.re * y.re + PowerSeries.C k * y.re * y.re -
        (PowerSeries.C c + PowerSeries.X) * (2 * a.im * y.im + PowerSeries.C k * y.im * y.im)) := by
    simp only [QuadraticAlgebra.norm_def, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, map_add, map_sub, map_mul,
      PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, map_ofNat, map_zero]
    ring
  rw [e]
  exact h.sub (hk.mul_right _)

lemma isUnit_one_sub_x {c : W} (hc : IsUnit (1 - c)) : IsUnit (1 - (⟨0, 1⟩ : XReg c) ^ 2) := by
  have h1 : (1 : XReg c) - ⟨0, 1⟩ ^ 2 = algebraMap _ _ (1 - (PowerSeries.C c + PowerSeries.X)) := by
    ext1
    · simp [sq, QuadraticAlgebra.re_one, QuadraticAlgebra.algebraMap_re]
    · simp [sq, QuadraticAlgebra.im_one, QuadraticAlgebra.algebraMap_im]
  rw [h1]
  refine IsUnit.map _ ?_
  rw [PowerSeries.isUnit_iff_constantCoeff]
  simpa using hc

lemma sS_const {c k : W} {e L : ℕ} (hL : L ≠ 0) {f : PowerSeries (PowerSeries W)}
    (hf : PowerSeries.coeff 0 f = 1) : ∃ y, SS c k e L f = 1 + ⟨PowerSeries.C k, 0⟩ * y := by
  obtain ⟨y, hy⟩ := EN_const (algebraMap (PowerSeries W) (XReg c)) (tt c k e) hL f
  refine ⟨⟨0, 1⟩ ^ e * y, ?_⟩
  rw [SS, hy, hf, map_one, tt, mul_assoc]

lemma coeff_iota {A : Type*} [CommRing A] {c : A} (z z' : XReg c) :
    (∀ j : ℕ, 1 < j → (iotaX c z + sinv c * iotaX c z').re.coeff (-(j : ℤ)) = 0) ∧
      (iotaX c z + sinv c * iotaX c z').re.coeff (-1) = PowerSeries.constantCoeff z'.re := by
  have h : (iotaX c z + sinv c * iotaX c z').re = HahnSeries.ofPowerSeries ℤ A z.re +
      HahnSeries.single (-1) 1 * HahnSeries.ofPowerSeries ℤ A z'.re := by
    rw [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul]
    change _ + (HahnSeries.single (-1) 1 * _ + _ * 0 * _) = _
    rw [mul_zero, zero_mul, add_zero]
    rfl
  have h2 : ∀ (f : PowerSeries A) (n : ℤ), n < 0 → (HahnSeries.ofPowerSeries ℤ A f).coeff n = 0 := by
    intro f n hn
    rw [PowerSeries.coeff_coe, if_pos hn]
  have h3 : ∀ (f : PowerSeries A) (n : ℤ), (HahnSeries.single (-1) (1 : A) *
      HahnSeries.ofPowerSeries ℤ A f).coeff n = (HahnSeries.ofPowerSeries ℤ A f).coeff (n + 1) := by
    intro f n
    have := HahnSeries.coeff_single_mul_add (r := (1 : A)) (x := HahnSeries.ofPowerSeries ℤ A f)
      (a := n + 1) (b := (-1 : ℤ))
    rwa [one_mul, add_neg_cancel_right] at this
  rw [h]
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [HahnSeries.coeff_add, h3, h2 _ _ (by omega), h2 _ _ (by omega), add_zero]
  · rw [HahnSeries.coeff_add, h3, h2 _ _ (by omega), zero_add, neg_add_cancel, PowerSeries.coeff_coe,
      if_neg (by omega)]
    simp

end

end HT

#print axioms HT.isUnit_add_k
#print axioms HT.coeff_iota
