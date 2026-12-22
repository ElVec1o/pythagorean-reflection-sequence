import HTUN2

/-!
# HTUN3: differentiation in the parameter, and the closed differential system

`Der B` is an additive map `d : B → B` with the Leibniz rule (in the application `d = α d/dt` on `K⟦t⟧`).
Given `p : Par B` with `d a = a` and `1 - a` a unit, `δ` (coefficientwise `d` on `B⟦X⟧`) satisfies
`δ S = C`, and we derive the system `D1`-`D5` from `I1`, `I2'`.
-/

namespace HT.UN

open PowerSeries Finset

noncomputable section

structure Der (B : Type*) [CommRing B] where
  d : B →+ B
  leib : ∀ x y, d (x * y) = d x * y + x * d y

namespace Der

variable {B : Type*} [CommRing B] (D : Der B)

theorem d_one : D.d 1 = 0 := by
  have := D.leib 1 1
  rw [mul_one] at this
  linear_combination -this

theorem d_natCast (n : ℕ) : D.d (n : B) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, map_add, ih, d_one, add_zero]

theorem d_natCast_mul (n : ℕ) (x : B) : D.d ((n : B) * x) = (n : B) * D.d x := by
  rw [D.leib, d_natCast, zero_mul, zero_add]

theorem d_ofNat_mul (n : ℕ) [n.AtLeastTwo] (x : B) :
    D.d ((OfNat.ofNat n : B) * x) = (OfNat.ofNat n : B) * D.d x := by
  have := D.d_natCast_mul n x
  simpa using this

theorem d_pow_of {x c : B} (hx : D.d x = c * x) (k : ℕ) : D.d (x ^ k) = (k : B) * c * x ^ k := by
  induction k with
  | zero => simp [d_one]
  | succ k ih => rw [pow_succ, D.leib, ih, hx]; push_cast; ring

end Der

/-! ### The parameter identities -/

section Param

variable {B : Type*} [CommRing B] [IsDomain B] [CharZero B] (D : Der B) (p : Par B)
  (hda : D.d p.a = p.a) (hu : IsUnit (1 - p.a))
include hda hu

theorem Par.d_b : D.d p.b = -p.b := by
  have H := D.leib p.a p.b
  rw [p.hab, D.d_one, hda] at H
  linear_combination p.b * H.symm + (-(D.d p.b + p.b)) * p.hab

theorem Par.d_c0 : D.d p.c0 = p.c1 := by
  have e1 := D.leib (2 * p.c0) (1 - p.a)
  have e2 := D.d_ofNat_mul 2 p.c0
  have e3 : D.d (1 - p.a) = -p.a := by rw [map_sub, D.d_one, hda]; ring
  have e4 : D.d (1 + p.a) = p.a := by rw [map_add, D.d_one, hda]; ring
  have H := congrArg D.d p.h0
  rw [e1, e4, e2, e3] at H
  have hne : (2 * (1 - p.a) ^ 2 : B) ≠ 0 :=
    mul_ne_zero two_ne_zero (pow_ne_zero 2 hu.ne_zero)
  apply mul_left_cancel₀ hne
  linear_combination (1 - p.a) * H + p.a * p.h0 - 2 * p.h1

theorem Par.d_c1_aux : D.d p.c1 * (1 - p.a) = p.c1 * (1 + p.a) := by
  have e1 := D.leib p.c1 ((1 - p.a) ^ 2)
  have e3 : D.d (1 - p.a) = -p.a := by rw [map_sub, D.d_one, hda]; ring
  have e5 : D.d ((1 - p.a) ^ 2) = 2 * (1 - p.a) * (-p.a) := by
    rw [pow_two, D.leib, e3]; ring
  have H := congrArg D.d p.h1
  rw [e1, e5, hda] at H
  apply mul_left_cancel₀ hu.ne_zero
  linear_combination H - p.h1

theorem Par.d_c1 : D.d p.c1 = 2 * p.c0 * p.c1 := by
  have h := Par.d_c1_aux D p hda hu
  apply mul_right_cancel₀ hu.ne_zero
  linear_combination h - p.c1 * p.h0

theorem Par.d2_c1 : D.d (D.d p.c1) = 6 * p.c1 ^ 2 + p.c1 := by
  have h := Par.d_c1_aux D p hda hu
  have e1 := D.leib (D.d p.c1) (1 - p.a)
  have e3 : D.d (1 - p.a) = -p.a := by rw [map_sub, D.d_one, hda]; ring
  have e4 := D.leib p.c1 (1 + p.a)
  have e5 : D.d (1 + p.a) = p.a := by rw [map_add, D.d_one, hda]; ring
  have H := congrArg D.d h
  rw [e1, e4, e3, e5] at H
  apply mul_left_cancel₀ (pow_ne_zero 2 hu.ne_zero)
  linear_combination (1 - p.a) * H + (1 + 2 * p.a) * h - 6 * p.c1 * p.h1

theorem Par.d_e (k : ℕ) : D.d (p.e k) = (k : B) * p.o k := by
  have h1 := D.d_pow_of (show D.d p.a = 1 * p.a by rw [one_mul]; exact hda) k
  have h2 := D.d_pow_of (show D.d p.b = (-1) * p.b by rw [neg_one_mul]; exact Par.d_b D p hda hu) k
  unfold Par.e Par.o
  rw [map_add, h1, h2]; ring

theorem Par.d_o (k : ℕ) : D.d (p.o k) = (k : B) * p.e k := by
  have h1 := D.d_pow_of (show D.d p.a = 1 * p.a by rw [one_mul]; exact hda) k
  have h2 := D.d_pow_of (show D.d p.b = (-1) * p.b by rw [neg_one_mul]; exact Par.d_b D p hda hu) k
  unfold Par.e Par.o
  rw [map_sub, h1, h2]; ring

end Param

/-! ### `δ` on series -/

section Series

variable {B : Type*} [CommRing B] (D : Der B)

/-- coefficientwise `d` -/
def dser (F : B⟦X⟧) : B⟦X⟧ := PowerSeries.mk fun n => D.d (coeff n F)

theorem coeff_dser (F : B⟦X⟧) (n : ℕ) : coeff n (dser D F) = D.d (coeff n F) := by
  simp [dser, coeff_mk]

theorem dser_add (F G : B⟦X⟧) : dser D (F + G) = dser D F + dser D G := by
  ext n; simp [coeff_dser]

theorem dser_sub (F G : B⟦X⟧) : dser D (F - G) = dser D F - dser D G := by
  ext n; simp [coeff_dser]

theorem dser_mul (F G : B⟦X⟧) : dser D (F * G) = dser D F * G + F * dser D G := by
  ext n
  rw [coeff_dser, coeff_mul, map_add, coeff_mul, coeff_mul, map_sum]
  simp only [coeff_dser, D.leib]
  rw [← Finset.sum_add_distrib]

theorem dser_C (b : B) : dser D (C b) = C (D.d b) := by
  ext n
  rw [coeff_dser, coeff_C, coeff_C]
  split_ifs <;> simp

theorem dser_ofNat_mul (n : ℕ) [n.AtLeastTwo] (F : B⟦X⟧) :
    dser D ((OfNat.ofNat n : B⟦X⟧) * F) = (OfNat.ofNat n : B⟦X⟧) * dser D F := by
  have h : (OfNat.ofNat n : B⟦X⟧) = C (OfNat.ofNat n : B) := (map_ofNat C n).symm
  ext m
  rw [h, coeff_dser, coeff_C_mul, coeff_C_mul, coeff_dser, D.d_ofNat_mul]

theorem dser_sq (F : B⟦X⟧) : dser D (F ^ 2) = 2 * F * dser D F := by
  rw [pow_two, dser_mul]; ring

theorem dsum_dser (f : ℕ → ℕ → B) :
    dser D (dsum f) = dsum (fun k n => D.d (f k n)) := by
  ext N
  rw [coeff_dser, dsum, dsum, coeff_mk, coeff_mk, map_sum]

theorem dser_Dq (F : B⟦X⟧) : dser D (Dq F) = Dq (dser D F) := by
  ext n
  rw [coeff_dser, coeff_Dq, coeff_Dq, coeff_dser, D.d_natCast_mul]

theorem dser_Gs : dser D (Gs B) = 0 := by
  rw [Gs, dsum_dser]
  ext N
  simp [dsum, D.d_natCast]

theorem dser_Hs : dser D (Hs B) = 0 := by
  rw [Hs, dser_Dq, dser_Gs]; ext n; simp [coeff_Dq]

theorem dsum_add (f g : ℕ → ℕ → B) : dsum (fun k n => f k n + g k n) = dsum f + dsum g := by
  ext N
  simp [dsum, Finset.sum_add_distrib]

theorem Dq_ofNat_mul (n : ℕ) [n.AtLeastTwo] (F : B⟦X⟧) :
    Dq ((OfNat.ofNat n : B⟦X⟧) * F) = (OfNat.ofNat n : B⟦X⟧) * Dq F := by
  have h : (OfNat.ofNat n : B⟦X⟧) = C (OfNat.ofNat n : B) := (map_ofNat C n).symm
  rw [h, Dq_mul, Dq_C]; ring

end Series

section Numerals
variable {B : Type*} [CommRing B] (D : Der B)

theorem dser_two (F : B⟦X⟧) : dser D (2 * F) = 2 * dser D F := dser_ofNat_mul D 2 F
theorem dser_four (F : B⟦X⟧) : dser D (4 * F) = 4 * dser D F := dser_ofNat_mul D 4 F
theorem dser_six (F : B⟦X⟧) : dser D (6 * F) = 6 * dser D F := dser_ofNat_mul D 6 F
theorem dser_twelve (F : B⟦X⟧) : dser D (12 * F) = 12 * dser D F := dser_ofNat_mul D 12 F
theorem dser_t4 (F : B⟦X⟧) : dser D (24 * F) = 24 * dser D F := dser_ofNat_mul D 24 F
theorem dser_ofNat_const (n : ℕ) [n.AtLeastTwo] : dser D (OfNat.ofNat n : B⟦X⟧) = 0 := by
  rw [← map_ofNat C n, dser_C]
  have : D.d (OfNat.ofNat n : B) = 0 := by simpa using D.d_natCast n
  rw [this]; simp

theorem dser_c2 : dser D (2 : B⟦X⟧) = 0 := dser_ofNat_const D 2
theorem dser_c4 : dser D (4 : B⟦X⟧) = 0 := dser_ofNat_const D 4
theorem dser_c6 : dser D (6 : B⟦X⟧) = 0 := dser_ofNat_const D 6
theorem dser_c12 : dser D (12 : B⟦X⟧) = 0 := dser_ofNat_const D 12
theorem dser_c24 : dser D (24 : B⟦X⟧) = 0 := dser_ofNat_const D 24

theorem Dq_ofNat_const (n : ℕ) [n.AtLeastTwo] : Dq (OfNat.ofNat n : B⟦X⟧) = 0 := by
  rw [← map_ofNat C n, Dq_C]

theorem Dq_c6 : Dq (6 : B⟦X⟧) = 0 := Dq_ofNat_const 6
theorem Dq_c12 : Dq (12 : B⟦X⟧) = 0 := Dq_ofNat_const 12
theorem Dq_c24 : Dq (24 : B⟦X⟧) = 0 := Dq_ofNat_const 24

theorem Dq_two (F : B⟦X⟧) : Dq (2 * F) = 2 * Dq F := Dq_ofNat_mul 2 F
theorem Dq_four (F : B⟦X⟧) : Dq (4 * F) = 4 * Dq F := Dq_ofNat_mul 4 F
theorem Dq_six (F : B⟦X⟧) : Dq (6 * F) = 6 * Dq F := Dq_ofNat_mul 6 F
theorem Dq_twelve (F : B⟦X⟧) : Dq (12 * F) = 12 * Dq F := Dq_ofNat_mul 12 F
theorem Dq_t4 (F : B⟦X⟧) : Dq (24 * F) = 24 * Dq F := Dq_ofNat_mul 24 F
theorem Dq_sq (F : B⟦X⟧) : Dq (F ^ 2) = 2 * F * Dq F := by rw [pow_two, Dq_mul]; ring

end Numerals

/-! ### The closed system -/

section System

variable {B : Type*} [CommRing B] [IsDomain B] [CharZero B] (D : Der B) (p : Par B)
  (hda : D.d p.a = p.a) (hu : IsUnit (1 - p.a))
include hda hu

theorem dser_Ss : dser D (Ss p) = Cs p := by
  rw [Ss, dser_add, dser_C, Par.d_c0 D p hda hu, dsum_dser, Cs]
  simp only [Par.d_o D p hda hu]

theorem Dq_Ss : Dq (Ss p) = dser D (Xs p) := by
  ext N
  rw [coeff_Dq, coeff_dser]
  simp only [Ss, Xs, dsum, map_add, coeff_C, coeff_mk]
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simp
  · rw [if_neg (by omega), zero_add, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨c, hc⟩ := (Nat.mem_divisors.1 hk).1
    have hk0 : 0 < k := Nat.pos_of_mem_divisors hk
    have : N / k = c := by rw [hc]; exact Nat.mul_div_cancel_left c hk0
    rw [this, D.d_natCast_mul, Par.d_e D p hda hu, hc]; push_cast; ring

/-- the second `a`-derivative of the series -/
def C2s : B⟦X⟧ := dser D (Cs p)

theorem dser_C2s : dser D (C2s D p) = 6 * Cs p ^ 2 + Cs p - 24 * Gs B * Cs p - 12 * Hs B := by
  have hI := I2' p
  have e1 : C2s D p = C (D.d p.c1) + dsum fun k _ => (k : B) * ((k : B) * p.o k) := by
    rw [C2s, Cs, dser_add, dser_C, dsum_dser]
    simp only [D.d_natCast_mul, Par.d_e D p hda hu]
  have e2 : dser D (C2s D p) = C (D.d (D.d p.c1))
      + ((dsum fun k _ => (((k : ℕ) : B) ^ 3 - ((k : ℕ) : B)) * p.e k)
        + dsum fun k _ => ((k : ℕ) : B) * p.e k) := by
    rw [e1, dser_add, dser_C, dsum_dser, ← dsum_add]
    congr 2
    funext k n
    rw [D.d_natCast_mul, D.d_natCast_mul, Par.d_o D p hda hu]; ring
  rw [e2, Par.d2_c1 D p hda hu]
  have e3 : (dsum fun k _ => (k : B) * p.e k) = Cs p - C p.c1 := by
    rw [Cs]; ring
  rw [e3]
  have e4 : C (6 * p.c1 ^ 2 + p.c1) = 6 * C (p.c1 ^ 2) + C p.c1 := by
    rw [map_add, map_mul, map_ofNat]
  rw [e4]
  linear_combination (-1) * hI

theorem D1 : 2 * Dq (Ss p) = C2s D p - 2 * Ss p * Cs p := by
  have h := congrArg (dser D) (I1 p)
  simp only [dser_sq, dser_Ss D p hda hu, dser_add, dser_sub, dser_C, dser_two, dser_Gs] at h
  have hd : D.d (p.c0 ^ 2) = D.d p.c1 := by
    rw [pow_two, D.leib, Par.d_c0 D p hda hu, Par.d_c1 D p hda hu]; ring
  rw [hd] at h
  rw [Dq_Ss D p hda hu]
  rw [C2s]
  linear_combination h

theorem D2 : 2 * Dq (Cs p) = 4 * Cs p ^ 2 + Cs p - 24 * Gs B * Cs p - 12 * Hs B
    - 2 * Ss p * C2s D p := by
  have h := congrArg (dser D) (D1 D p hda hu)
  simp only [dser_sub, dser_mul, dser_c2, dser_Dq, dser_Ss D p hda hu] at h
  have e : dser D (C2s D p) = 6 * Cs p ^ 2 + Cs p - 24 * Gs B * Cs p - 12 * Hs B :=
    dser_C2s D p hda hu
  rw [e] at h
  have e2 : dser D (Cs p) = C2s D p := rfl
  rw [e2] at h
  linear_combination h

theorem D3 : 2 * Dq (C2s D p) = 6 * Cs p * C2s D p + C2s D p - 24 * Gs B * C2s D p
    - 2 * Ss p * (6 * Cs p ^ 2 + Cs p - 24 * Gs B * Cs p - 12 * Hs B) := by
  have h := congrArg (dser D) (D2 D p hda hu)
  simp only [dser_sub, dser_add, dser_mul, dser_c2, dser_c4, dser_c12, dser_c24, dser_Dq,
    dser_Ss D p hda hu, dser_sq, dser_Gs, dser_Hs] at h
  have e : dser D (C2s D p) = 6 * Cs p ^ 2 + Cs p - 24 * Gs B * Cs p - 12 * Hs B :=
    dser_C2s D p hda hu
  have e2 : dser D (Cs p) = C2s D p := rfl
  rw [e, e2] at h
  linear_combination h

theorem D5 : 4 * Dq (Hs B) = 4 * Cs p ^ 3 + (1 - 24 * Gs B) * Cs p ^ 2 - 24 * Hs B * Cs p
    - C2s D p ^ 2 := by
  have hI := dser_C2s D p hda hu
  have hA := congrArg Dq hI
  rw [← dser_Dq] at hA
  have hGs : Dq (Gs B) = Hs B := rfl
  simp only [Dq_add, Dq_sub, Dq_c6, Dq_c12, Dq_c24, Dq_sq, Dq_mul, hGs] at hA
  have hB := congrArg (dser D) (D3 D p hda hu)
  simp only [dser_sub, dser_add, dser_mul, dser_c2, dser_c4, dser_c6, dser_c12, dser_c24,
    dser_Ss D p hda hu, dser_sq, dser_Gs, dser_Hs] at hB
  have e2 : dser D (Cs p) = C2s D p := rfl
  rw [hI, e2] at hB
  have h2 := D2 D p hda hu
  have h6 : (6 : B⟦X⟧) ≠ 0 := by
    intro h
    have : (C (6 : B) : B⟦X⟧) = C 0 := by rw [map_ofNat C 6, h, map_zero]
    exact absurd (PowerSeries.C_injective this) (by norm_num)
  apply mul_left_cancel₀ h6
  linear_combination (-1) * (hB - 2 * hA) + (12 * Cs p + 1 - 24 * Gs B) * h2

end System

end

end HT.UN
