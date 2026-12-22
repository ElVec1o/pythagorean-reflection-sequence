import HTUVField
import HTOddForms
import HTSubst

/-!
# The residues of `2H_0` and `2qH_1` at a root of unity of odd order

`H = H_0(x²) + x H_1(x²)`.  At `c`, of order `N = 2n+1`, both `2H_0 = (X/2)/(C G²)` and `2q H_1 = (X̃/2)/(C G²)` have
modulo `2^{2n}` a simple pole with residues `2^n r₀`, `2^n r₁`, where `r₀` is a unit and `r₁ ≡ c^{n+1} r₀` modulo 2.
This is (4.1) of the report (there for `4H_0`, `4H_1`).
-/

namespace HT

open LaurentSeries Filter

noncomputable section

set_option linter.unusedSectionVars false

/-- What is used about the odd numerators. -/
structure OddForms where
  X : ∀ {S : Type} [CommRing S], S → S → S → S → S → S
  κ : ℕ
  x0 : ∀ {S : Type} [CommRing S], S → S
  rest : ∀ {S : Type} [CommRing S], S → S → S → S → S → S
  hX : ∀ {S : Type} [CommRing S] (q a b c e : S), X q a b c e = x0 q + (1 + q) ^ κ * (c + e) + 2 * rest q a b c e
  mapX : ∀ {S S' : Type} [CommRing S] [CommRing S'] (θ : S →+* S') (q a b c e : S),
    θ (X q a b c e) = X (θ q) (θ a) (θ b) (θ c) (θ e)
  map0 : ∀ {S S' : Type} [CommRing S] [CommRing S'] (θ : S →+* S') (q : S), θ (x0 q) = x0 (θ q)

/-- The odd numerator for `V`. -/
def oddV : OddForms where
  X := XVo
  κ := 2
  x0 q := 3*q^3 - 6*q^2 + 3*q
  rest := restVo
  hX _ _ _ _ _ := rfl
  mapX := map_XVo
  map0 θ q := by simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]

/-- The odd numerator for `U`. -/
def oddU : OddForms where
  X := XUo
  κ := 4
  x0 q := 4*q^6 + q^5 - 8*q^4 + 3*q
  rest := restUo
  hX _ _ _ _ _ := rfl
  mapX := map_XUo
  map0 θ q := by simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]

/-- `X̃/2`. -/
def numO (𝓖 : OddForms) (R : Type) [CommRing R] : PowerSeries R :=
  𝓖.X PowerSeries.X (FP R 2) (FP R 0) (FP R 1) (FP R 3)

/-- `2 q H_1 = (X̃/2)/(C G²)`. -/
def PsiS (𝓕 : Forms) (𝓖 : OddForms) (R : Type) [CommRing R] : PowerSeries R :=
  numO 𝓖 R * PowerSeries.invOfUnit (denS 𝓕 R) 1

section Basic
variable (𝓕 : Forms) (𝓖 : OddForms) {R : Type} [CommRing R]

lemma PsiS_spec : PsiS 𝓕 𝓖 R * denS 𝓕 R = numO 𝓖 R := by
  rw [PsiS, mul_assoc, mul_comm (PowerSeries.invOfUnit _ _),
    PowerSeries.mul_invOfUnit _ _ (by simpa using denS_const 𝓕), mul_one]

lemma map_PsiS {S : Type} [CommRing S] (i : R →+* S) : PowerSeries.map i (PsiS 𝓕 𝓖 R) = PsiS 𝓕 𝓖 S := by
  have h1 : PowerSeries.map i (denS 𝓕 R) = denS 𝓕 S := by
    simp [denS, 𝓕.mapG, map_FP, map_ofNat]
  have h2 : PowerSeries.map i (numO 𝓖 R) = numO 𝓖 S := by simp [numO, 𝓖.mapX, map_FP]
  have h3 := congrArg (PowerSeries.map i) (PsiS_spec 𝓕 𝓖 (R := R))
  rw [map_mul, h1, h2, ← PsiS_spec 𝓕 𝓖 (R := S)] at h3
  have h4 : IsUnit (denS 𝓕 S) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, denS_const]; exact isUnit_one
  exact h4.mul_left_injective h3

end Basic

section Place
variable {W : Type} [CommRing W] [IsDomain W]

/-- A numerator in the letters over the denominator `C G²`: the residue. -/
theorem quot_pole (𝓕 : Forms) (B : RootPlace W W) (hB : B.π = 2) (i n : ℕ) (hni : B.N i = 2 * n + 1)
    {a α : ℕ → PowerSeries W} {g : W} (hg : (1 - B.c i ^ 2) * g = -1)
    (hExp : ∀ e, Exp (2 ^ (2 * n)) (B.c i) (FP W e)
        (thD (2 ^ (2 * n)) (2 ^ n) (by rw [← pow_add, two_mul]) ⟨a e, α e⟩))
    (ha : ∀ e, ∃ z, PowerSeries.constantCoeff (a e) = B.c i ^ e * g + 2 * z) :
    ∃ D₀ : W, IsUnit D₀ ∧ ∀ num : (∀ {S : Type} [CommRing S], S → S → S → S → S → S),
      (∀ {S S' : Type} [CommRing S] [CommRing S'] (θ : S →+* S') (q a b c e : S),
        θ (num q a b c e) = num (θ q) (θ a) (θ b) (θ c) (θ e)) →
      ∀ R y : W, PowerSeries.constantCoeff (num (⟨PowerSeries.C (B.c i) + PowerSeries.X, 0⟩ : DN W)
        ⟨a 2, α 2⟩ ⟨a 0, α 0⟩ ⟨a 1, α 1⟩ ⟨a 3, α 3⟩).im = R + 2 * y →
      ∀ f : PowerSeries W, f * denS 𝓕 W = num PowerSeries.X (FP W 2) (FP W 0) (FP W 1) (FP W 3) →
      ∃ r z, r * D₀ = R + 2 * z ∧ PoleAt (2 ^ (2 * n)) (B.c i) (2 ^ n * r) f := by
  have hN := B.hN i
  set m := n
  set c := B.c i
  set b : W := 2 ^ (2 * m)
  have hpp : b ∣ 2 ^ m * 2 ^ m := by rw [← pow_add, ← two_mul]
  set θ := thD b (2 ^ m) hpp
  let F : ℕ → DN W := fun e => ⟨a e, α e⟩
  let Q : DN W := ⟨PowerSeries.C c + PowerSeries.X, 0⟩
  let denD : DN W := (1 + 2 * F 1) * 𝓕.G Q (F 2) (F 0) ^ 2
  let f : ℕ → ExpR b c := fun e => ⟨(FP W e, θ (F e)), hExp e⟩
  let qq : ExpR b c := ⟨(PowerSeries.X, θ Q), exp_X b _ c hpp⟩
  let p1 : ExpR b c →+* PowerSeries W := (RingHom.fst _ _).comp (ExpR b c).subtype
  let p2 : ExpR b c →+* (Quo b)⸨X⸩ := (RingHom.snd _ _).comp (ExpR b c).subtype
  have hden : Exp b c (denS 𝓕 W) (θ denD) := by
    have h1 := ((1 + 2 * f 1) * 𝓕.G qq (f 2) (f 0) ^ 2).2
    have h2 : p1 ((1 + 2 * f 1) * 𝓕.G qq (f 2) (f 0) ^ 2) = denS 𝓕 W := by
      rw [map_mul, map_pow, 𝓕.mapG, map_add, map_mul, map_one, map_ofNat]; rfl
    have h3 : p2 ((1 + 2 * f 1) * 𝓕.G qq (f 2) (f 0) ^ 2) = θ denD := by
      simp only [denD]
      rw [map_mul, map_pow, 𝓕.mapG, map_add, map_mul, map_one, map_ofNat, map_mul, map_pow, 𝓕.mapG,
        map_add, map_mul, map_one, map_ofNat]; rfl
    rw [← h2, ← h3]; exact h1
  let κ₀ := (PowerSeries.constantCoeff (R := W))
  let re0 : DN W →+* W := κ₀.comp
    { toFun := QuadraticAlgebra.re, map_one' := rfl, map_zero' := rfl, map_add' := fun _ _ => rfl,
      map_mul' := fun x y => by rw [QuadraticAlgebra.re_mul]; ring }
  have hre : ∀ z : DN W, re0 z = κ₀ z.re := fun _ => rfl
  have hc2 : IsUnit (1 - c ^ 2) := B.hcu i 2 (fun h => by have := Nat.le_of_dvd two_pos h; omega)
  have hunit : ∀ x y : W, IsUnit x → IsUnit (x + 2 * y) := by
    intro x y hx
    rw [B.isUnit_iff, hB] at hx ⊢
    intro h
    exact hx (by simpa using h.sub (dvd_mul_right 2 y))
  obtain ⟨z2, hz2⟩ := ha 2
  obtain ⟨z0, hz0⟩ := ha 0
  rw [pow_zero, one_mul] at hz0
  have hGu : IsUnit (re0 (𝓕.G Q (F 2) (F 0))) := by
    rw [𝓕.mapG, hre, hre, hre]
    have e1 : κ₀ Q.re = c := by simp [κ₀, Q]
    rw [e1, show κ₀ (F 2).re = _ from hz2, show κ₀ (F 0).re = _ from hz0]
    obtain ⟨t, y, h⟩ := 𝓕.hG c g z2 z0 hg
    have h2 := hunit _ y (hc2.pow 𝓕.j)
    rw [← h] at h2
    exact isUnit_of_mul_isUnit_left h2
  have hCu : IsUnit (re0 (1 + 2 * F 1)) := by
    rw [map_add, map_one, map_mul, map_ofNat]; exact hunit 1 _ isUnit_one
  have hdu : IsUnit (re0 denD) := by
    simp only [denD]; rw [map_mul, map_pow]; exact hCu.mul (hGu.pow 2)
  obtain ⟨dinv, hdinv⟩ : ∃ y, denD * y = 1 := by
    have h1 : IsUnit denD := by
      rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, PowerSeries.isUnit_iff_constantCoeff,
        QuadraticAlgebra.norm_def]
      rw [hre] at hdu
      simpa using hdu.mul hdu
    exact h1.exists_right_inv
  have hdenim : ∃ y, κ₀ denD.im = 2 * y := by
    refine ⟨κ₀ ((F 1).im * (𝓕.G Q (F 2) (F 0)).re ^ 2 +
      (1 + 2 * F 1).re * (𝓕.G Q (F 2) (F 0)).re * (𝓕.G Q (F 2) (F 0)).im), ?_⟩
    have h3 : κ₀ 2 = 2 := map_ofNat _ 2
    have h2 : ∀ z : DN W, (2 * z).im = 2 * z.im := by
      intro z
      rw [two_mul, QuadraticAlgebra.im_add, two_mul]
    rw [← h3, ← map_mul]
    congr 1
    simp only [denD]
    rw [sq, QuadraticAlgebra.im_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_add 1, h2, QuadraticAlgebra.im_one]
    ring
  obtain ⟨y', hy'⟩ := hdenim
  refine ⟨re0 denD, hdu, fun num hmap R y hR h hh => ?_⟩
  let numD : DN W := num Q (F 2) (F 0) (F 1) (F 3)
  have hnum : Exp b c (num PowerSeries.X (FP W 2) (FP W 0) (FP W 1) (FP W 3)) (θ numD) := by
    have h1 := (num qq (f 2) (f 0) (f 1) (f 3)).2
    have h2 : p1 (num qq (f 2) (f 0) (f 1) (f 3)) =
        num PowerSeries.X (FP W 2) (FP W 0) (FP W 1) (FP W 3) := hmap p1 _ _ _ _ _
    have h3 : p2 (num qq (f 2) (f 0) (f 1) (f 3)) = θ numD :=
      (hmap p2 _ _ _ _ _).trans (hmap θ _ _ _ _ _).symm
    rw [← h2, ← h3]; exact h1
  set D := numD * dinv
  have hD : D * denD = numD := by simp only [D]; rw [mul_assoc, mul_comm dinv, hdinv, mul_one]
  have hm0 : 2 * m ≠ 0 := by omega
  have hntr : Nontrivial (Quo b) := by have := B.quo_nontrivial (M := 2 * m) hm0; rwa [hB] at this
  have hden0 : IsUnit (PowerSeries.constantCoeff (denS 𝓕 W)) := by rw [denS_const]; exact isUnit_one
  have hE := (Exp.div (b := b) (c := c) (by have := B.quo_unit_or_nilp (2 * m); rwa [hB] at this)
    (by have := B.isUnit_of_congr hm0; rwa [hB] at this) hden0 hh hden hnum).2 (θ D)
    (by rw [← map_mul, hD])
  obtain ⟨hc3, hc4⟩ := thD_coeff b (2 ^ m) hpp D
  refine ⟨κ₀ D.im, y - κ₀ D.re * y', ?_, θ D, hE, hc3, hc4⟩
  have him := congrArg (fun z : DN W => κ₀ z.im) hD
  simp only [QuadraticAlgebra.im_mul, map_add, map_mul, zero_mul, add_zero] at him
  rw [hy'] at him
  have hR' : κ₀ numD.im = R + 2 * y := hR
  rw [hR'] at him
  rw [hre]
  linear_combination him

/-- **Residues of `2H_0` and `2qH_1`.** -/
theorem pair_residues (𝓕 : Forms) (𝓖 : OddForms) (hκ : 𝓖.κ = 𝓕.κ) (B : RootPlace W W) (hB : B.π = 2)
    (i n : ℕ) (hni : B.N i = 2 * n + 1) :
    ∃ r₀ r₁ : W, IsUnit r₀ ∧ 2 ∣ r₁ - B.c i ^ (n + 1) * r₀ ∧
      PoleAt (2 ^ (2 * n)) (B.c i) (2 ^ n * r₀) (PhiS 𝓕 W) ∧
      PoleAt (2 ^ (2 * n)) (B.c i) (2 ^ n * r₁) (PsiS 𝓕 𝓖 W) := by
  have hN := B.hN i
  obtain ⟨a, α, g, ρ, hρ, hg, hExp, ha, hα⟩ := FP_place B i n hni
  obtain ⟨D₀, hD₀, H⟩ := quot_pole 𝓕 B hB i n hni hg hExp ha
  set c := B.c i
  let κ₀ := (PowerSeries.constantCoeff (R := W))
  let F : ℕ → DN W := fun e => ⟨a e, α e⟩
  let Q : DN W := ⟨PowerSeries.C c + PowerSeries.X, 0⟩
  have hc2 : IsUnit (1 - c ^ 2) := B.hcu i 2 (fun h => by have := Nat.le_of_dvd two_pos h; omega)
  have hc1 : IsUnit (1 + c) := by
    refine isUnit_of_mul_isUnit_right (x := 1 - c) ?_
    convert hc2 using 1; ring
  have hal : ∀ (r : PowerSeries W) (z : DN W), ((⟨r, 0⟩ : DN W) * z).im = r * z.im := by
    intro r z; rw [QuadraticAlgebra.im_mul]; ring
  have h2 : ∀ z : DN W, (2 * z).im = 2 * z.im := by
    intro z
    rw [two_mul, QuadraticAlgebra.im_add, two_mul]
  have hal' : ∀ r : PowerSeries W, (⟨r, 0⟩ : DN W) = algebraMap (PowerSeries W) (DN W) r := fun _ => rfl
  have hQ : ∀ κ : ℕ, ∃ r, (1 + Q) ^ κ = (⟨r, 0⟩ : DN W) ∧ κ₀ r = (1 + c) ^ κ := by
    intro κ
    refine ⟨(1 + (PowerSeries.C c + PowerSeries.X)) ^ κ, ?_, by simp [κ₀]⟩
    rw [hal', map_pow, map_add, map_one]; rfl
  have hξ : (c ^ (n + 1)) ^ 2 = c := by
    rw [← pow_mul, show (n + 1) * 2 = B.N i + 1 by omega, pow_succ, B.hc, one_mul]
  -- the numerators
  have key : ∀ (κ : ℕ) (x r y z : DN W) (s : PowerSeries W) (R w : W), x = ⟨s, 0⟩ →
      κ₀ (y + z).im = R + 2 * w →
      ∃ w', κ₀ (x + (1 + Q) ^ κ * (y + z) + 2 * r).im = (1 + c) ^ κ * R + 2 * w' := by
    intro κ x r y z s R w hx hyz
    obtain ⟨t, ht, ht0⟩ := hQ κ
    refine ⟨(1 + c) ^ κ * w + κ₀ r.im, ?_⟩
    rw [hx, ht, QuadraticAlgebra.im_add, QuadraticAlgebra.im_add, hal, h2, map_add, map_add, map_mul, map_mul,
      ht0, hyz, map_ofNat, map_zero]
    ring
  obtain ⟨w0, hw0⟩ := hα 0
  obtain ⟨w1, hw1⟩ := hα 1
  obtain ⟨w2, hw2⟩ := hα 2
  obtain ⟨w3, hw3⟩ := hα 3
  obtain ⟨y₀, hy₀⟩ := key 𝓕.κ (𝓕.x0 Q) (𝓕.rest Q (F 2) (F 0) (F 1) (F 3)) (F 2) (F 0)
    (𝓕.x0 (PowerSeries.C c + PowerSeries.X)) ((1 + c) * ρ) (w2 + w0) (by rw [hal', 𝓕.map0]; rfl) (by
      rw [QuadraticAlgebra.im_add, map_add, show κ₀ (F 2).im = _ from hw2, show κ₀ (F 0).im = _ from hw0, hξ]
      ring)
  obtain ⟨y₁, hy₁⟩ := key 𝓖.κ (𝓖.x0 Q) (𝓖.rest Q (F 2) (F 0) (F 1) (F 3)) (F 1) (F 3)
    (𝓖.x0 (PowerSeries.C c + PowerSeries.X)) (c ^ (n + 1) * ((1 + c) * ρ)) (w1 + w3)
    (by rw [hal', 𝓖.map0]; rfl) (by
      rw [QuadraticAlgebra.im_add, map_add, show κ₀ (F 1).im = _ from hw1, show κ₀ (F 3).im = _ from hw3,
        pow_succ (c ^ (n + 1)) 2, hξ]
      ring)
  rw [← 𝓕.hX] at hy₀
  rw [← 𝓖.hX] at hy₁
  obtain ⟨r₀, z₀, hr₀, hp₀⟩ := H 𝓕.X 𝓕.mapX _ y₀ hy₀ (PhiS 𝓕 W) (PhiS_spec 𝓕)
  obtain ⟨r₁, z₁, hr₁, hp₁⟩ := H 𝓖.X 𝓖.mapX _ y₁ hy₁ (PsiS 𝓕 𝓖 W) (PsiS_spec 𝓕 𝓖)
  refine ⟨r₀, r₁, ?_, ?_, hp₀, hp₁⟩
  · have h3 : IsUnit (r₀ * D₀) := by
      have h4 : IsUnit ((1 + c) ^ 𝓕.κ * ((1 + c) * ρ)) := (hc1.pow _).mul (hc1.mul hρ)
      rw [hr₀]
      rw [B.isUnit_iff, hB] at h4 ⊢
      intro h
      exact h4 (by simpa using h.sub (dvd_mul_right 2 z₀))
    exact isUnit_of_mul_isUnit_left h3
  · refine (hD₀.dvd_mul_right).1 ⟨z₁ - c ^ (n + 1) * z₀, ?_⟩
    rw [hκ] at hr₁
    linear_combination hr₁ - c ^ (n + 1) * hr₀

end Place

end

end HT
#print axioms HT.pair_residues
