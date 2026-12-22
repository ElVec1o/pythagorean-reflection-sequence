import HTDual
import HTForms

/-!
# Lemma 4.6 (`lem:resU`): the pole of `2H_0 = (X/2)/(C G²)` at a root of unity of odd order, over the prime 2
-/

namespace HT

open LaurentSeries Filter

noncomputable section

set_option linter.unusedSectionVars false

/-- What is used about the pairs `(N_U, G_U)` and `(N_V, G_V)`. -/
structure Forms where
  X : ∀ {S : Type} [CommRing S], S → S → S → S → S → S
  G : ∀ {S : Type} [CommRing S], S → S → S → S
  κ : ℕ
  j : ℕ
  x0 : ∀ {S : Type} [CommRing S], S → S
  rest : ∀ {S : Type} [CommRing S], S → S → S → S → S → S
  hX : ∀ {S : Type} [CommRing S] (q a b c e : S), X q a b c e = x0 q + (1 + q) ^ κ * (a + b) + 2 * rest q a b c e
  mapX : ∀ {S S' : Type} [CommRing S] [CommRing S'] (θ : S →+* S') (q a b c e : S),
    θ (X q a b c e) = X (θ q) (θ a) (θ b) (θ c) (θ e)
  mapG : ∀ {S S' : Type} [CommRing S] [CommRing S'] (θ : S →+* S') (q a b : S),
    θ (G q a b) = G (θ q) (θ a) (θ b)
  map0 : ∀ {S S' : Type} [CommRing S] [CommRing S'] (θ : S →+* S') (q : S), θ (x0 q) = x0 (θ q)
  hG : ∀ {S : Type} [CommRing S] (q g z z' : S), (1 - q ^ 2) * g = -1 →
    ∃ t y, G q (q ^ 2 * g + 2 * z) (g + 2 * z') * t = (1 - q ^ 2) ^ j + 2 * y
  hG0 : ∀ {S : Type} [CommRing S] (b : S), G 0 0 b = 1

/-- The forms for `V`. -/
def formsV : Forms where
  X := XV
  G := GV
  κ := 2
  j := 1
  x0 q := 2 * q ^ 3 - 3 * q ^ 2 + 1
  rest := restV
  hX _ _ _ _ _ := rfl
  mapX := map_XV
  mapG := map_GV
  map0 θ q := by simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
  hG q g z z' h := ⟨1 + q, (1 + q) * (q ^ 2 * g + 2 * z + q * (z' - z)), by
    unfold GV; linear_combination q * (1 + q) * h⟩
  hG0 b := by unfold GV; ring

/-- The forms for `U`. -/
def formsU : Forms where
  X := XU
  G := GU
  κ := 4
  j := 2
  x0 q := 2 * q ^ 6 + 2 * q ^ 5 - q ^ 4 - 6 * q ^ 3 - 2 * q ^ 2 + 4 * q + 1
  rest := restU
  hX _ _ _ _ _ := rfl
  mapX := map_XU
  mapG := map_GU
  map0 θ q := by simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
  hG q g z z' h := ⟨1 - q ^ 2, (1 - q ^ 2) ^ 2 * (q ^ 2 * g + 2 * z) + q * (1 - q ^ 2) * (z + z') - q ^ 3, by
    unfold GU; linear_combination q * (1 + q ^ 2) * h⟩
  hG0 b := by unfold GU; ring

variable (𝓕 : Forms)

/-- `C G²`. -/
def denS (R : Type) [CommRing R] : PowerSeries R :=
  (1 + 2 * FP R 1) * 𝓕.G PowerSeries.X (FP R 2) (FP R 0) ^ 2
/-- `X/2`. -/
def numS (R : Type) [CommRing R] : PowerSeries R := 𝓕.X PowerSeries.X (FP R 2) (FP R 0) (FP R 1) (FP R 3)
/-- `2 H_0 = (X/2)/(C G²)`. -/
def PhiS (R : Type) [CommRing R] : PowerSeries R := numS 𝓕 R * PowerSeries.invOfUnit (denS 𝓕 R) 1

section Basic
variable {R : Type} [CommRing R]

lemma FP_const (e : ℕ) (he : 1 ≤ e) : PowerSeries.constantCoeff (FP R e) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, FP, qsum, PowerSeries.coeff_mk]
  rw [zero_add, Finset.sum_range_one, pow_zero, map_one, one_mul, zero_add, rF_shift, mul_one, mul_comm,
    PowerSeries.coeff_mul_X_pow', if_neg (by omega)]

lemma denS_const : PowerSeries.constantCoeff (denS 𝓕 R) = 1 := by
  rw [denS, map_mul, map_pow, 𝓕.mapG, FP_const 2 (by omega), PowerSeries.constantCoeff_X, 𝓕.hG0]
  simp [FP_const]

lemma PhiS_spec : PhiS 𝓕 R * denS 𝓕 R = numS 𝓕 R := by
  rw [PhiS, mul_assoc, mul_comm (PowerSeries.invOfUnit _ _),
    PowerSeries.mul_invOfUnit _ _ (by simpa using denS_const 𝓕), mul_one]

lemma map_PhiS {S : Type} [CommRing S] (i : R →+* S) : PowerSeries.map i (PhiS 𝓕 R) = PhiS 𝓕 S := by
  have h1 : PowerSeries.map i (denS 𝓕 R) = denS 𝓕 S := by
    simp [denS, 𝓕.mapG, map_FP, map_ofNat]
  have h2 : PowerSeries.map i (numS 𝓕 R) = numS 𝓕 S := by simp [numS, 𝓕.mapX, map_FP]
  have h3 := congrArg (PowerSeries.map i) (PhiS_spec 𝓕 (R := R))
  rw [map_mul, h1, h2, ← PhiS_spec 𝓕 (R := S)] at h3
  have h4 : IsUnit (denS 𝓕 S) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, denS_const]; exact isUnit_one
  exact h4.mul_left_injective h3

end Basic

section Place
variable {W : Type} [CommRing W]

/-- Pairs `(f, expansion of f)`. -/
def ExpR (b c : W) : Subring (PowerSeries W × (Quo b)⸨X⸩) where
  carrier := {p | Exp b c p.1 p.2}
  mul_mem' h h' := Exp.mul h h'
  one_mem' := by
    show Exp b c 1 1
    simpa using Exp.C (b := b) (c := c) 1
  add_mem' h h' := Exp.add h h'
  zero_mem' := Exp.zero
  neg_mem' h := Exp.neg h

lemma exp_X (b p c : W) (h : b ∣ p * p) :
    Exp b c PowerSeries.X (thD b p h ⟨PowerSeries.C c + PowerSeries.X, 0⟩) := by
  convert Exp.X (b := b) (c := c) using 1
  change HahnSeries.ofPowerSeries ℤ _ (PowerSeries.map _ _) + _ * HahnSeries.ofPowerSeries ℤ _ (PowerSeries.map _ 0) = _
  rw [map_zero, map_zero, mul_zero, add_zero, map_add, map_add, PowerSeries.map_C, PowerSeries.map_X,
    HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X]

variable [IsDomain W]

/-- **Lemma 4.6** and Theorem A′: `2H_0` is hypertranscendental over the ring `W`, at a place of residue
characteristic 2. -/
theorem PhiS_place [CharZero W] (B : RootPlace W W) (hB : B.π = 2) : Hypertranscendental (PhiS 𝓕 W) := by
  have hn : ∀ i, ∃ n, B.N i = 2 * n + 1 := fun i => B.hodd i
  choose n hn using hn
  have key : ∀ i, ∃ Y : (Quo (B.π ^ (2 * n i)))⸨X⸩, Exp (B.π ^ (2 * n i)) (B.c i) (PhiS 𝓕 W) Y ∧
      (∀ j : ℕ, 1 < j → Y.coeff (-(j : ℤ)) = 0) ∧
      ∃ u, IsUnit u ∧ Y.coeff (-1) = mkQ _ (B.π ^ n i * u) := by
    intro i
    have hN := B.hN i
    have hni := hn i
    obtain ⟨a, α, g, ρ, hρ, hg, hExp, ha, hα⟩ := FP_place B i (n i) (hn i)
    rw [hB]
    set m := n i
    set c := B.c i
    set b : W := 2 ^ (2 * m)
    have hpp : b ∣ 2 ^ m * 2 ^ m := by rw [← pow_add, ← two_mul]
    set θ := thD b (2 ^ m) hpp
    let F : ℕ → DN W := fun e => ⟨a e, α e⟩
    let Q : DN W := ⟨PowerSeries.C c + PowerSeries.X, 0⟩
    let numD : DN W := 𝓕.X Q (F 2) (F 0) (F 1) (F 3)
    let denD : DN W := (1 + 2 * F 1) * 𝓕.G Q (F 2) (F 0) ^ 2
    -- transport to the expansions
    let f : ℕ → ExpR b c := fun e => ⟨(FP W e, θ (F e)), hExp e⟩
    let qq : ExpR b c := ⟨(PowerSeries.X, θ Q), exp_X b _ c hpp⟩
    let p1 : ExpR b c →+* PowerSeries W := (RingHom.fst _ _).comp (ExpR b c).subtype
    let p2 : ExpR b c →+* (Quo b)⸨X⸩ := (RingHom.snd _ _).comp (ExpR b c).subtype
    have hnum : Exp b c (numS 𝓕 W) (θ numD) := by
      have h1 := (𝓕.X qq (f 2) (f 0) (f 1) (f 3)).2
      have h2 : p1 (𝓕.X qq (f 2) (f 0) (f 1) (f 3)) = numS 𝓕 W := 𝓕.mapX p1 _ _ _ _ _
      have h3 : p2 (𝓕.X qq (f 2) (f 0) (f 1) (f 3)) = θ numD :=
        (𝓕.mapX p2 _ _ _ _ _).trans (𝓕.mapX θ _ _ _ _ _).symm
      rw [← h2, ← h3]; exact h1
    have hden : Exp b c (denS 𝓕 W) (θ denD) := by
      have h1 := ((1 + 2 * f 1) * 𝓕.G qq (f 2) (f 0) ^ 2).2
      have h2 : p1 ((1 + 2 * f 1) * 𝓕.G qq (f 2) (f 0) ^ 2) = denS 𝓕 W := by
        rw [map_mul, map_pow, 𝓕.mapG, map_add, map_mul, map_one, map_ofNat]; rfl
      have h3 : p2 ((1 + 2 * f 1) * 𝓕.G qq (f 2) (f 0) ^ 2) = θ denD := by
        simp only [denD]
        rw [map_mul, map_pow, 𝓕.mapG, map_add, map_mul, map_one, map_ofNat, map_mul, map_pow, 𝓕.mapG,
          map_add, map_mul, map_one, map_ofNat]; rfl
      rw [← h2, ← h3]; exact h1
    -- values at `s = 0`
    let κ₀ := (PowerSeries.constantCoeff (R := W))
    let re0 : DN W →+* W := κ₀.comp
      { toFun := QuadraticAlgebra.re, map_one' := rfl, map_zero' := rfl, map_add' := fun _ _ => rfl,
        map_mul' := fun x y => by rw [QuadraticAlgebra.re_mul]; ring }
    have hre : ∀ z : DN W, re0 z = κ₀ z.re := fun _ => rfl
    have hc2 : IsUnit (1 - c ^ 2) := B.hcu i 2 (fun h => by have := Nat.le_of_dvd two_pos h; omega)
    have hc1 : IsUnit (1 + c) := by
      refine isUnit_of_mul_isUnit_right (x := 1 - c) ?_
      convert hc2 using 1; ring
    have hunit : ∀ x y : W, IsUnit x → IsUnit (x + 2 * y) := by
      intro x y hx
      rw [B.isUnit_iff, hB] at hx ⊢
      intro h
      exact hx (by simpa using h.sub (dvd_mul_right 2 y))
    obtain ⟨z2, hz2⟩ := ha 2
    obtain ⟨z0, hz0⟩ := ha 0
    obtain ⟨w2, hw2⟩ := hα 2
    obtain ⟨w0, hw0⟩ := hα 0
    rw [pow_zero, one_mul] at hz0 hw0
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
    set D := numD * dinv
    have hD : D * denD = numD := by simp only [D]; rw [mul_assoc, mul_comm dinv, hdinv, mul_one]
    have hm0 : 2 * m ≠ 0 := by omega
    have hntr : Nontrivial (Quo b) := by have := B.quo_nontrivial (M := 2 * m) hm0; rwa [hB] at this
    have hden0 : IsUnit (PowerSeries.constantCoeff (denS 𝓕 W)) := by rw [denS_const]; exact isUnit_one
    have hE := (Exp.div (b := b) (c := c) (by have := B.quo_unit_or_nilp (2 * m); rwa [hB] at this)
      (by have := B.isUnit_of_congr hm0; rwa [hB] at this) hden0 (PhiS_spec 𝓕) hden hnum).2 (θ D)
      (by rw [← map_mul, hD])
    obtain ⟨hc3, hc4⟩ := thD_coeff b (2 ^ m) hpp D
    refine ⟨θ D, hE, hc3, κ₀ D.im, ?_, hc4⟩
    -- the residue is a unit
    have him := congrArg (fun z : DN W => κ₀ z.im) hD
    simp only [QuadraticAlgebra.im_mul, map_add, map_mul, zero_mul, add_zero] at him
    have hal : ∀ (r : PowerSeries W) (z : DN W), ((⟨r, 0⟩ : DN W) * z).im = r * z.im := by
      intro r z; rw [QuadraticAlgebra.im_mul]; ring
    have h2 : ∀ z : DN W, (2 * z).im = 2 * z.im := by
      intro z
      rw [two_mul, QuadraticAlgebra.im_add, two_mul]
    have hal' : ∀ r : PowerSeries W, (⟨r, 0⟩ : DN W) = algebraMap (PowerSeries W) (DN W) r := fun _ => rfl
    have hQ : ∃ r, (1 + Q) ^ 𝓕.κ = (⟨r, 0⟩ : DN W) ∧ κ₀ r = (1 + c) ^ 𝓕.κ := by
      refine ⟨(1 + (PowerSeries.C c + PowerSeries.X)) ^ 𝓕.κ, ?_, by simp [κ₀]⟩
      rw [hal', map_pow, map_add, map_one]; rfl
    have h0Q : ∃ r, 𝓕.x0 Q = (⟨r, 0⟩ : DN W) := by
      refine ⟨𝓕.x0 (PowerSeries.C c + PowerSeries.X), ?_⟩
      rw [hal', 𝓕.map0]; rfl
    obtain ⟨r, hr, hr0⟩ := hQ
    obtain ⟨r', hr'⟩ := h0Q
    have hnumim : κ₀ numD.im = (1 + c) ^ 𝓕.κ * ((1 + c) * ρ) + 2 * ((1 + c) ^ 𝓕.κ * (w2 + w0) +
        κ₀ (𝓕.rest Q (F 2) (F 0) (F 1) (F 3)).im) := by
      have hξ : (c ^ (m + 1)) ^ 2 = c := by
        rw [← pow_mul, show (m + 1) * 2 = B.N i + 1 by omega, pow_succ, B.hc, one_mul]
      have e2 : κ₀ (F 2).im = _ := hw2
      have e0 : κ₀ (F 0).im = _ := hw0
      simp only [numD]
      rw [𝓕.hX, hr, hr', QuadraticAlgebra.im_add, QuadraticAlgebra.im_add, hal, h2,
        QuadraticAlgebra.im_add, map_add, map_add, map_mul, map_add, e2, e0, hr0, hξ, map_mul, map_ofNat]
      simp only [map_zero]
      ring
    have hdenim : ∃ y, κ₀ denD.im = 2 * y := by
      refine ⟨κ₀ ((F 1).im * (𝓕.G Q (F 2) (F 0)).re ^ 2 +
        (1 + 2 * F 1).re * (𝓕.G Q (F 2) (F 0)).re * (𝓕.G Q (F 2) (F 0)).im), ?_⟩
      have h3 : κ₀ 2 = 2 := map_ofNat _ 2
      rw [← h3, ← map_mul]
      congr 1
      simp only [denD]
      rw [sq, QuadraticAlgebra.im_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_mul,
        QuadraticAlgebra.im_add 1, h2, QuadraticAlgebra.im_one]
      ring
    obtain ⟨y, hy⟩ := hdenim
    have hfin : IsUnit (κ₀ D.im * re0 denD) := by
      have e : κ₀ D.im * re0 denD = (1 + c) ^ 𝓕.κ * ((1 + c) * ρ) + 2 * ((1 + c) ^ 𝓕.κ * (w2 + w0) +
          κ₀ (𝓕.rest Q (F 2) (F 0) (F 1) (F 3)).im - κ₀ D.re * y) := by
        rw [hnumim, hy] at him
        rw [hre]
        linear_combination him
      rw [e]
      exact hunit _ _ ((hc1.pow _).mul (hc1.mul hρ))
    exact isUnit_of_mul_isUnit_left hfin
  choose Y h1 h2 h3 using key
  have hge : ∀ i, i + 2 ≤ 2 * n i := fun i => by have := B.hN i; have := hn i; omega
  have hhalf : Tendsto (fun i : ℕ => i / 2) atTop atTop := Nat.tendsto_div_const_atTop two_ne_zero
  refine criterion_simple B _ (fun i => 2 * n i) n Y h1 h2 h3 (fun i => ?_) ?_ ?_
  · have := hge i; beta_reduce; omega
  · exact tendsto_atTop_mono (fun i => show i / 2 ≤ n i by have := hge i; omega) hhalf
  · exact tendsto_atTop_mono (fun i => show i / 2 ≤ 2 * n i - n i by have := hge i; omega) hhalf

end Place

end

end HT
#print axioms HT.PhiS_place
