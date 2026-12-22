import HTExp

/-!
# Series in a small parameter `κ` and their expansions

`dbl f = f(x²)`; `serK κ e g = ∑_j κ^j g_j(x²) x^{e j}`.  `EN φ t L` evaluates a power series at a nilpotent
element `t`, `t^L = 0`.
-/

namespace HT

open Polynomial LaurentSeries Filter

noncomputable section

set_option linter.unusedSimpArgs false

section EN
variable {R S : Type*} [CommRing R] [CommRing S]

/-- `f(t)` for `t^L = 0`: the truncated sum. -/
def EN (φ : R →+* S) (t : S) (L : ℕ) (f : PowerSeries R) : S := (PowerSeries.trunc L f).eval₂ φ t

lemma EN_eq_sum (φ : R →+* S) (t : S) (L : ℕ) (f : PowerSeries R) :
    EN φ t L f = ∑ j ∈ Finset.range L, φ (PowerSeries.coeff j f) * t ^ j :=
  PowerSeries.eval₂_trunc_eq_sum_range ..

lemma eval₂_trunc_poly (φ : R →+* S) {t : S} {L : ℕ} (ht : t ^ L = 0) (p : R[X]) :
    (PowerSeries.trunc L (p : PowerSeries R)).eval₂ φ t = p.eval₂ φ t := by
  have h : Polynomial.X ^ L ∣ p - PowerSeries.trunc L (p : PowerSeries R) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, if_pos hd, Polynomial.coeff_coe, sub_self]
  obtain ⟨g, hg⟩ := h
  have := congrArg (Polynomial.eval₂ φ t) hg
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, ht, zero_mul,
    sub_eq_zero] at this
  exact this.symm

lemma EN_mul (φ : R →+* S) {t : S} {L : ℕ} (ht : t ^ L = 0) (f g : PowerSeries R) :
    EN φ t L (f * g) = EN φ t L f * EN φ t L g := by
  unfold EN
  rw [← Polynomial.eval₂_mul, ← eval₂_trunc_poly φ ht (PowerSeries.trunc L f * PowerSeries.trunc L g),
    Polynomial.coe_mul, PowerSeries.trunc_trunc_mul_trunc]

lemma EN_X_pow (φ : R →+* S) {t : S} {L : ℕ} (ht : t ^ L = 0) (n : ℕ) :
    EN φ t L (PowerSeries.X ^ n) = t ^ n := by
  have := eval₂_trunc_poly φ ht (Polynomial.X ^ n)
  simpa [EN] using this

lemma EN_mono (φ : R →+* S) {t : S} {L L' : ℕ} (ht : t ^ L = 0) (h : L ≤ L') (f : PowerSeries R) :
    EN φ t L' f = EN φ t L f := by
  rw [EN_eq_sum, EN_eq_sum]
  refine (Finset.sum_subset (Finset.range_mono h) fun j _ hj => ?_).symm
  have : L ≤ j := by simpa using hj
  rw [← Nat.add_sub_cancel' this, pow_add, ht, zero_mul, mul_zero]

lemma EN_map {T : Type*} [CommRing T] (θ : S →+* T) (φ : R →+* S) (t : S) (L : ℕ) (f : PowerSeries R) :
    θ (EN φ t L f) = EN (θ.comp φ) (θ t) L f := by
  simp [EN_eq_sum, map_sum]

lemma EN_comp {T : Type*} [CommRing T] (ψ : T →+* R) (φ : R →+* S) (t : S) (L : ℕ) (f : PowerSeries T) :
    EN φ t L (PowerSeries.map ψ f) = EN (φ.comp ψ) t L f := by
  simp [EN_eq_sum]

/-- `f(t) = f(0) + t·(…)`. -/
lemma EN_const (φ : R →+* S) (t : S) {L : ℕ} (hL : L ≠ 0) (f : PowerSeries R) :
    ∃ y, EN φ t L f = φ (PowerSeries.coeff 0 f) + t * y := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL
  refine ⟨∑ j ∈ Finset.range L, φ (PowerSeries.coeff (j + 1) f) * t ^ j, ?_⟩
  rw [EN_eq_sum, Nat.succ_eq_add_one, Finset.sum_range_succ', Finset.mul_sum, add_comm]
  congr 1
  · simp
  · exact Finset.sum_congr rfl fun j _ => by ring

end EN

/-- Functoriality of `R[ω]/(ω² - a)`. -/
def qmap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {a : R} {a' : S} (h : f a = a') :
    QuadraticAlgebra R a 0 →+* QuadraticAlgebra S a' 0 where
  toFun z := ⟨f z.re, f z.im⟩
  map_one' := by ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp [h]

@[simp] lemma qmap_re {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {a : R} {a' : S} (h : f a = a')
    (z : QuadraticAlgebra R a 0) : (qmap f h z).re = f z.re := rfl
@[simp] lemma qmap_im {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {a : R} {a' : S} (h : f a = a')
    (z : QuadraticAlgebra R a 0) : (qmap f h z).im = f z.im := rfl

/-- `f(x²)`. -/
def dbl {R : Type*} [CommRing R] (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n => if n % 2 = 0 then PowerSeries.coeff (n / 2) f else 0

lemma evod_dbl {R : Type*} [CommRing R] (f : PowerSeries R) : evod (dbl f) = ⟨f, 0⟩ := by
  ext n
  · simp only [evod_re, evenPart, PowerSeries.coeff_mk, dbl]
    rw [if_pos (by omega), Nat.mul_div_cancel_left n two_pos]
  · simp only [evod_im, oddPart, PowerSeries.coeff_mk, dbl, map_zero]
    rw [if_neg (by omega)]

lemma map_dbl {R S : Type*} [CommRing R] [CommRing S] (i : R →+* S) (f : PowerSeries R) :
    PowerSeries.map i (dbl f) = dbl (PowerSeries.map i f) := by
  ext n
  simp only [PowerSeries.coeff_map, dbl, PowerSeries.coeff_mk]
  split_ifs <;> simp

/-- `∑_j κ^j g_j(x²) x^{e j}`. -/
def serK {R : Type*} [CommRing R] (k : R) (e : ℕ) (g : ℕ → PowerSeries R) : PowerSeries R :=
  qsum fun j => PowerSeries.C (k ^ j) * (dbl (g j) * PowerSeries.X ^ (e * j))

lemma map_serK {R S : Type*} [CommRing R] [CommRing S] (i : R →+* S) (k : R) (e : ℕ)
    (g : ℕ → PowerSeries R) : PowerSeries.map i (serK k e g) =
      serK (i k) e fun j => PowerSeries.map i (g j) := by
  simp [serK, map_qsum, map_dbl]

section Loc
variable {W : Type*} [CommRing W] {b c : W}

/-- `A⟦s⟧[ω]`, `ω² = c + s`: the regular elements. -/
abbrev XReg {A : Type*} [CommRing A] (c : A) :=
  QuadraticAlgebra (PowerSeries A) (PowerSeries.C c + PowerSeries.X) 0

/-- Regular elements inside Laurent series. -/
def iotaX {A : Type*} [CommRing A] (c : A) : XReg c →+* XLau c :=
  qmap (HahnSeries.ofPowerSeries ℤ A) (by simp)

/-- Reduction modulo `b` of power series in `s`, as scalars. -/
def redX (b c : W) : PowerSeries W →+* XReg (mkQ b c) :=
  (algebraMap (PowerSeries (Quo b)) (XReg (mkQ b c))).comp (PowerSeries.map (mkQ b))

/-- `s^{-1}`. -/
def sinv {A : Type*} [CommRing A] (c : A) : XLau c := ⟨HahnSeries.single (-1) 1, 0⟩

/-- `κ ω^e`. -/
def tK (b c k : W) (e : ℕ) : XReg (mkQ b c) := ⟨PowerSeries.C (mkQ b k), 0⟩ * ⟨0, 1⟩ ^ e

/-- The expansion of `∑_j κ^j g_j(x²) x^{e j}` when `κ^L ≡ 0` and `g_j` has expansion `a_j + s^{-1} b_j`
for `j < L`. -/
lemma LocE.serK {k : W} {e L : ℕ} (he : 1 ≤ e) (hb : b ∣ k ^ L) {g : ℕ → PowerSeries W}
    {α β : PowerSeries (PowerSeries W)}
    (h : ∀ j < L, Rel (RingHom.id W) c (g j) (HahnSeries.ofPowerSeries ℤ W (PowerSeries.coeff j α) +
      HahnSeries.single (-1) 1 * HahnSeries.ofPowerSeries ℤ W (PowerSeries.coeff j β))) :
    LocE b c (evod (HT.serK k e g)) (iotaX _ (EN (redX b c) (tK b c k e) L α) +
      sinv _ * iotaX _ (EN (redX b c) (tK b c k e) L β)) := by
  have h1 : PowerSeries.C b ∣ HT.serK k e g - ∑ j ∈ Finset.range L,
      PowerSeries.C (k ^ j) * (dbl (g j) * PowerSeries.X ^ (e * j)) :=
    (map_dvd PowerSeries.C hb).trans (qsum_C_dvd
      (fun j => (pow_dvd_pow _ (Nat.le_mul_of_pos_left j he)).mul_left _) k L)
  obtain ⟨z, hz⟩ := h1
  have h2 := congrArg evod hz
  rw [map_sub, map_mul, evod_C] at h2
  have hre := congrArg QuadraticAlgebra.re h2
  have him := congrArg QuadraticAlgebra.im h2
  simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul, mul_zero, zero_mul, add_zero, zero_add] at hre him
  refine LocE.congr ⟨_, hre⟩ ⟨_, him⟩ ?_
  rw [map_sum, EN_eq_sum, EN_eq_sum, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine LocE.sum _ fun j hj => ?_
  have h3 := LocE.of_re (Exp.of_rel (b := b) (h j (Finset.mem_range.1 hj)))
  have h4 := (LocE.of_re (Exp.C (b := b) (c := c) (k ^ j))).mul
    (h3.mul ((LocE.omega (b := b) (c := c)).pow (e * j)))
  rw [map_mul, map_mul, evod_C, evod_dbl, map_pow evod, evod_X]
  convert h4 using 1
  have hS : ∀ f : PowerSeries W, (HahnSeries.ofPowerSeries ℤ W f).map (mkQ b) =
      HahnSeries.ofPowerSeries ℤ (Quo b) (PowerSeries.map (mkQ b) f) := by
    intro f
    ext i
    rw [HahnSeries.map_coeff, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
    split_ifs
    · exact map_zero _
    · rw [PowerSeries.coeff_map]
  have h5 : (HahnSeries.single (-1 : ℤ) (1 : W)).map (mkQ b) = HahnSeries.single (-1) 1 := by
    ext i
    rw [HahnSeries.map_coeff, HahnSeries.coeff_single, HahnSeries.coeff_single]
    split_ifs <;> simp
  have h6 : (HahnSeries.ofPowerSeries ℤ W (PowerSeries.coeff j α) + HahnSeries.single (-1) 1 *
      HahnSeries.ofPowerSeries ℤ W (PowerSeries.coeff j β)).map (mkQ b) =
      HahnSeries.ofPowerSeries ℤ (Quo b) (PowerSeries.map (mkQ b) (PowerSeries.coeff j α)) +
      HahnSeries.single (-1) 1 *
        HahnSeries.ofPowerSeries ℤ (Quo b) (PowerSeries.map (mkQ b) (PowerSeries.coeff j β)) := by
    rw [← hS, ← hS, ← h5, ← map_mul_laurent]
    ext i
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_add]
    exact map_add _ _ _
  rw [h6]
  have e1 : ∀ f : PowerSeries W, iotaX (mkQ b c) (redX b c f) =
      ⟨HahnSeries.ofPowerSeries ℤ (Quo b) (PowerSeries.map (mkQ b) f), 0⟩ := by
    intro f
    ext1
    · rfl
    · exact map_zero _
  have e2 : iotaX (mkQ b c) (tK b c k e) = ⟨HahnSeries.C (mkQ b k), 0⟩ * ⟨0, 1⟩ ^ e := by
    rw [tK, map_mul, map_pow]
    congr 1
    · ext1
      · exact HahnSeries.ofPowerSeries_C _
      · exact map_zero _
    · congr 1
      ext1
      · exact map_zero _
      · exact map_one _
  have e3 : (⟨HahnSeries.C (mkQ b (k ^ j)), 0⟩ : XLau (mkQ b c)) = ⟨HahnSeries.C (mkQ b k), 0⟩ ^ j := by
    have : ∀ x : (Quo b)⸨X⸩, (⟨x, 0⟩ : XLau (mkQ b c)) = algebraMap _ _ x := fun _ => rfl
    rw [this, this, ← map_pow, ← map_pow, ← map_pow]
  have e4 : ∀ u v w : (Quo b)⸨X⸩, (⟨u + v * w, 0⟩ : XLau (mkQ b c)) = ⟨u, 0⟩ + ⟨v, 0⟩ * ⟨w, 0⟩ := by
    intro u v w
    have : ∀ x : (Quo b)⸨X⸩, (⟨x, 0⟩ : XLau (mkQ b c)) = algebraMap _ _ x := fun _ => rfl
    rw [this, this, this, this, map_add, map_mul]
  rw [map_mul, map_mul, map_pow, e1, e1, e2, e3, e4, sinv, pow_mul]
  ring

end Loc

end

end HT

#print axioms HT.EN_mul
#print axioms HT.LocE.serK
