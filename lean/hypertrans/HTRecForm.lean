import HTRecPair
import HTPairRes

/-!
# `2H_0` and `2qH_1` modulo `2^{2n}`

`FP_dec`: `F'_m ≡ A + 2^n B/(1-q^N)` modulo `2^{2n}`, `N = 2n+1` prime, where `A`, `B` have periods prime to `N`.  The same for the
quotients `2H_0`, `2qH_1` (`quot_dec`), by a computation with dual numbers, `ε = 2^n/(1-q^N)`, `ε² ≡ 0`.
Modulo 2, `B_1 = q^{n+1} B_0`; this replaces the residues of `HTPairRes.lean`.
-/

namespace HT

open Polynomial

noncomputable section

lemma FP_mod_two {f g : PowerSeries ℤ} : PowerSeries.C 2 ∣ f - g ↔ ∃ z, f = g + 2 * z := by
  have h2 : PowerSeries.C (2 : ℤ) = 2 := map_ofNat _ 2
  rw [h2]
  constructor
  · rintro ⟨z, hz⟩; exact ⟨z, by linear_combination hz⟩
  · rintro ⟨z, hz⟩; exact ⟨z, by linear_combination hz⟩

/-- The factors of `r_k` (`m = -1`) other than `1/(q;q)_{2k}`. -/
def preF (R : Type*) [CommRing R] (k : ℕ) : R[X] :=
  (-1) ^ k * (1 - X) ^ k * X ^ ((k : ℤ) ^ 2 + (((0 : ℕ) : ℤ) - 1) * k).toNat

lemma rF_pre (k : ℕ) : rF ℤ (((0 : ℕ) : ℤ) - 1) k = (preF ℤ k : PowerSeries ℤ) * qinv ℤ (2 * k) := by
  rw [rF, preF]
  simp

/-- `1/(q;q)_k` without the factor `1/(1-q^{2n+1})`. -/
def qinvE (n k : ℕ) : PowerSeries ℤ := ∏ j ∈ (Finset.range k).erase (2 * n), geom ℤ (j + 1)

lemma qinv_E {n k : ℕ} (h : 2 * n < k) : qinv ℤ k = geom ℤ (2 * n + 1) * qinvE n k :=
  (Finset.mul_prod_erase _ _ (Finset.mem_range.2 h)).symm

section Dec
variable (n : ℕ)

/-- The part of `F'_{e-1}` without pole of order `N`. -/
def decA (e : ℕ) : PowerSeries ℤ :=
  ∑ k ∈ Finset.range n, PowerSeries.C (2 ^ k) * (PowerSeries.X ^ (e * (k + 1)) * rF ℤ (((0 : ℕ) : ℤ) - 1) (k + 1))

/-- The part of `F'_{e-1}` with pole, without the factor `2^n/(1-q^N)`. -/
def decB (e : ℕ) : PowerSeries ℤ :=
  ∑ k ∈ Finset.range n, PowerSeries.C (2 ^ k) * (PowerSeries.X ^ (e * (n + k + 1)) *
    ((preF ℤ (n + k + 1) : PowerSeries ℤ) * qinvE n (2 * (n + k + 1))))

lemma FP_dec (e : ℕ) : PowerSeries.C (2 ^ (2 * n)) ∣
    FP ℤ e - (decA n e + PowerSeries.C (2 ^ n) * geom ℤ (2 * n + 1) * decB n e) := by
  have h1 : PowerSeries.C ((2 : ℤ) ^ (2 * n)) ∣ FP ℤ e - ∑ k ∈ Finset.range (2 * n),
      PowerSeries.C (2 ^ k) * rF ℤ ((e : ℤ) - 1) (k + 1) := qsum_C_dvd (rF_dvd (by omega)) 2 (2 * n)
  convert h1 using 2
  rw [two_mul n, Finset.sum_range_add, decA, decB, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun k _ => by rw [← rF_shift]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [rF_shift, rF_pre, qinv_E (n := n) (by omega), pow_add, map_mul]; ring

variable {n} {hb : 0 < 2 ^ (2 * n)} {hbN : (2 ^ (2 * n)).Coprime (2 * n + 1)}

local notation "𝔾" => Gd (2 ^ (2 * n)) (2 * n + 1) hb hbN

lemma decA_mem (hp : (2 * n + 1).Prime) (e : ℕ) : decA n e ∈ 𝔾 := by
  refine sum_mem fun k hk => mul_mem (Gd.C _) (mul_mem (pow_mem Gd.X _) ?_)
  have hk := Finset.mem_range.1 hk
  rw [rF_pre]
  refine mul_mem (Gd.poly _) (prod_mem fun j hj => Gd.geom (by omega) ?_)
  have hj := Finset.mem_range.1 hj
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  exact fun h => by have := Nat.le_of_dvd (by omega) h; omega

lemma decB_mem (hp : (2 * n + 1).Prime) (e : ℕ) : decB n e ∈ 𝔾 := by
  refine sum_mem fun k hk => mul_mem (Gd.C _) (mul_mem (pow_mem Gd.X _) (mul_mem (Gd.poly _) (prod_mem fun j hj =>
    Gd.geom (by omega) ?_)))
  have hk := Finset.mem_range.1 hk
  obtain ⟨hj1, hj2⟩ := Finset.mem_erase.1 hj
  have hj2 := Finset.mem_range.1 hj2
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  rintro ⟨t, ht⟩
  rcases t with _ | _ | t
  · omega
  · omega
  · nlinarith

lemma sum_mod_two (hn : 1 ≤ n) (z : ℕ → PowerSeries ℤ) :
    ∃ y, ∑ k ∈ Finset.range n, PowerSeries.C ((2 : ℤ) ^ k) * z k = z 0 + 2 * y := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  refine ⟨∑ k ∈ Finset.range m, PowerSeries.C (2 ^ k) * z (k + 1), ?_⟩
  rw [Nat.succ_eq_add_one, Finset.sum_range_succ', Finset.mul_sum, pow_zero, map_one, one_mul, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pow_succ', map_mul, map_ofNat]; ring

lemma decA_two (hn : 1 ≤ n) (e : ℕ) :
    ∃ y, decA n e = PowerSeries.X ^ e * rF ℤ (((0 : ℕ) : ℤ) - 1) 1 + 2 * y := by
  obtain ⟨y, hy⟩ := sum_mod_two hn fun k => PowerSeries.X ^ (e * (k + 1)) * rF ℤ (((0 : ℕ) : ℤ) - 1) (k + 1)
  exact ⟨y, by rw [decA, hy, zero_add, mul_one]⟩

/-- The leading term `R`. -/
def decR (n : ℕ) : PowerSeries ℤ := (preF ℤ (n + 1) : PowerSeries ℤ) * qinvE n (2 * (n + 1))

lemma decB_two (hn : 1 ≤ n) (e : ℕ) : ∃ y, decB n e = (PowerSeries.X ^ (n + 1)) ^ e * decR n + 2 * y := by
  obtain ⟨y, hy⟩ := sum_mod_two hn fun k => PowerSeries.X ^ (e * (n + k + 1)) *
    ((preF ℤ (n + k + 1) : PowerSeries ℤ) * qinvE n (2 * (n + k + 1)))
  exact ⟨y, by rw [decB, hy, add_zero, ← pow_mul, mul_comm (n + 1) e, decR]⟩

/-- The denominator of `R`. -/
def denR (R : Type*) [CommRing R] (n : ℕ) : R[X] := ∏ j ∈ (Finset.range (2 * (n + 1))).erase (2 * n), (1 - X ^ (j + 1))

lemma decR_mul (n : ℕ) : decR n * (denR ℤ n : PowerSeries ℤ) = (preF ℤ (n + 1) : PowerSeries ℤ) := by
  have h : (denR ℤ n : PowerSeries ℤ) = ∏ j ∈ (Finset.range (2 * (n + 1))).erase (2 * n), (1 - PowerSeries.X ^ (j + 1)) := by
    have := map_prod (Polynomial.coeToPowerSeries.ringHom (R := ℤ)) (fun j => (1 - X ^ (j + 1) : ℤ[X]))
      ((Finset.range (2 * (n + 1))).erase (2 * n))
    exact this.trans (Finset.prod_congr rfl fun j _ => one_sub_coe (R := ℤ) (j + 1))
  rw [decR, h, qinvE, mul_assoc, ← Finset.prod_mul_distrib, Finset.prod_eq_one fun j _ => by
    rw [mul_comm]; exact one_sub_mul_geom (by omega), mul_one]

end Dec

/-! ### The two closed forms -/

/-- The forms for the even and the odd section, and the value of `G` modulo 2. -/
structure RecForms where
  F : Forms
  O : OddForms
  hκ : O.κ = F.κ
  i : ℕ
  hG : ∀ {S : Type} [CommRing S] (q g z z' : S), (1 - q ^ 2) * g = -1 →
    ∃ y, F.G q (q ^ 2 * g + 2 * z) (g + 2 * z') = (1 + q) ^ i + 2 * y

/-- The data for `V`. -/
def recV : RecForms where
  F := formsV
  O := oddV
  hκ := rfl
  i := 1
  hG q g z z' h := ⟨q ^ 2 * g + 2 * z - q + q * (z' - z), by
    change GV q _ _ = _
    unfold GV; linear_combination q * h⟩

/-- The data for `U`. -/
def recU : RecForms where
  F := formsU
  O := oddU
  hκ := rfl
  i := 2
  hG q g z z' h := ⟨(1 - q ^ 2) * (q ^ 2 * g + 2 * z) + q * (q ^ 2 * g + z + z') - q - q ^ 2, by
    change GU q _ _ = _
    unfold GU; linear_combination q * h⟩

section Quot
variable (𝓡 : RecForms) (n : ℕ)

/-- The dual number for `F'_{e-1}`. -/
def Fd (e : ℕ) : DN ℤ := ⟨decA n e, decB n e⟩
/-- `q`. -/
def Qd : DN ℤ := ⟨PowerSeries.X, 0⟩
/-- `C G²`. -/
def denD : DN ℤ := (1 + 2 * Fd n 1) * 𝓡.F.G Qd (Fd n 2) (Fd n 0) ^ 2

local notation "𝓠" => PowerSeries ℤ ⧸ Ideal.span {PowerSeries.C ((2 : ℤ) ^ (2 * n))}

/-- `u + v ε ↦ u + 2^n v/(1-q^N)` modulo `2^{2n}`. -/
def thQ : DN ℤ →+* 𝓠 where
  toFun z := Ideal.Quotient.mk _ (z.re + PowerSeries.C (2 ^ n) * geom ℤ (2 * n + 1) * z.im)
  map_one' := by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_zero' := by simp
  map_add' x y := by rw [← map_add]; congr 1; simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]; ring
  map_mul' x y := by
    rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    refine ⟨-(geom ℤ (2 * n + 1) ^ 2 * x.im * y.im), ?_⟩
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
    rw [two_mul n, pow_add, map_mul]; ring

/-- The real part. -/
def reD : DN ℤ →+* PowerSeries ℤ where
  toFun := QuadraticAlgebra.re
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' x y := by rw [QuadraticAlgebra.re_mul]; ring

lemma thQ_F (e : ℕ) : thQ n (Fd n e) = Ideal.Quotient.mk _ (FP ℤ e) := by
  refine (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ?_)).symm
  exact FP_dec n e

lemma thQ_Q : thQ n Qd = Ideal.Quotient.mk _ PowerSeries.X := by
  change Ideal.Quotient.mk _ (PowerSeries.X + _ * 0) = _
  rw [mul_zero, add_zero]

lemma thQ_den : thQ n (denD 𝓡 n) = Ideal.Quotient.mk _ (denS 𝓡.F ℤ) := by
  rw [denD, denS]
  simp only [map_mul, map_pow, map_add, map_one, map_ofNat, 𝓡.F.mapG, thQ_F, thQ_Q]

variable {n} {hb : 0 < 2 ^ (2 * n)} {hbN : (2 ^ (2 * n)).Coprime (2 * n + 1)}

/-- Dual numbers with both parts in `Gd`. -/
def GdD (n : ℕ) (hb : 0 < 2 ^ (2 * n)) (hbN : (2 ^ (2 * n)).Coprime (2 * n + 1)) : Subring (DN ℤ) where
  carrier := {z | z.re ∈ Gd (2 ^ (2 * n)) (2 * n + 1) hb hbN ∧ z.im ∈ Gd (2 ^ (2 * n)) (2 * n + 1) hb hbN}
  mul_mem' := by
    rintro x y ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨?_, ?_⟩
    · rw [QuadraticAlgebra.re_mul, zero_mul, zero_mul, add_zero]; exact mul_mem h1 h3
    · rw [QuadraticAlgebra.im_mul, zero_mul, zero_mul, add_zero]; exact add_mem (mul_mem h1 h4) (mul_mem h2 h3)
  one_mem' := ⟨one_mem _, zero_mem _⟩
  add_mem' h h' := ⟨add_mem h.1 h'.1, add_mem h.2 h'.2⟩
  zero_mem' := ⟨zero_mem _, zero_mem _⟩
  neg_mem' h := ⟨neg_mem h.1, neg_mem h.2⟩

lemma Fd_mem (hp : (2 * n + 1).Prime) (e : ℕ) : Fd n e ∈ GdD n hb hbN := ⟨decA_mem hp e, decB_mem hp e⟩
lemma Qd_mem : Qd ∈ GdD n hb hbN := ⟨Gd.X, zero_mem _⟩

lemma form_mem (hp : (2 * n + 1).Prime) (num : ∀ {S : Type} [CommRing S], S → S → S → S → S → S)
    (hmap : ∀ {S S' : Type} [CommRing S] [CommRing S'] (θ : S →+* S') (q a b c e : S),
      θ (num q a b c e) = num (θ q) (θ a) (θ b) (θ c) (θ e)) :
    num Qd (Fd n 2) (Fd n 0) (Fd n 1) (Fd n 3) ∈ GdD n hb hbN := by
  have h := hmap (GdD n hb hbN).subtype ⟨Qd, Qd_mem⟩ ⟨_, Fd_mem hp 2⟩ ⟨_, Fd_mem hp 0⟩ ⟨_, Fd_mem hp 1⟩ ⟨_, Fd_mem hp 3⟩
  simp only [Subring.subtype_apply] at h
  rw [← h]; exact Subtype.property _

lemma denD_mem (hp : (2 * n + 1).Prime) : denD 𝓡 n ∈ GdD n hb hbN := by
  have h := 𝓡.F.mapG (GdD n hb hbN).subtype ⟨Qd, Qd_mem⟩ ⟨_, Fd_mem hp 2⟩ ⟨_, Fd_mem hp 0⟩
  simp only [Subring.subtype_apply] at h
  have h2 : (2 : DN ℤ) ∈ GdD n hb hbN := by
    rw [← one_add_one_eq_two]; exact add_mem (one_mem _) (one_mem _)
  refine mul_mem (add_mem (one_mem _) (mul_mem h2 (Fd_mem hp 1))) (pow_mem ?_ 2)
  rw [← h]; exact Subtype.property _

lemma im_two_mul (z : DN ℤ) : (2 * z).im = 2 * z.im := by
  rw [two_mul, QuadraticAlgebra.im_add, two_mul]

lemma denD_re (hn : 1 ≤ n) : PowerSeries.C 2 ∣ (denD 𝓡 n).re - (1 + PowerSeries.X) ^ (2 * 𝓡.i) := by
  obtain ⟨z₂, h2⟩ := decA_two hn 2
  obtain ⟨z₀, h0⟩ := decA_two hn 0
  rw [pow_zero, one_mul] at h0
  obtain ⟨y, hy⟩ := 𝓡.hG PowerSeries.X (rF ℤ (((0 : ℕ) : ℤ) - 1) 1) z₂ z₀ rF_one
  rw [← h2, ← h0] at hy
  have h3 : reD (denD 𝓡 n) = (1 + 2 * decA n 1) * 𝓡.F.G PowerSeries.X (decA n 2) (decA n 0) ^ 2 := by
    rw [denD]
    simp only [map_mul, map_pow, map_add, map_one, map_ofNat, 𝓡.F.mapG]
    rfl
  rw [FP_mod_two]
  change ∃ z, reD (denD 𝓡 n) = _
  rw [h3, hy]
  exact ⟨2 * (1 + PowerSeries.X) ^ 𝓡.i * y + 2 * y ^ 2 + decA n 1 * ((1 + PowerSeries.X) ^ 𝓡.i + 2 * y) ^ 2, by
    rw [mul_comm 2 𝓡.i, pow_mul]; ring⟩

lemma denD_im : ∃ y, (denD 𝓡 n).im = 2 * y := by
  refine ⟨(Fd n 1).im * (𝓡.F.G Qd (Fd n 2) (Fd n 0)).re ^ 2 +
    (1 + 2 * Fd n 1).re * (𝓡.F.G Qd (Fd n 2) (Fd n 0)).re * (𝓡.F.G Qd (Fd n 2) (Fd n 0)).im, ?_⟩
  rw [denD, sq, QuadraticAlgebra.im_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_add 1,
    im_two_mul, QuadraticAlgebra.im_one]
  ring

/-- **Decomposition of a quotient** with denominator `C G²`. -/
theorem quot_dec (hn : 1 ≤ n) (hp : (2 * n + 1).Prime) (num : ∀ {S : Type} [CommRing S], S → S → S → S → S → S)
    (hmap : ∀ {S S' : Type} [CommRing S] [CommRing S'] (θ : S →+* S') (q a b c e : S),
      θ (num q a b c e) = num (θ q) (θ a) (θ b) (θ c) (θ e)) {f : PowerSeries ℤ}
    (hf : f * denS 𝓡.F ℤ = num PowerSeries.X (FP ℤ 2) (FP ℤ 0) (FP ℤ 1) (FP ℤ 3)) :
    ∃ A ∈ Gd (2 ^ (2 * n)) (2 * n + 1) hb hbN, ∃ B ∈ Gd (2 ^ (2 * n)) (2 * n + 1) hb hbN,
      PowerSeries.C (2 ^ (2 * n)) ∣ f - (A + PowerSeries.C (2 ^ n) * (geom ℤ (2 * n + 1) * B)) ∧
      ∃ y, B * (1 + PowerSeries.X) ^ (2 * 𝓡.i) = (num Qd (Fd n 2) (Fd n 0) (Fd n 1) (Fd n 3)).im + 2 * y := by
  have hdm : denD 𝓡 n ∈ GdD n hb hbN := denD_mem 𝓡 hp
  obtain ⟨I, hI, hDI⟩ := Gd.inv (M := 2 * n) (i := 2 * 𝓡.i) (hb := hb) (hbN := hbN)
    (by rw [Nat.coprime_two_left]; exact ⟨n, rfl⟩) hdm.1 (denD_re 𝓡 hn)
  set d := denD 𝓡 n with hd
  let dinv : DN ℤ := ⟨I, -(I ^ 2 * d.im)⟩
  have hdinv : dinv ∈ GdD n hb hbN := ⟨hI, neg_mem (mul_mem (pow_mem hI 2) hdm.2)⟩
  set numD := num Qd (Fd n 2) (Fd n 0) (Fd n 1) (Fd n 3) with hnumD
  have hnm : numD ∈ GdD n hb hbN := form_mem hp num hmap
  have h1 : thQ n (d * dinv) = 1 := by
    rw [← map_one (Ideal.Quotient.mk (Ideal.span {PowerSeries.C ((2 : ℤ) ^ (2 * n))}))]
    refine Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ?_)
    obtain ⟨z, hz⟩ := hDI
    refine ⟨z - PowerSeries.C (2 ^ n) * geom ℤ (2 * n + 1) * d.im * I * z, ?_⟩
    rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
    simp only [dinv]
    linear_combination (1 - PowerSeries.C (2 ^ n) * geom ℤ (2 * n + 1) * d.im * I) * hz
  have h2 : thQ n (numD * dinv) = Ideal.Quotient.mk _ f := by
    have h3 : thQ n numD = Ideal.Quotient.mk _ (f * denS 𝓡.F ℤ) := by
      rw [hf, hnumD, hmap, hmap, thQ_Q, thQ_F, thQ_F, thQ_F, thQ_F]
    rw [map_mul, h3, map_mul, ← thQ_den, ← hd, mul_assoc, ← map_mul, h1, mul_one]
  have hD := mul_mem hnm hdinv
  refine ⟨_, hD.1, _, hD.2, ?_, ?_⟩
  · rw [← mul_assoc]
    exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 h2.symm)
  · obtain ⟨y₁, hy₁⟩ := denD_im 𝓡 (n := n)
    obtain ⟨y₂, hy₂⟩ := FP_mod_two.1 (denD_re 𝓡 hn)
    obtain ⟨z, hz⟩ := hDI
    have h2n : PowerSeries.C ((2 : ℤ) ^ (2 * n)) = 2 * PowerSeries.C (2 ^ (2 * n - 1)) := by
      rw [← map_ofNat (PowerSeries.C (R := ℤ)) 2, ← map_mul, ← pow_succ']; congr 2; omega
    rw [h2n] at hz
    rw [← hd] at hy₁ hy₂
    refine ⟨-(numD.re * I ^ 2 * y₁ * (1 + PowerSeries.X) ^ (2 * 𝓡.i)) + numD.im * PowerSeries.C (2 ^ (2 * n - 1)) * z -
      numD.im * I * y₂, ?_⟩
    rw [QuadraticAlgebra.im_mul]
    simp only [dinv]
    rw [hy₁]
    linear_combination -(numD.im * I) * hy₂ + numD.im * hz

/-- The part with pole of the numerator, modulo 2. -/
lemma num_im (hn : 1 ≤ n) (κ : ℕ) (x₀ : PowerSeries ℤ) (a b : ℕ) (x y : DN ℤ) (hx : x = ⟨x₀, 0⟩) :
    ∃ w, (x + (1 + Qd) ^ κ * (Fd n a + Fd n b) + 2 * y).im =
      (1 + PowerSeries.X) ^ κ * ((PowerSeries.X ^ (n + 1)) ^ a + (PowerSeries.X ^ (n + 1)) ^ b) * decR n + 2 * w := by
  obtain ⟨w₁, h1⟩ := decB_two hn a
  obtain ⟨w₂, h2⟩ := decB_two hn b
  have hal : ∀ s : PowerSeries ℤ, (⟨s, 0⟩ : DN ℤ) = algebraMap (PowerSeries ℤ) (DN ℤ) s := fun _ => rfl
  have hQ : (1 + Qd) ^ κ = (⟨(1 + PowerSeries.X) ^ κ, 0⟩ : DN ℤ) := by
    rw [hal, map_pow, map_add, map_one]; rfl
  refine ⟨(1 + PowerSeries.X) ^ κ * (w₁ + w₂) + y.im, ?_⟩
  rw [hx, hQ, QuadraticAlgebra.im_add, QuadraticAlgebra.im_add, im_two_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.im_add,
    show (Fd n a).im = _ from h1, show (Fd n b).im = _ from h2]
  ring

/-- **The data for the coefficients `x_{2m} = [q^m] 2H_0`, `x_{2m+1} = [q^{m+1}] 2qH_1`.** -/
theorem recAt_forms (hn : 1 ≤ n) (hp : (2 * n + 1).Prime) {x : ℕ → ℤ}
    (hx₀ : ∀ m, x (2 * m) = PowerSeries.coeff m (PhiS 𝓡.F ℤ))
    (hx₁ : ∀ m, x (2 * m + 1) = PowerSeries.coeff (m + 1) (PsiS 𝓡.F 𝓡.O ℤ)) : RecAt x n := by
  have hb : 0 < 2 ^ (2 * n) := by positivity
  have hbN : (2 ^ (2 * n)).Coprime (2 * n + 1) :=
    Nat.Coprime.pow_left _ (by rw [Nat.coprime_two_left]; exact ⟨n, rfl⟩)
  obtain ⟨A₀, hA₀, B₀, hB₀, hf₀, y₀, hy₀⟩ := quot_dec 𝓡 (hb := hb) (hbN := hbN) hn hp 𝓡.F.X 𝓡.F.mapX (PhiS_spec 𝓡.F)
  obtain ⟨A₁, hA₁, B₁, hB₁, hf₁, y₁, hy₁⟩ := quot_dec 𝓡 (hb := hb) (hbN := hbN) hn hp 𝓡.O.X 𝓡.O.mapX (PsiS_spec 𝓡.F 𝓡.O)
  have hal : ∀ s : PowerSeries ℤ, (⟨s, 0⟩ : DN ℤ) = algebraMap (PowerSeries ℤ) (DN ℤ) s := fun _ => rfl
  obtain ⟨w₀, hw₀⟩ := num_im hn 𝓡.F.κ (𝓡.F.x0 PowerSeries.X) 2 0 (𝓡.F.x0 Qd)
    (𝓡.F.rest Qd (Fd n 2) (Fd n 0) (Fd n 1) (Fd n 3)) (by rw [hal, 𝓡.F.map0]; rfl)
  obtain ⟨w₁, hw₁⟩ := num_im hn 𝓡.O.κ (𝓡.O.x0 PowerSeries.X) 1 3 (𝓡.O.x0 Qd)
    (𝓡.O.rest Qd (Fd n 2) (Fd n 0) (Fd n 1) (Fd n 3)) (by rw [hal, 𝓡.O.map0]; rfl)
  rw [← 𝓡.F.hX] at hw₀
  rw [← 𝓡.O.hX, 𝓡.hκ] at hw₁
  rw [hw₀] at hy₀
  rw [hw₁] at hy₁
  have hu : IsUnit ((1 + PowerSeries.X : PowerSeries ℤ) ^ (2 * 𝓡.i)) := by
    refine IsUnit.pow _ ?_
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp
  let red := PowerSeries.map (Int.castRingHom (ZMod 2))
  refine recAt_of_pair hn hA₀ hA₁ hB₀ hB₁ hf₀ hf₁ ?_ (d := (1 + X) ^ (2 * 𝓡.i) * denR (ZMod 2) n)
    (e := (1 + X) ^ 𝓡.F.κ * (1 - X ^ (2 * (n + 1))) * preF (ZMod 2) (n + 1)) ?_ ?_ hx₀ hx₁
  · refine (hu.dvd_mul_left).1 ⟨w₁ + y₁ - PowerSeries.X ^ (n + 1) * (w₀ + y₀), ?_⟩
    rw [map_ofNat]
    linear_combination hy₁ - PowerSeries.X ^ (n + 1) * hy₀
  · have h2 : (2 : PowerSeries (ZMod 2)) = 0 := by
      rw [← map_ofNat (PowerSeries.C (R := ZMod 2)) 2, show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl, map_zero]
    have h3 := congrArg red hy₀
    have h4 := congrArg red (decR_mul n)
    have h5 : red (denR ℤ n : PowerSeries ℤ) = (denR (ZMod 2) n : PowerSeries (ZMod 2)) := by
      rw [← Polynomial.polynomial_map_coe]; congr 1; simp [denR, Polynomial.map_prod]
    have h6 : red (preF ℤ (n + 1) : PowerSeries ℤ) = (preF (ZMod 2) (n + 1) : PowerSeries (ZMod 2)) := by
      rw [← Polynomial.polynomial_map_coe]; congr 1; simp [preF]
    have hX : red PowerSeries.X = PowerSeries.X := PowerSeries.map_X _
    rw [map_mul, h5, h6] at h4
    simp only [map_mul, map_add, map_pow, map_one, map_ofNat, hX, h2] at h3
    rw [Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_mul, one_sub_coe, Polynomial.coe_pow, Polynomial.coe_pow,
      Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X, ← h4]
    linear_combination (denR (ZMod 2) n : PowerSeries (ZMod 2)) * h3 +
      (1 + PowerSeries.X) ^ 𝓡.F.κ * PowerSeries.X ^ (2 * (n + 1)) * red (decR n) * (denR (ZMod 2) n : PowerSeries (ZMod 2)) * h2
  · have hodd : Odd (2 * n + 1) := ⟨n, rfl⟩
    have h1 : IsCoprime (1 - X : (ZMod 2)[X]) (Phi1 (2 * n + 1)) := cop_one_sub_X hodd
    have h2 : (1 + X : (ZMod 2)[X]) = 1 - X := (CharTwo.sub_eq_add _ _).symm
    have h3 : IsCoprime (1 - X ^ (2 * (n + 1)) : (ZMod 2)[X]) (Phi1 (2 * n + 1)) :=
      cop_one_sub hodd (by omega) (by rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring]; simp)
    rw [h2, preF]
    refine ((h1.pow_left).mul_left h3).mul_left (((IsCoprime.pow_left ?_).mul_left h1.pow_left).mul_left (cop_X (by omega)).pow_left)
    exact isCoprime_one_left.neg_left

end Quot

end

end HT
#print axioms HT.recAt_forms
