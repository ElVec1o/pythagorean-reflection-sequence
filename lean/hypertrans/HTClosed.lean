import HTNil
import HTRho

/-!
# The closed form `𝒳(ρ(κ), ρ(κ/x); κ, x)` of Section 5.4

`UUcl κ` is the right side of Theorem 5.5 (`thm:closed`), over any commutative ring.  `Xf`, `Xr`, `Xo` are
`𝒳`, `𝒳_r`, `𝒳_o`, written with `u = 1/(1-x)`, `w = 1/(1-x²)`, `d = 1/Δ`, `m = 1/(1-xo)`.
-/

namespace HT

noncomputable section

section Alg
variable {S : Type*} [CommRing S] (k x r o u w d m : S)

/-- `Δ = 1 + q - (1-q) κ q - 2 q r`, `q = x²`. -/
def Dl : S := 1 + x ^ 2 - (1 - x ^ 2) * k * x ^ 2 - 2 * x ^ 2 * r

/-- `𝒩`. -/
def Nf : S := k * (x ^ 2 - 2 + 2 * u) - k * (1 - x ^ 2) * x * r +
  x * (1 + x) ^ 2 * w ^ 2 * (1 + x ^ 2 * r ^ 2 - (1 + x ^ 2 - (1 - x ^ 2) * k) * r) -
  2 * x ^ 2 * (x + (1 + x) * k - x * r) * w * u * m *
    ((r - 1) + o * (x ^ 2 - (1 - x ^ 2) * k - x ^ 2 * r))

/-- `𝒳 = (1-q)^4 𝒩/Δ² + (1-q)^3 (1 + x r)/Δ`. -/
def Xf : S := (1 - x ^ 2) ^ 4 * Nf k x r o u w m * d ^ 2 + (1 - x ^ 2) ^ 3 * (1 + x * r) * d

/-- `𝒩_r`. -/
def Nr : S := -(k * (1 - x ^ 2) * x) +
  x * (1 + x) ^ 2 * w ^ 2 * (2 * x ^ 2 * r - (1 + x ^ 2 - (1 - x ^ 2) * k)) -
  2 * x ^ 2 * w * u * m * (-x * ((r - 1) + o * (x ^ 2 - (1 - x ^ 2) * k - x ^ 2 * r)) +
    (x + (1 + x) * k - x * r) * (1 - o * x ^ 2))

/-- `𝒩_o`. -/
def No : S := -(2 * x ^ 2 * (x + (1 + x) * k - x * r) * w * u) *
  ((x ^ 2 - (1 - x ^ 2) * k - x ^ 2 * r) * m +
    x * m ^ 2 * ((r - 1) + o * (x ^ 2 - (1 - x ^ 2) * k - x ^ 2 * r)))

/-- `𝒳_r`. -/
def Xr : S := (1 - x ^ 2) ^ 4 * (Nr k x r o u w m * d ^ 2 + 4 * x ^ 2 * Nf k x r o u w m * d ^ 3) +
  (1 - x ^ 2) ^ 3 * (x * d + 2 * x ^ 2 * (1 + x * r) * d ^ 2)

/-- `𝒳_o`. -/
def Xo : S := (1 - x ^ 2) ^ 4 * d ^ 2 * No k x r o u w m

variable {k x r o u w d m}

lemma taylor_d {δ : S} (hd : Dl k x r * d = 1) (h1 : δ * δ = 0) :
    Dl k x (r + δ) * (d + 2 * x ^ 2 * d ^ 2 * δ) = 1 := by
  unfold Dl at *
  linear_combination (1 + 2 * x ^ 2 * d * δ) * hd - 4 * x ^ 4 * d ^ 2 * h1

lemma taylor_m {ω : S} (hm : (1 - x * o) * m = 1) (h3 : ω * ω = 0) :
    (1 - x * (o + ω)) * (m + x * m ^ 2 * ω) = 1 := by
  linear_combination (1 + x * m * ω) * hm - x ^ 2 * m ^ 2 * h3

lemma taylor_N {δ ω : S} (h1 : δ * δ = 0) (h2 : δ * ω = 0) (h3 : ω * ω = 0) :
    Nf k x (r + δ) (o + ω) u w (m + x * m ^ 2 * ω) =
      Nf k x r o u w m + Nr k x r o u w m * δ + No k x r o u w m * ω := by
  -- the product `(c - x r) · m · ((r-1) + o T)`
  set C := x + (1 + x) * k - x * r with hC
  set T := x ^ 2 - (1 - x ^ 2) * k - x ^ 2 * r with hT
  set E := (r - 1) + o * T with hE
  have e1 : (r + δ - 1) + (o + ω) * (x ^ 2 - (1 - x ^ 2) * k - x ^ 2 * (r + δ)) =
      E + (1 - o * x ^ 2) * δ + T * ω := by
    rw [hE, hT]; linear_combination -x ^ 2 * h2
  have e2 : (x + (1 + x) * k - x * (r + δ)) * (m + x * m ^ 2 * ω) *
      (E + (1 - o * x ^ 2) * δ + T * ω) = C * m * E + m * (-x * E + C * (1 - o * x ^ 2)) * δ +
        C * (T * m + x * m ^ 2 * E) * ω := by
    have : x + (1 + x) * k - x * (r + δ) = C - x * δ := by rw [hC]; ring
    rw [this]
    linear_combination (-(x * m * (1 - o * x ^ 2)) - x ^ 2 * m ^ 2 * ω * (1 - o * x ^ 2)) * h1 +
      (-(x * m * T) - x ^ 2 * m ^ 2 * E + C * x * m ^ 2 * (1 - o * x ^ 2) - x ^ 2 * m ^ 2 * T * ω) * h2 +
      C * x * m ^ 2 * T * h3
  unfold Nf Nr No
  rw [e1]
  rw [← hC, ← hT, ← hE]
  linear_combination (-(2 * x ^ 2 * w * u)) * e2 + x ^ 3 * (1 + x) ^ 2 * w ^ 2 * h1

/-- Taylor's formula for `𝒳` with increments whose products vanish. -/
lemma taylor_X {δ ω : S} (h1 : δ * δ = 0) (h2 : δ * ω = 0) (h3 : ω * ω = 0) :
    Xf k x (r + δ) (o + ω) u w (d + 2 * x ^ 2 * d ^ 2 * δ) (m + x * m ^ 2 * ω) =
      Xf k x r o u w d m + Xr k x r o u w d m * δ + Xo k x r o u w d m * ω := by
  have e2 : (d + 2 * x ^ 2 * d ^ 2 * δ) ^ 2 = d ^ 2 + 4 * x ^ 2 * d ^ 3 * δ := by
    linear_combination 4 * x ^ 4 * d ^ 4 * h1
  unfold Xf
  rw [taylor_N h1 h2 h3, e2]
  unfold Xr Xo
  generalize Nf k x r o u w m = N
  generalize Nr k x r o u w m = N₁
  generalize No k x r o u w m = N₂
  linear_combination ((1 - x ^ 2) ^ 4 * N₁ * (4 * x ^ 2 * d ^ 3) +
    (1 - x ^ 2) ^ 3 * x * (2 * x ^ 2 * d ^ 2)) * h1 + (1 - x ^ 2) ^ 4 * N₂ * (4 * x ^ 2 * d ^ 3) * h2

variable {S' : Type*} [CommRing S'] (θ : S →+* S')

lemma map_Dl : θ (Dl k x r) = Dl (θ k) (θ x) (θ r) := by simp [Dl, map_ofNat]
lemma map_Nf : θ (Nf k x r o u w m) = Nf (θ k) (θ x) (θ r) (θ o) (θ u) (θ w) (θ m) := by
  simp [Nf, map_ofNat]
lemma map_Nr : θ (Nr k x r o u w m) = Nr (θ k) (θ x) (θ r) (θ o) (θ u) (θ w) (θ m) := by
  simp [Nr, map_ofNat]
lemma map_No : θ (No k x r o u w m) = No (θ k) (θ x) (θ r) (θ o) (θ u) (θ w) (θ m) := by
  simp [No, map_ofNat]
lemma map_Xf : θ (Xf k x r o u w d m) = Xf (θ k) (θ x) (θ r) (θ o) (θ u) (θ w) (θ d) (θ m) := by
  simp [Xf, map_Nf]
lemma map_Xr : θ (Xr k x r o u w d m) = Xr (θ k) (θ x) (θ r) (θ o) (θ u) (θ w) (θ d) (θ m) := by
  simp [Xr, map_Nf, map_Nr, map_ofNat]
lemma map_Xo : θ (Xo k x r o u w d m) = Xo (θ k) (θ x) (θ r) (θ o) (θ u) (θ w) (θ d) (θ m) := by
  simp [Xo, map_No]

end Alg

section Def
variable {R : Type*} [CommRing R] (k : R)

local notation "X" => (PowerSeries.X : PowerSeries R)

/-- `r = ρ(κ) = ∑ ρ_j(x²) κ^j`, `ρ_j = q^j ρ'_j`. -/
def rS : PowerSeries R := serK k 2 (rp R)
/-- `o = ρ(κ/x)`. -/
def oS : PowerSeries R := serK k 1 (rp R)
/-- `φ_0 = f(κ)`. -/
def ph0 : PowerSeries R := serK k 2 (tau R)
/-- `φ_{-1} = f(κ/x)`. -/
def ph1 : PowerSeries R := serK k 1 (tau R)

/-- `1/(1-x)`. -/
def uS (R : Type*) [CommRing R] : PowerSeries R := PowerSeries.invOfUnit (1 - PowerSeries.X) 1
/-- `1/(1-x²)`. -/
def wS (R : Type*) [CommRing R] : PowerSeries R := PowerSeries.invOfUnit (1 - PowerSeries.X ^ 2) 1
/-- `1/Δ`. -/
def dS : PowerSeries R := PowerSeries.invOfUnit (Dl (PowerSeries.C k) X (rS k)) 1
/-- `1/(1-xo)`. -/
def mS : PowerSeries R := PowerSeries.invOfUnit (1 - X * oS k) 1

/-- **The closed form of Theorem 5.5.** -/
def UUcl : PowerSeries R :=
  Xf (PowerSeries.C k) X (rS k) (oS k) (uS R) (wS R) (dS k) (mS k)

lemma uS_spec : (1 - X) * uS R = 1 := PowerSeries.mul_invOfUnit _ _ (by simp)
lemma wS_spec : (1 - X ^ 2) * wS R = 1 := PowerSeries.mul_invOfUnit _ _ (by simp)
lemma dS_spec : Dl (PowerSeries.C k) X (rS k) * dS k = 1 := PowerSeries.mul_invOfUnit _ _ (by simp [Dl])
lemma mS_spec : (1 - X * oS k) * mS k = 1 := PowerSeries.mul_invOfUnit _ _ (by simp)

lemma constantCoeff_serK (e : ℕ) (g : ℕ → PowerSeries R) :
    PowerSeries.constantCoeff (serK k e g) = PowerSeries.constantCoeff (g 0) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, serK, qsum, PowerSeries.coeff_mk]
  simp [dbl]

/-- `Ξ = 𝒳_r/φ_0²`. -/
def Xi0 : PowerSeries R := Xr (PowerSeries.C k) X (rS k) (oS k) (uS R) (wS R) (dS k) (mS k) *
  PowerSeries.invOfUnit (ph0 k) 1 ^ 2
/-- `Ξ' = 𝒳_o/φ_{-1}²`. -/
def Xi1 : PowerSeries R := Xo (PowerSeries.C k) X (rS k) (oS k) (uS R) (wS R) (dS k) (mS k) *
  PowerSeries.invOfUnit (ph1 k) 1 ^ 2

lemma ph0_spec : ph0 k * PowerSeries.invOfUnit (ph0 k) 1 = 1 :=
  PowerSeries.mul_invOfUnit _ _ (by simp [ph0, constantCoeff_serK, tau_zero])
lemma ph1_spec : ph1 k * PowerSeries.invOfUnit (ph1 k) 1 = 1 :=
  PowerSeries.mul_invOfUnit _ _ (by simp [ph1, constantCoeff_serK, tau_zero])

/-- `Ξ' ≡ 2 κ² x²` modulo `x³`. -/
lemma Xi1_coeff : PowerSeries.coeff 2 (Xi1 k) = 2 * k ^ 2 := by
  have cst : ∀ {a b : PowerSeries R}, a * b = 1 → PowerSeries.constantCoeff a = 1 →
      PowerSeries.constantCoeff b = 1 := by
    intro a b h h0
    have := congrArg PowerSeries.constantCoeff h
    rwa [map_mul, h0, one_mul, map_one] at this
  have hu := cst (uS_spec (R := R)) (by simp)
  have hw := cst (wS_spec (R := R)) (by simp)
  have hd := cst (dS_spec k) (by simp [Dl])
  have hm := cst (mS_spec k) (by simp)
  have hp := cst (ph1_spec k) (by simp [ph1, constantCoeff_serK, tau_zero])
  have e : Xi1 k = X ^ 2 * (-((1 - X ^ 2) ^ 4 * dS k ^ 2 * (2 * (X + (1 + X) * PowerSeries.C k -
      X * rS k) * wS R * uS R) * ((X ^ 2 - (1 - X ^ 2) * PowerSeries.C k - X ^ 2 * rS k) * mS k +
        X * mS k ^ 2 * ((rS k - 1) + oS k * (X ^ 2 - (1 - X ^ 2) * PowerSeries.C k - X ^ 2 * rS k))) *
      PowerSeries.invOfUnit (ph1 k) 1 ^ 2)) := by
    unfold Xi1 Xo No; ring
  rw [e, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp only [map_neg, map_mul, map_sub, map_add, map_pow, map_one, hu, hw, hd, hm, hp,
    PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C, map_ofNat]
  ring

lemma map_invOfUnit {S : Type*} [CommRing S] (i : R →+* S) {f : PowerSeries R}
    (hf : PowerSeries.constantCoeff f = 1) : PowerSeries.map i (PowerSeries.invOfUnit f 1) =
      PowerSeries.invOfUnit (PowerSeries.map i f) 1 := by
  have h1 := congrArg (PowerSeries.map i) (PowerSeries.mul_invOfUnit f 1 (by simpa using hf))
  have h2 := PowerSeries.mul_invOfUnit (PowerSeries.map i f) 1 (by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hf]; simp)
  rw [map_mul, map_one] at h1
  calc _ = PowerSeries.map i (PowerSeries.invOfUnit f 1) *
        (PowerSeries.map i f * PowerSeries.invOfUnit (PowerSeries.map i f) 1) := by rw [h2, mul_one]
    _ = _ := by rw [← mul_assoc, mul_comm _ (PowerSeries.map i f), h1, one_mul]

lemma map_UUcl {S : Type*} [CommRing S] (i : R →+* S) (k : R) :
    PowerSeries.map i (UUcl k) = UUcl (i k) := by
  have h1 : PowerSeries.map i (rS k) = rS (i k) := by simp [rS, map_serK, map_rp]
  have h2 : PowerSeries.map i (oS k) = oS (i k) := by simp [oS, map_serK, map_rp]
  rw [UUcl, map_Xf, h1, h2, uS, wS, dS, mS, map_invOfUnit _ (by simp), map_invOfUnit _ (by simp),
    map_invOfUnit _ (by simp [Dl]), map_invOfUnit _ (by simp), map_Dl]
  simp only [map_sub, map_one, map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_C, h1, h2]
  rfl

end Def

end

end HT

#print axioms HT.taylor_X
#print axioms HT.Xi1_coeff
#print axioms HT.map_UUcl
