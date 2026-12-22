import HTForms

/-!
# The odd section: the forms `X̃ = (1+q) N_0 + 2q N_1`

The coefficient of `x⁰` in `(1+x)² (N_0 + x N_1)`.  With `A = 1 + 2a, …` one has
`X̃ = 2 (x_0 + (1+q)^κ (c+e) + 2 rest)`, with the same `κ` as for `X` in `HTForms.lean`, where `a + b` stands in the
place of `c + e`.
-/

namespace HT

section
variable {S : Type*} [CommRing S]

/-- `(X̃_V(1+2a,…)/2 - x_V - (1+q)²(c+e))/2`. -/
def restVo (q a b c e : S) : S :=
  (4*q^3 - 18*q^2 + 12*q - 2)*a^2*c + (2*q + 2)*a^2*e + (2*q^3 - 9*q^2 + 7*q)*a^2 +
    (8*q^3 - 4*q^2 + 4*q)*a*b*c + (-8*q)*a*b*e + (4*q^3 - 2*q^2 - 2*q)*a*b +
    (8*q^3 - 20*q^2 + 14*q - 2)*a*c + (2 - 2*q)*a*e + (4*q^3 - 10*q^2 + 6*q)*a + (-4*q^2)*b^2*c +
    (2*q^2 + 2*q)*b^2*e + (-q^2 + q)*b^2 + (4*q^3 - 6*q^2 + 2*q)*b*c + (2*q^2 - 2*q)*b*e +
    (2*q^3 - 2*q^2)*b + (3*q^3 - 7*q^2 + 3*q - 1)*c + (-2*q)*e
/-- `(X̃_U(1+2a,…)/2 - x_U - (1+q)⁴(c+e))/2`. -/
def restUo (q a b c e : S) : S :=
  (8*q^6 - 18*q^4 - 16*q^3 + 4*q^2 + 8*q - 2)*a^2*c + (2*q^5 - 8*q^4 + 4*q^3 + 10*q^2 + 6*q + 2)*a^2*e +
    (4*q^6 + q^5 - 13*q^4 - 6*q^3 + 7*q^2 + 7*q)*a^2 + (8*q^6 + 4*q^4 + 12*q^3 + 4*q^2 + 4*q)*a*b*c +
    (4*q^5 - 8*q^4 - 4*q^3 - 16*q^2 - 8*q)*a*b*e + (4*q^6 + 2*q^5 - 2*q^4 + 4*q^3 - 6*q^2 - 2*q)*a*b +
    (12*q^6 - 16*q^4 - 10*q^3 + 6*q^2 + 10*q - 2)*a*c + (4*q^5 - 12*q^4 + 2*q^3 + 2*q^2 + 2*q + 2)*a*e +
    (6*q^6 + 2*q^5 - 14*q^4 - 4*q^3 + 4*q^2 + 6*q)*a + (-4*q^5 - 4*q^4 - 4*q^3 - 4*q^2)*b^2*c +
    (2*q^5 + 2*q^4 + 8*q^3 + 2*q^2 + 2*q)*b^2*e + (-q^5 - q^4 + 2*q^3 - q^2 + q)*b^2 +
    (4*q^6 - 4*q^5 - 2*q^4 + 2*q^3 - 2*q^2 + 2*q)*b*c + (4*q^5 - 2*q^4 + 6*q^3 - 6*q^2 - 2*q)*b*e +
    (2*q^6 - 2*q^4 + 4*q^3 - 4*q^2)*b + (4*q^6 - q^5 - 5*q^4 - 4*q^3 - 2*q^2 + q - 1)*c +
    (2*q^5 - 4*q^4 - 4*q^2 - 2*q)*e

/-- `X̃_V/2`. -/
def XVo (q a b c e : S) : S := (3*q^3 - 6*q^2 + 3*q) + (1 + q) ^ 2 * (c + e) + 2 * restVo q a b c e
/-- `X̃_U/2`. -/
def XUo (q a b c e : S) : S :=
  (4*q^6 + q^5 - 8*q^4 + 3*q) + (1 + q) ^ 4 * (c + e) + 2 * restUo q a b c e

lemma XVo_eq (q a b c e : S) :
    (1 + q) * NV0 q (1 + 2 * a) (1 + 2 * b) (1 + 2 * c) (1 + 2 * e) +
      2 * q * NV1 q (1 + 2 * a) (1 + 2 * b) (1 + 2 * c) (1 + 2 * e) = 2 * XVo q a b c e := by
  unfold NV0 NV1 R1o XVo restVo; ring

lemma XUo_eq (q a b c e : S) :
    (1 + q) * NU0 q (1 + 2 * a) (1 + 2 * b) (1 + 2 * c) (1 + 2 * e) +
      2 * q * NU1 q (1 + 2 * a) (1 + 2 * b) (1 + 2 * c) (1 + 2 * e) = 2 * XUo q a b c e := by
  unfold NU0 NU1 R1o XUo restUo; ring

variable {S' : Type*} [CommRing S'] (θ : S →+* S') (q a b c e : S)
lemma map_XVo : θ (XVo q a b c e) = XVo (θ q) (θ a) (θ b) (θ c) (θ e) := by
  simp only [XVo, restVo, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, map_neg]
lemma map_XUo : θ (XUo q a b c e) = XUo (θ q) (θ a) (θ b) (θ c) (θ e) := by
  simp only [XUo, restUo, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, map_neg]
end

end HT
#print axioms HT.XUo_eq
