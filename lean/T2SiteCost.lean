/-
T2SiteCost.lean  --  core Lean 4 (v4.13.0), NO imports, no Mathlib, no native_decide.

Source: private/improve_2026-12-09/T2/SCOUT.md, section 1.1 (local cost) and section 3.3
(marker site), with the bookkeeping correction of T2/STEP2_REPORT.md.

Model (SCOUT 1.1).  An edge-lamplighter word is a walk on Z.  At a site with `mL`, `mR`
crossings of its two edges the visits are `p` pass-throughs and `(mL+mR-2p)/2` U-turns, with
`p ≤ min(mL,mR)` and `p ≡ mL ≡ mR (mod 2)`.  Site cost: `c_pass*p + c_turn*(mL+mR-2p)/2`.
Here `cp = c_pass`, `ct = c_turn`.

Proved:
  * `site_min_additive`   (ct ≤ cp): the minimum over admissible p is
        ct*((mL+mR)/2) + (cp-ct)*(mL % 2)          [p minimal, 0 or 1 by parity].
  * `site_min_sigma`      (cp ≤ ct): the minimum is  cp*min + ct*((max-min)/2)  [p = min];
    `site_min_sigma2` gives the doubled form of  sigma = A*max + B*min,  A = ct/2, B = cp - ct/2:
        2*v + ct*min = ct*max + 2*(cp*min).
    (At cp = ct both statements hold and agree.)
  * `marker_min` (cp ≤ ct): the marker-site identity
        min(sigma(mL, mR-1), sigma(mL-1, mR)) = sigma(mL, mR) - A,
    stated doubled:  2*min v1 v2 + ct*min(mL,mR) + ct = ct*max(mL,mR) + 2*(cp*min(mL,mR)),
    where v1, v2 are the minimal site costs of the two options (mL+mR odd).
  * `exp2_shift`: the STEP2 correction, exponent bookkeeping only (see the docstring there).

NOT covered (see T2/LEAN_REPORT.md): the factorisation of the weight into
d_T, d_B, rho^|eta-eta'| (no x-powers, no series), the sum over configurations, the label
multiplicities, the marker identity for ct < cp.
-/

namespace T2SiteCost

/-- Site cost with `p` pass-throughs.  When `mL ≡ mR (mod 2)` and `p ≤ min`, `mL+mR-2p` is
even and no truncation happens. -/
def siteCost (cp ct mL mR p : Nat) : Nat :=
  cp * p + ct * ((mL + mR - 2 * p) / 2)

/-- Admissible pass-through counts (SCOUT 1.1): `p ≤ min(mL,mR)`, `p ≡ mL ≡ mR (mod 2)`. -/
def Adm (mL mR p : Nat) : Prop :=
  p ≤ mL ∧ p ≤ mR ∧ mL % 2 = mR % 2 ∧ p % 2 = mL % 2

/-- `v` is the minimum over admissible `p` of the site cost. -/
def IsSiteMin (cp ct mL mR v : Nat) : Prop :=
  (∃ p, Adm mL mR p ∧ siteCost cp ct mL mR p = v) ∧
  ∀ p, Adm mL mR p → v ≤ siteCost cp ct mL mR p

/-! ## Algebra helpers -/

theorem cost_split_up (cp ct c p s : Nat) (hc : cp = ct + c) (hp : p ≤ s) :
    cp * p + ct * (s - p) = ct * s + c * p := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hp
  have h1 : p + r - p = r := by omega
  rw [h1, hc, Nat.add_mul, Nat.mul_add]
  omega

theorem cost_split_down (cp ct c q h : Nat) (hc : ct = cp + c) (p : Nat) :
    cp * (p + q) + ct * h ≤ cp * p + ct * (h + q) := by
  subst hc
  simp only [Nat.mul_add, Nat.add_mul]
  omega

/-! ## Case ct ≤ cp : additive form -/

theorem site_min_additive (cp ct mL mR : Nat) (hle : ct ≤ cp) (hpar : mL % 2 = mR % 2) :
    IsSiteMin cp ct mL mR (ct * ((mL + mR) / 2) + (cp - ct) * (mL % 2)) := by
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hle
  have hcc : cp - ct = c := by omega
  rw [hcc]
  constructor
  · refine ⟨mL % 2, ⟨by omega, by omega, hpar, by omega⟩, ?_⟩
    unfold siteCost
    have h1 : (mL + mR - 2 * (mL % 2)) / 2 = (mL + mR) / 2 - mL % 2 := by omega
    rw [h1]
    exact cost_split_up cp ct c (mL % 2) ((mL + mR) / 2) hc.symm.symm (by omega)
  · intro p ⟨h1, h2, h3, h4⟩
    unfold siteCost
    have h5 : (mL + mR - 2 * p) / 2 = (mL + mR) / 2 - p := by omega
    rw [h5, cost_split_up cp ct c p ((mL + mR) / 2) hc.symm.symm (by omega)]
    have : mL % 2 ≤ p := by omega
    have := Nat.mul_le_mul_left c this
    omega

/-! ## Case cp ≤ ct : p = min -/

theorem site_min_sigma (cp ct mL mR : Nat) (hle : cp ≤ ct) (hpar : mL % 2 = mR % 2) :
    IsSiteMin cp ct mL mR (cp * min mL mR + ct * ((max mL mR - min mL mR) / 2)) := by
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hle
  constructor
  · refine ⟨min mL mR, ⟨by omega, by omega, hpar, by omega⟩, ?_⟩
    unfold siteCost
    have h1 : (mL + mR - 2 * min mL mR) / 2 = (max mL mR - min mL mR) / 2 := by omega
    rw [h1]
  · intro p ⟨h1, h2, _, h4⟩
    unfold siteCost
    have hq : p + (min mL mR - p) = min mL mR := by omega
    have hh : (mL + mR - 2 * p) / 2 = (max mL mR - min mL mR) / 2 + (min mL mR - p) := by omega
    rw [hh, ← hq]
    have key := cost_split_down cp ct c (min mL mR - p) ((max mL mR - min mL mR) / 2) hc p
    rw [hq] at key ⊢
    -- goal: cp * min + ct * h ≤ cp * p + ct * (h + (min - p))
    exact key

/-- Doubled form of `sigma = A*max + B*min`, `A = ct/2`, `B = cp - ct/2`, over `Nat` (no
subtraction): `2*v + ct*min = ct*max + 2*(cp*min)`, i.e. `2*v = ct*max + (2*cp - ct)*min`. -/
theorem site_min_sigma2 (cp ct mL mR v : Nat) (hle : cp ≤ ct) (hpar : mL % 2 = mR % 2)
    (hv : IsSiteMin cp ct mL mR v) :
    2 * v + ct * min mL mR = ct * max mL mR + 2 * (cp * min mL mR) := by
  -- minimum value is unique
  have hm := site_min_sigma cp ct mL mR hle hpar
  have heq : v = cp * min mL mR + ct * ((max mL mR - min mL mR) / 2) := by
    obtain ⟨⟨p, hp, hpv⟩, hv2⟩ := hv
    obtain ⟨⟨p', hp', hpv'⟩, hm2⟩ := hm
    have a1 := hv2 p' hp'
    have a2 := hm2 p hp
    omega
  obtain ⟨h, hh⟩ : ∃ h, max mL mR = min mL mR + 2 * h :=
    ⟨(max mL mR - min mL mR) / 2, by omega⟩
  have h2 : (max mL mR - min mL mR) / 2 = h := by omega
  rw [h2] at heq
  rw [heq, hh]
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm ct 2 h]
  omega

/-! ## Marker site -/

theorem marker_min (cp ct mL mR v1 v2 : Nat) (hle : cp ≤ ct) (h1 : 1 ≤ mL) (h2 : 1 ≤ mR)
    (hpar : mL % 2 ≠ mR % 2)
    (hv1 : IsSiteMin cp ct mL (mR - 1) v1) (hv2 : IsSiteMin cp ct (mL - 1) mR v2) :
    2 * min v1 v2 + ct * min mL mR + ct = ct * max mL mR + 2 * (cp * min mL mR) := by
  have e1 := site_min_sigma2 cp ct mL (mR - 1) v1 hle (by omega) hv1
  have e2 := site_min_sigma2 cp ct (mL - 1) mR v2 hle (by omega) hv2
  obtain ⟨l, rfl⟩ : ∃ l, mL = l + 1 := ⟨mL - 1, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, mR = r + 1 := ⟨mR - 1, by omega⟩
  have hl : l + 1 - 1 = l := by omega
  have hr : r + 1 - 1 = r := by omega
  rw [hl] at e2
  rw [hr] at e1
  rcases Nat.lt_or_ge r l with hlt | hge
  · -- r < l : mL = l+1 is the larger
    have a1 : min (l + 1) r = r := by omega
    have a2 : max (l + 1) r = l + 1 := by omega
    have b1 : min l (r + 1) = r + 1 := by omega
    have b2 : max l (r + 1) = l := by omega
    have c1 : min (l + 1) (r + 1) = r + 1 := by omega
    have c2 : max (l + 1) (r + 1) = l + 1 := by omega
    rw [a1, a2] at e1
    rw [b1, b2] at e2
    rw [c1, c2]
    simp only [Nat.mul_add, Nat.mul_one] at e1 e2 ⊢
    omega
  · have hl' : l < r := by omega
    have a1 : min (l + 1) r = l + 1 := by omega
    have a2 : max (l + 1) r = r := by omega
    have b1 : min l (r + 1) = l := by omega
    have b2 : max l (r + 1) = r + 1 := by omega
    have c1 : min (l + 1) (r + 1) = l + 1 := by omega
    have c2 : max (l + 1) (r + 1) = r + 1 := by omega
    rw [a1, a2] at e1
    rw [b1, b2] at e2
    rw [c1, c2]
    simp only [Nat.mul_add, Nat.mul_one] at e1 e2 ⊢
    omega

/-! ## STEP2 correction: sector-dependent offset (exponent bookkeeping only)

`s0`, `sk` are the DOUBLED exponents `2*sigma` of the two marker sites (0 and k).
True weight (SCOUT 1.2 + STEP2): for `k ≥ 1` each marker site costs `sigma - A`, i.e. doubled
`s - ct`; for `k = 0` the single marker site costs `sigma(mL,mR)` (no subtraction).
Factored weight: every marker site uses `sigma`.  `base` is the doubled exponent of everything
else.  Exponents are `Int` (the doubled true exponent may be formally smaller by `ct`).
Conclusion: factored exponent = true exponent + (2*ct if k ≥ 1, 0 if k = 0) in doubled units,
i.e. factored = true * x^(c_turn) for k ≥ 1 and no shift for k = 0.
This is bookkeeping about the two exponents; it does not formalise the factorisation itself. -/

def trueExp2 (ct k : Nat) (base s0 sk : Int) : Int :=
  if k = 0 then base + s0 else base + (s0 - ct) + (sk - ct)

def factExp2 (k : Nat) (base s0 sk : Int) : Int :=
  if k = 0 then base + s0 else base + s0 + sk

theorem exp2_shift (ct k : Nat) (base s0 sk : Int) :
    factExp2 k base s0 sk = trueExp2 ct k base s0 sk + (if k = 0 then 0 else 2 * (ct : Int)) := by
  unfold factExp2 trueExp2
  by_cases hk : k = 0 <;> simp [hk] <;> omega

theorem exp2_shift_k0 (ct : Nat) (base s0 sk : Int) :
    factExp2 0 base s0 sk = trueExp2 ct 0 base s0 sk := by
  simp [factExp2, trueExp2]

theorem exp2_shift_pos (ct k : Nat) (hk : 1 ≤ k) (base s0 sk : Int) :
    factExp2 k base s0 sk = trueExp2 ct k base s0 sk + 2 * (ct : Int) := by
  have : k ≠ 0 := by omega
  simp [factExp2, trueExp2, this]
  omega

end T2SiteCost

#print axioms T2SiteCost.site_min_additive
#print axioms T2SiteCost.site_min_sigma
#print axioms T2SiteCost.site_min_sigma2
#print axioms T2SiteCost.marker_min
#print axioms T2SiteCost.exp2_shift
#print axioms T2SiteCost.exp2_shift_k0
#print axioms T2SiteCost.exp2_shift_pos
