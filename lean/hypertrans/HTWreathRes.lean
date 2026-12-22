import HTWreathPole

/-!
# Proposition 5.10 (`prop:residue`): the residue of the even part of the closed form
-/

namespace HT

open LaurentSeries Filter

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

attribute [local irreducible] LocE

variable {W : Type*} [CommRing W]

/-- Evaluation at `s = 0`. -/
def ev0 {A : Type*} [CommRing A] (c : A) : XReg c →+* QuadraticAlgebra A c 0 :=
  qmap PowerSeries.constantCoeff (by simp)

/-- The regular data at a point: lifts to `W⟦s⟧[ω]` of the values of `ρ(κ)`, … -/
structure RegData (c k : W) (L : ℕ) (a T : PowerSeries (PowerSeries W)) where
  u : XReg c
  w : XReg c
  d : XReg c
  m : XReg c
  p : XReg c
  p' : XReg c
  hu : (1 - ⟨0, 1⟩) * u = 1
  hw : (1 - ⟨0, 1⟩ ^ 2) * w = 1
  hd : Dl ⟨PowerSeries.C k, 0⟩ ⟨0, 1⟩ (SS c k 2 L a) * d = 1
  hm : (1 - ⟨0, 1⟩ * SS c k 1 L a) * m = 1
  hp : SS c k 2 L T * p = 1
  hp' : SS c k 1 L T * p' = 1

lemma RegData.exists [IsDomain W] (B : RootPlace W W) {c k : W} (hc : IsUnit (1 - c)) (hk : B.π ∣ k)
    {L : ℕ} (hL : L ≠ 0) {a T : PowerSeries (PowerSeries W)} (ha : PowerSeries.coeff 0 a = 1)
    (hT : PowerSeries.coeff 0 T = 1) : Nonempty (RegData c k L a T) := by
  have h2 := isUnit_one_sub_x hc
  have h1 : IsUnit (1 - (⟨0, 1⟩ : XReg c)) :=
    isUnit_of_mul_isUnit_left (y := 1 + ⟨0, 1⟩) (by convert h2 using 1; ring)
  obtain ⟨y, hy⟩ := sS_const (c := c) (k := k) (e := 2) hL ha
  obtain ⟨y', hy'⟩ := sS_const (c := c) (k := k) (e := 1) hL ha
  obtain ⟨z, hz⟩ := sS_const (c := c) (k := k) (e := 2) hL hT
  obtain ⟨z', hz'⟩ := sS_const (c := c) (k := k) (e := 1) hL hT
  obtain ⟨u, hu⟩ := h1.exists_right_inv
  obtain ⟨w, hw⟩ := h2.exists_right_inv
  obtain ⟨d, hd⟩ := (isUnit_add_k B hk h2 (-(1 - ⟨0, 1⟩ ^ 2) * ⟨0, 1⟩ ^ 2 - 2 * ⟨0, 1⟩ ^ 2 * y)).exists_right_inv
  obtain ⟨m, hm⟩ := (isUnit_add_k B hk h1 (-⟨0, 1⟩ * y')).exists_right_inv
  obtain ⟨p, hp⟩ := (isUnit_add_k B hk isUnit_one z).exists_right_inv
  obtain ⟨p', hp'⟩ := (isUnit_add_k B hk isUnit_one z').exists_right_inv
  exact ⟨⟨u, w, d, m, p, p', hu, hw, (by rw [hy]; unfold Dl; ring : _ = _).trans hd,
    (by rw [hy']; ring : _ = _).trans hm,
    by rw [hz, hp], by rw [hz', hp']⟩⟩

lemma re_unit {f : PowerSeries W} (h : PowerSeries.constantCoeff f = 1) :
    IsUnit (PowerSeries.constantCoeff (evod f).re) := by
  have : PowerSeries.constantCoeff (evod f).re = 1 := by
    rw [evod_re, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, evenPart, PowerSeries.coeff_mk, mul_zero,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, h]
  rw [this]; exact isUnit_one

/-- First order expansion of `1/Δ`. -/
def dEx {S : Type*} [CommRing S] (x d δ : S) : S := d + 2 * x ^ 2 * d ^ 2 * δ
/-- First order expansion of `1/(1-xo)`. -/
def mEx {S : Type*} [CommRing S] (x m ω : S) : S := m + x * m ^ 2 * ω
/-- A sum, with the instance path through `CommRing`. -/
def sEx {S : Type*} [CommRing S] (r δ : S) : S := r + δ

lemma inv_d {S : Type*} [CommRing S] {k x r d δ : S} (hd : Dl k x r * d = 1) (h1 : δ * δ = 0) :
    Dl k x (sEx r δ) * dEx x d δ = 1 := taylor_d hd h1
lemma inv_m {S : Type*} [CommRing S] {x o m ω : S} (hm : (1 - x * o) * m = 1) (h1 : ω * ω = 0) :
    (1 - x * sEx o ω) * mEx x m ω = 1 := taylor_m hm h1

section Reg
variable {c k : W} {L : ℕ} {a T : PowerSeries (PowerSeries W)} (R : RegData c k L a T)

/-- `𝒳_r` at the regular parts. -/
def RegData.xr : XReg c :=
  Xr ⟨PowerSeries.C k, 0⟩ ⟨0, 1⟩ (SS c k 2 L a) (SS c k 1 L a) R.u R.w R.d R.m
/-- `𝒳_o` at the regular parts. -/
def RegData.xo : XReg c :=
  Xo ⟨PowerSeries.C k, 0⟩ ⟨0, 1⟩ (SS c k 2 L a) (SS c k 1 L a) R.u R.w R.d R.m
/-- `𝒳` at the regular parts. -/
def RegData.xf : XReg c :=
  Xf ⟨PowerSeries.C k, 0⟩ ⟨0, 1⟩ (SS c k 2 L a) (SS c k 1 L a) R.u R.w R.d R.m

/-- The composite `W⟦s⟧[ω] → (W/b)((s))[ω]`. -/
def iR (b c : W) : XReg c →+* XLau (mkQ b c) := (iotaX (mkQ b c)).comp (redh b c)

lemma iR_eq (b c : W) (z : XReg c) : iR b c z = iotaX _ (redh b c z) := rfl

lemma loc_k (b c k : W) : LocE b c (evod (PowerSeries.C k)) (iR b c ⟨PowerSeries.C k, 0⟩) := by
  rw [iR_eq, redh_k]; exact LocE.kap k

lemma loc_x (b c : W) : LocE b c (evod PowerSeries.X) (iR b c ⟨0, 1⟩) := by
  rw [iR_eq, redh_x]; exact LocE.xx

variable [IsDomain W] {b : W} [Nontrivial (Quo b)] (hA : ∀ x : Quo b, IsUnit x ∨ IsNilpotent x)
  (hb : ∀ x y : W, IsUnit x → b ∣ x - y → IsUnit y)

include hA hb

lemma loc_uS : LocE b c (evod (uS W)) (iR b c R.u) := by
  refine LocE.inv hA hb (f := evod (1 - PowerSeries.X)) (Y := iR b c (1 - ⟨0, 1⟩)) ?_
    (by rw [← map_mul, uS_spec, map_one]) (by rw [← map_mul, R.hu, map_one]) ?_
  · exact re_unit (by simp)
  · rw [map_sub, map_sub, map_one evod, map_one (iR b c)]; exact LocE.one.sub (loc_x b c)

lemma loc_wS : LocE b c (evod (wS W)) (iR b c R.w) := by
  refine LocE.inv hA hb (f := evod (1 - PowerSeries.X ^ 2)) (Y := iR b c (1 - ⟨0, 1⟩ ^ 2)) ?_
    (by rw [← map_mul, wS_spec, map_one]) (by rw [← map_mul, R.hw, map_one]) ?_
  · exact re_unit (by simp)
  · rw [map_sub, map_sub, map_one evod, map_one (iR b c), map_pow evod, map_pow (iR b c)]; exact LocE.one.sub ((loc_x b c).pow 2)

/-- Inverses of `Δ` when `r` has expansion `r₀ + δ`, `δ² = 0`. -/
lemma loc_dS {δ : XLau (mkQ b c)} (hδ : δ * δ = 0)
    (hr : LocE b c (evod (rS k)) (sEx (iR b c (SS c k 2 L a)) δ)) :
    LocE b c (evod (dS k)) (dEx (iR b c ⟨0, 1⟩) (iR b c R.d) δ) := by
  have h1 : Dl (iR b c ⟨PowerSeries.C k, 0⟩) (iR b c ⟨0, 1⟩) (iR b c (SS c k 2 L a)) * iR b c R.d = 1 := by
    rw [← map_Dl, ← map_mul, R.hd, map_one]
  have h2 := inv_d h1 hδ
  have h3 := LocE.Dl (loc_k b c k) (loc_x b c) hr
  rw [← map_Dl] at h3
  exact LocE.inv hA hb (re_unit (by simp [Dl])) (by rw [← map_mul, dS_spec, map_one]) h2 h3

lemma loc_mS {ω : XLau (mkQ b c)} (hω : ω * ω = 0)
    (ho : LocE b c (evod (oS k)) (sEx (iR b c (SS c k 1 L a)) ω)) :
    LocE b c (evod (mS k)) (mEx (iR b c ⟨0, 1⟩) (iR b c R.m) ω) := by
  have h1 : (1 - iR b c ⟨0, 1⟩ * iR b c (SS c k 1 L a)) * iR b c R.m = 1 := by
    rw [← map_one (iR b c), ← map_mul, ← map_sub, ← map_mul, R.hm]
  have h2 := inv_m h1 hω
  have h3 := LocE.one.sub ((loc_x b c).mul ho)
  rw [← map_one evod, ← map_mul, ← map_sub] at h3
  exact LocE.inv hA hb (re_unit (by simp)) (by rw [← map_mul, mS_spec, map_one]) h2 h3

end Reg

end

end HT
#print axioms HT.loc_mS
