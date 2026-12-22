import HTWreathRes

/-!
# Proposition 5.10 (`prop:residue`), end

`wreath_local`: with `n = N-1`, `b = π^{2en}`, `b' = π^{en}`, `π^e ∣ κ`, the even part of the closed form has, modulo
`b`, a simple pole at `ζ` with residue `κ^n β (ζ^n Ξ^{ev}(ζ) + ζ^{n/2} (Ξ')^{ev}(ζ))`, the values being taken
modulo `b'`.
-/

namespace HT

open LaurentSeries Filter

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

attribute [local irreducible] LocE

variable {W : Type*} [CommRing W]

lemma EN_dvd {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {t : S} {L n : ℕ} (ht : t ^ L = 0)
    {f : PowerSeries R} (hf : PowerSeries.X ^ n ∣ f) : ∃ y, EN φ t L f = t ^ n * y := by
  obtain ⟨g, rfl⟩ := hf
  exact ⟨_, by rw [EN_mul φ ht, EN_X_pow φ ht]⟩

lemma EN_zero_of {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (t : S) {L : ℕ}
    {f : PowerSeries R} (hf : ∀ j < L, PowerSeries.coeff j f = 0) : EN φ t L f = 0 := by
  rw [EN_eq_sum]
  exact Finset.sum_eq_zero fun j hj => by rw [hf j (Finset.mem_range.1 hj), map_zero, zero_mul]

lemma red_prod {b c k : W} {n : ℕ} (h : b ∣ k ^ (2 * n)) {e e' : ℕ}
    {g : PowerSeries (PowerSeries W)} (hg : PowerSeries.X ^ n ∣ g) :
    redh b c (SS c k e (2 * n) g) * redh b c (SS c k e' (2 * n) g) = 0 := by
  rw [redh_SS, redh_SS]
  obtain ⟨y, hy⟩ := EN_dvd (redX b c) (tK_pow_zero (b := b) (c := c) e h) hg
  obtain ⟨y', hy'⟩ := EN_dvd (redX b c) (tK_pow_zero (b := b) (c := c) e' h) hg
  rw [hy, hy', tK_pow, tK_pow]
  have : kR b c (k ^ n) * kR b c (k ^ n) = 0 := by
    rw [← kR_pow, ← pow_add, kR_pow, ← two_mul, kR_eq_zero h]
  linear_combination xR b c ^ (e * n) * y * xR b c ^ (e' * n) * y' * this

lemma taylor_X' {S : Type*} [CommRing S] {k x r o u w d m s y z : S} (h1 : s * y * (s * y) = 0)
    (h2 : s * y * (s * z) = 0) (h3 : s * z * (s * z) = 0) :
    Xf k x (sEx r (s * y)) (sEx o (s * z)) u w (dEx x d (s * y)) (mEx x m (s * z)) =
      Xf k x r o u w d m + s * (Xr k x r o u w d m * y + Xo k x r o u w d m * z) :=
  (taylor_X h1 h2 h3).trans (by ring)

section Full
variable [IsDomain W] {c k : W} {n : ℕ} {a g T : PowerSeries (PowerSeries W)} (R : RegData c k (2 * n) a T)
  {b : W} [Nontrivial (Quo b)] (hA : ∀ x : Quo b, IsUnit x ∨ IsNilpotent x)
  (hb : ∀ x y : W, IsUnit x → b ∣ x - y → IsUnit y)

include hA hb

theorem loc_full (h : b ∣ k ^ (2 * n)) (hg : PowerSeries.X ^ n ∣ g)
    (hrel : ∀ j < 2 * n, Rel (RingHom.id W) c (rp W j) (PA (PowerSeries.coeff j a) (PowerSeries.coeff j g))) :
    LocE b c (evod (UUcl k)) (iotaX _ (redh b c R.xf) + sinv _ * iotaX _ (redh b c
      (R.xr * SS c k 2 (2 * n) g + R.xo * SS c k 1 (2 * n) g))) := by
  have hz : ∀ e e', 1 ≤ e → iR b c (SS c k e (2 * n) g) * iR b c (SS c k e' (2 * n) g) = 0 := by
    intro e e' he
    rw [iR_eq, iR_eq, ← map_mul, red_prod h hg, map_zero]
  have h1 : (sinv (mkQ b c) * iR b c (SS c k 2 (2 * n) g)) * (sinv (mkQ b c) * iR b c (SS c k 2 (2 * n) g)) = 0 := by
    linear_combination sinv (mkQ b c) ^ 2 * hz 2 2 (by omega)
  have h2 : (sinv (mkQ b c) * iR b c (SS c k 2 (2 * n) g)) * (sinv (mkQ b c) * iR b c (SS c k 1 (2 * n) g)) = 0 := by
    linear_combination sinv (mkQ b c) ^ 2 * hz 2 1 (by omega)
  have h3 : (sinv (mkQ b c) * iR b c (SS c k 1 (2 * n) g)) * (sinv (mkQ b c) * iR b c (SS c k 1 (2 * n) g)) = 0 := by
    linear_combination sinv (mkQ b c) ^ 2 * hz 1 1 (by omega)
  have hr : LocE b c (evod (rS k)) (sEx (iR b c (SS c k 2 (2 * n) a)) (sinv (mkQ b c) * iR b c (SS c k 2 (2 * n) g))) := by
    have := LocE.serK (e := 2) (by omega) h hrel
    rw [← redh_SS, ← redh_SS] at this
    exact this
  have ho : LocE b c (evod (oS k)) (sEx (iR b c (SS c k 1 (2 * n) a)) (sinv (mkQ b c) * iR b c (SS c k 1 (2 * n) g))) := by
    have := LocE.serK (e := 1) (by omega) h hrel
    rw [← redh_SS, ← redh_SS] at this
    exact this
  have h4 := LocE.Xf (loc_k b c k) (loc_x b c) hr ho (loc_uS R hA hb) (loc_wS R hA hb)
    (loc_dS R hA hb h1 hr) (loc_mS R hA hb h3 ho)
  have h7 : evod (UUcl k) = Xf (evod (PowerSeries.C k)) (evod PowerSeries.X) (evod (rS k)) (evod (oS k)) (evod (uS W))
      (evod (wS W)) (evod (dS k)) (evod (mS k)) := by
    rw [UUcl, map_Xf]
  have h7 : evod (UUcl k) = Xf (evod (PowerSeries.C k)) (evod PowerSeries.X) (evod (rS k)) (evod (oS k))
      (evod (uS W)) (evod (wS W)) (evod (dS k)) (evod (mS k)) := by
    rw [UUcl, map_Xf]
  rw [h7]
  have h5 := taylor_X' (k := iR b c ⟨PowerSeries.C k, 0⟩) (x := iR b c ⟨0, 1⟩)
    (r := iR b c (SS c k 2 (2 * n) a)) (o := iR b c (SS c k 1 (2 * n) a)) (u := iR b c R.u)
    (w := iR b c R.w) (d := iR b c R.d) (m := iR b c R.m) h1 h2 h3
  have h6 : Xr (iR b c ⟨PowerSeries.C k, 0⟩) (iR b c ⟨0, 1⟩) (iR b c (SS c k 2 (2 * n) a))
      (iR b c (SS c k 1 (2 * n) a)) (iR b c R.u) (iR b c R.w) (iR b c R.d) (iR b c R.m) = iR b c R.xr := by
    rw [RegData.xr, map_Xr]
  have h8 : Xo (iR b c ⟨PowerSeries.C k, 0⟩) (iR b c ⟨0, 1⟩) (iR b c (SS c k 2 (2 * n) a))
      (iR b c (SS c k 1 (2 * n) a)) (iR b c R.u) (iR b c R.w) (iR b c R.d) (iR b c R.m) = iR b c R.xo := by
    rw [RegData.xo, map_Xo]
  have h9 : Xf (iR b c ⟨PowerSeries.C k, 0⟩) (iR b c ⟨0, 1⟩) (iR b c (SS c k 2 (2 * n) a))
      (iR b c (SS c k 1 (2 * n) a)) (iR b c R.u) (iR b c R.w) (iR b c R.d) (iR b c R.m) = iR b c R.xf := by
    rw [RegData.xf, map_Xf]
  rw [h5, h6, h8, h9] at h4
  rw [← iR_eq, ← iR_eq, map_add, map_mul, map_mul]
  exact h4

theorem loc_reg (h : b ∣ k ^ n) (hg : ∀ j < n, PowerSeries.coeff j g = 0)
    (hrel : ∀ j < 2 * n, Rel (RingHom.id W) c (rp W j) (PA (PowerSeries.coeff j a) (PowerSeries.coeff j g)))
    (hT : ∀ j < n, Rel (RingHom.id W) c (tau W j) (PA (PowerSeries.coeff j T) 0)) :
    LocE b c (evod (Xi0 k)) (iR b c (R.xr * R.p ^ 2)) ∧
    LocE b c (evod (Xi1 k)) (iR b c (R.xo * R.p' ^ 2)) := by
  have hS : ∀ e (f : PowerSeries (PowerSeries W)), EN (redX b c) (tK b c k e) n f =
      redh b c (SS c k e (2 * n) f) := by
    intro e f
    rw [redh_SS, EN_mono (L' := 2 * n) (redX b c) (tK_pow_zero e h) (by omega)]
  have hr : ∀ e, 1 ≤ e → LocE b c (evod (serK k e (rp W))) (iR b c (SS c k e (2 * n) a)) := by
    intro e he
    have := LocE.serK he h fun j hj => hrel j (by omega)
    rw [EN_zero_of _ _ hg, map_zero, mul_zero, add_zero, hS] at this
    exact this
  have ht : ∀ e, 1 ≤ e → LocE b c (evod (serK k e (tau W))) (iR b c (SS c k e (2 * n) T)) := by
    intro e he
    have := LocE.serK (α := T) (β := 0) he h fun j hj => by
      rw [map_zero]; exact hT j hj
    rw [EN_zero_of (f := 0) _ _ (fun _ _ => map_zero _), map_zero, mul_zero, add_zero, hS] at this
    exact this
  have hd : LocE b c (evod (dS k)) (iR b c R.d) := by
    have := loc_dS R hA hb (δ := 0) (by simp) (by unfold sEx; rw [add_zero]; exact hr 2 (by omega))
    unfold dEx at this
    rwa [mul_zero, add_zero] at this
  have hm : LocE b c (evod (mS k)) (iR b c R.m) := by
    have := loc_mS R hA hb (ω := 0) (by simp) (by unfold sEx; rw [add_zero]; exact hr 1 le_rfl)
    unfold mEx at this
    rwa [mul_zero, add_zero] at this
  have hp : LocE b c (evod (PowerSeries.invOfUnit (ph0 k) 1)) (iR b c R.p) :=
    LocE.inv hA hb (re_unit (by simp [ph0, constantCoeff_serK, tau_zero]))
      (by rw [← map_mul]; exact (congrArg evod (ph0_spec k)).trans (map_one _)) (by rw [← map_mul, R.hp, map_one]) (ht 2 (by omega))
  have hp' : LocE b c (evod (PowerSeries.invOfUnit (ph1 k) 1)) (iR b c R.p') :=
    LocE.inv hA hb (re_unit (by simp [ph1, constantCoeff_serK, tau_zero]))
      (by rw [← map_mul]; exact (congrArg evod (ph1_spec k)).trans (map_one _)) (by rw [← map_mul, R.hp', map_one]) (ht 1 le_rfl)
  have hr2 : LocE b c (evod (rS k)) _ := hr 2 (by omega)
  have hr1 : LocE b c (evod (oS k)) _ := hr 1 le_rfl
  have h1 := (LocE.Xr (loc_k b c k) (loc_x b c) hr2 hr1 (loc_uS R hA hb)
    (loc_wS R hA hb) hd hm).mul (hp.pow 2)
  have h2 := (LocE.Xo (loc_k b c k) (loc_x b c) hr2 hr1 (loc_uS R hA hb)
    (loc_wS R hA hb) hd hm).mul (hp'.pow 2)
  have e1 : evod (Xi0 k) = Xr (evod (PowerSeries.C k)) (evod PowerSeries.X) (evod (rS k)) (evod (oS k)) (evod (uS W))
      (evod (wS W)) (evod (dS k)) (evod (mS k)) *
      evod (PowerSeries.invOfUnit (ph0 k) 1) ^ 2 := by rw [Xi0, map_mul, map_Xr, map_pow]
  have e2 : evod (Xi1 k) = Xo (evod (PowerSeries.C k)) (evod PowerSeries.X) (evod (rS k)) (evod (oS k)) (evod (uS W))
      (evod (wS W)) (evod (dS k)) (evod (mS k)) *
      evod (PowerSeries.invOfUnit (ph1 k) 1) ^ 2 := by rw [Xi1, map_mul, map_Xo, map_pow]
  have e3 : iR b c (R.xr * R.p ^ 2) = Xr (iR b c ⟨PowerSeries.C k, 0⟩) (iR b c ⟨0, 1⟩) (iR b c (SS c k 2 (2 * n) a))
      (iR b c (SS c k 1 (2 * n) a)) (iR b c R.u) (iR b c R.w) (iR b c R.d) (iR b c R.m) *
      iR b c R.p ^ 2 := by rw [RegData.xr, map_mul, map_Xr, map_pow]
  have e4 : iR b c (R.xo * R.p' ^ 2) = Xo (iR b c ⟨PowerSeries.C k, 0⟩) (iR b c ⟨0, 1⟩) (iR b c (SS c k 2 (2 * n) a))
      (iR b c (SS c k 1 (2 * n) a)) (iR b c R.u) (iR b c R.w) (iR b c R.d) (iR b c R.m) *
      iR b c R.p' ^ 2 := by rw [RegData.xo, map_mul, map_Xo, map_pow]
  rw [e1, e2, e3, e4]
  exact ⟨h1, h2⟩

end Full

section Value
variable {c k : W} {n : ℕ} {a g T : PowerSeries (PowerSeries W)} (R : RegData c k (2 * n) a T) {b β : W}

/-- Reduction modulo `b` and evaluation at `s = 0`. -/
def thV (b c : W) : XReg c →+* QuadraticAlgebra (Quo b) (mkQ b c) 0 :=
  qmap ((mkQ b).comp PowerSeries.constantCoeff) (by simp)

theorem residue_value (h : b ∣ k ^ (2 * n)) (hn : Even n)
    (hβ : ∀ j < 2 * n, PowerSeries.coeff j (PowerSeries.map PowerSeries.constantCoeff g *
      PowerSeries.map PowerSeries.constantCoeff T ^ 2) = if j = n then β else 0) (hn0 : n ≠ 0) :
    PowerSeries.constantCoeff (redh b c (R.xr * SS c k 2 (2 * n) g + R.xo * SS c k 1 (2 * n) g)).re =
      mkQ b (k ^ n * (β * (c ^ n * PowerSeries.constantCoeff (R.xr * R.p ^ 2).re +
        c ^ (n / 2) * PowerSeries.constantCoeff (R.xo * R.p' ^ 2).re))) := by
  have e0 : ∀ z : XReg c, PowerSeries.constantCoeff (redh b c z).re = (thV b c z).re := by
    intro z
    change PowerSeries.constantCoeff (PowerSeries.map (mkQ b) z.re) = mkQ b (PowerSeries.constantCoeff z.re)
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
  let S := QuadraticAlgebra (Quo b) (mkQ b c) 0
  have hal : ∀ y : W, thV b c ⟨PowerSeries.C y, 0⟩ = algebraMap (Quo b) S (mkQ b y) := by
    intro y
    ext1
    · exact congrArg (mkQ b) (PowerSeries.constantCoeff_C y)
    · exact map_zero _
  have hx : thV b c ⟨0, 1⟩ = (⟨0, 1⟩ : S) := by
    ext1
    · exact map_zero _
    · exact map_one _
  have hx2 : (⟨0, 1⟩ : S) ^ 2 = algebraMap (Quo b) S (mkQ b c) := by
    ext1
    · rw [sq, QuadraticAlgebra.re_mul]
      change 0 * 0 + mkQ b c * 1 * 1 = mkQ b c
      ring
    · rw [sq, QuadraticAlgebra.im_mul]
      change 0 * 1 + 1 * 0 + 0 * 1 * 1 = (0 : Quo b)
      ring
  have htt : ∀ e m, thV b c (tt c k e) ^ m = algebraMap (Quo b) S (mkQ b (k ^ m)) * (⟨0, 1⟩ : S) ^ (e * m) := by
    intro e m
    rw [tt, map_mul, map_pow, hal, hx, mul_pow, ← map_pow, ← map_pow, ← pow_mul]
  have ht0 : ∀ e, thV b c (tt c k e) ^ (2 * n) = 0 := by
    intro e; rw [htt, mkQ_eq_zero h, map_zero, zero_mul]
  let φ : W →+* S := (algebraMap (Quo b) S).comp (mkQ b)
  have hSS : ∀ e f, thV b c (SS c k e (2 * n) f) =
      EN φ (thV b c (tt c k e)) (2 * n) (PowerSeries.map PowerSeries.constantCoeff f) := by
    intro e f
    rw [SS, EN_map, EN_comp]
    congr 1
  have key : ∀ e, thV b c (SS c k e (2 * n) g) * thV b c (SS c k e (2 * n) T) ^ 2 =
      φ β * thV b c (tt c k e) ^ n := by
    intro e
    rw [hSS, hSS, sq, ← EN_mul φ (ht0 e), ← EN_mul φ (ht0 e), ← sq, EN_eq_sum,
      Finset.sum_eq_single_of_mem n (Finset.mem_range.2 (by omega))]
    · rw [hβ n (by omega), if_pos rfl]
    · intro j hj hjn
      rw [hβ j (Finset.mem_range.1 hj), if_neg hjn, map_zero, zero_mul]
  have hp := congrArg (thV b c) R.hp
  have hp' := congrArg (thV b c) R.hp'
  rw [map_mul, map_one] at hp hp'
  obtain ⟨m, rfl⟩ := hn
  have e1 : (⟨0, 1⟩ : S) ^ (1 * (m + m)) = algebraMap (Quo b) S (mkQ b (c ^ ((m + m) / 2))) := by
    rw [show (m + m) / 2 = m by omega, one_mul, ← two_mul, pow_mul, hx2, map_pow, map_pow]
  have e2 : (⟨0, 1⟩ : S) ^ (2 * (m + m)) = algebraMap (Quo b) S (mkQ b (c ^ (m + m))) := by
    rw [pow_mul, hx2, map_pow, map_pow]
  have k2 := key 2
  have k1 := key 1
  rw [htt, e2] at k2
  rw [htt, e1] at k1
  set A := thV b c (SS c k 2 (2 * (m + m)) T)
  set A' := thV b c (SS c k 1 (2 * (m + m)) T)
  set P := thV b c R.p
  set P' := thV b c R.p'
  have hf : thV b c (R.xr * SS c k 2 (2 * (m + m)) g + R.xo * SS c k 1 (2 * (m + m)) g) =
      algebraMap (Quo b) S (mkQ b (k ^ (m + m) * β * c ^ (m + m))) * thV b c (R.xr * R.p ^ 2) +
      algebraMap (Quo b) S (mkQ b (k ^ (m + m) * β * c ^ ((m + m) / 2))) * thV b c (R.xo * R.p' ^ 2) := by
    simp only [map_add, map_mul, map_pow] at k1 k2 ⊢
    change _ = φ β * _ at k1
    change _ = φ β * _ at k2
    change _ = _ * φ β * _ * _ + _ * φ β * _ * _
    linear_combination (thV b c R.xr * P ^ 2) * k2 + (thV b c R.xo * P' ^ 2) * k1 -
      thV b c R.xr * thV b c (SS c k 2 (2 * (m + m)) g) * (A * P + 1) * hp -
      thV b c R.xo * thV b c (SS c k 1 (2 * (m + m)) g) * (A' * P' + 1) * hp'
  rw [e0, hf, QuadraticAlgebra.re_add, ← Algebra.smul_def, ← Algebra.smul_def, QuadraticAlgebra.re_smul,
    QuadraticAlgebra.re_smul]
  change mkQ b _ * mkQ b _ + mkQ b _ * mkQ b _ = _
  rw [← map_mul, ← map_mul, ← map_add]
  congr 1
  ring

end Value

end

end HT

#print axioms HT.loc_full
#print axioms HT.loc_reg
#print axioms HT.residue_value
