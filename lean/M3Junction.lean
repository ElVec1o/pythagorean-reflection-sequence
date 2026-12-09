/-
M3Junction.lean  --  Mathlib-free (Lean core v4.13.0).  Imports M3Split.

paper2b app:M3prime, the junction-site analysis of the three sectors (\S app:kpos,
\S app:kneg, \S app:k0).  Notation: u = c^L_1 = d_{k_- - 1}, v = c^R_1 = d_{k_+},
[δ=0] = `!delta`, [δ=1] = `delta`.

Sector k > 0 (`sec_pos`):
  near site 0:  cost max(|u - 1|, |d_0|), never a cut              (eq:app-k+near data)
  far site k:   cost max(|d_{k-1} + ε[δ=0]|, |v - ε[δ=1]|),
                counted cut  ⟺  δ = 0 ∧ d_{k-1} = -ε ∧ v = 0 ∧ r > 0
Sector k < 0 (`sec_neg`):
  near site 0:  cost max(|d_{-1} - 1|, |v|),  counted cut ⟺ d_{-1} = 1 ∧ v = 0 ∧ r > 0
  far site k:   cost max(|u + ε[δ=0]|, |d_k - ε[δ=1]|),
                counted cut  ⟺  δ = 1 ∧ u = 0 ∧ d_k = ε ∧ ℓ > 0
Sector k = 0 (`sec_zero`, the "site-0 cost by branch" table and the χ table):
  site 0 cost max(|u - 1 + ε[δ=0]|, |v - ε[δ=1]|),
  SF ⟺ δ = 0 ∧ ℓ = 0 ∧ r > 0                                       (`SF_iff_k0`)
  χ := J(0) + [SF ∧ cut 0]  =  [δ = 0 ∧ v = 0 ∧ u = 1 - ε ∧ r > 0]   (the printed summary:
  "the right Z weight is y g S exactly when δ=0, ε=+1 and u=0, or δ=0, ε=-1 and u=+2").

Combined with M3Split these give, per sector, x^{lRTrue} y^{cTrue} as the product of the
chain weights, the travel block and the junction factors (`pointwise_pos`, `pointwise_neg`,
`pointwise_zero`).
-/
import M3Split

namespace M3
namespace Elt
variable (g : Elt)

/-- [δ = 0] as an integer -/
def d0 : Int := if g.delta then 0 else 1
/-- [δ = 1] as an integer -/
def d1 : Int := if g.delta then 1 else 0

theorem km_pos (hk : 0 < g.k) : g.km = 0 := by simp [km]; omega
theorem kp_pos (hk : 0 < g.k) : g.kp = g.k := by simp [kp]; omega
theorem km_neg (hk : g.k < 0) : g.km = g.k := by simp [km]; omega
theorem kp_neg (hk : g.k < 0) : g.kp = 0 := by simp [kp]; omega

/-! ### site formulas at the two junction sites (all sectors) -/

theorem alpha0 : g.alpha 0 = g.d (-1) - 1 + g.eps * (if g.k = 0 then g.d0 else 0) := by
  simp only [alpha, vArr, vL, vD, d0]
  by_cases hk : g.k = 0 <;> by_cases hd : g.delta <;> simp [hk, hd, eq_comm]
theorem beta0 : g.beta 0 = g.d 0 - g.eps * (if g.k = 0 then g.d1 else 0) := by
  simp only [beta, vR, vD, d1]
  by_cases hk : g.k = 0 <;> by_cases hd : g.delta <;> simp [hk, hd, eq_comm]
theorem Phi0 : g.Phi 0 = g.f (-1) + 1 - (if g.k = 0 then g.d0 else 0) := by
  simp only [Phi, vArr, vL, vD, d0]
  by_cases hk : g.k = 0 <;> by_cases hd : g.delta <;> simp [hk, hd, eq_comm]

theorem alphak (hk : g.k ≠ 0) : g.alpha g.k = g.d (g.k - 1) + g.eps * g.d0 := by
  simp only [alpha, vArr, vL, vD, d0, hk, if_false]
  by_cases hd : g.delta <;> simp [hd]
theorem betak : g.beta g.k = g.d g.k - g.eps * g.d1 := by
  simp only [beta, vR, vD, d1]
  by_cases hd : g.delta <;> simp [hd]
theorem Phik (hk : g.k ≠ 0) : g.Phi g.k = g.f (g.k - 1) - g.d0 := by
  simp only [Phi, vArr, vL, vD, d0, hk, if_false]
  by_cases hd : g.delta <;> simp [hd]

theorem d0_d1 : (g.d0 = 1 ∧ g.d1 = 0 ∧ g.delta = false) ∨ (g.d0 = 0 ∧ g.d1 = 1 ∧ g.delta = true) := by
  simp only [d0, d1]; by_cases hd : g.delta <;> simp [hd]

theorem cL1 : g.cL 1 = g.d (g.km - 1) := by simp [cL]
theorem cR1 : g.cR 1 = g.d g.kp := by simp [cR]

/-! ### sector k > 0 -/

theorem sec_pos (hk : 0 < g.k) :
    g.site 0 = max (g.cL 1 - 1).natAbs (g.d 0).natAbs ∧ g.J 0 = 0 ∧
    g.site g.k = max (g.d (g.k - 1) + g.eps * g.d0).natAbs (g.cR 1 - g.eps * g.d1).natAbs ∧
    g.J g.k = (if g.delta = false ∧ g.d (g.k - 1) = -g.eps ∧ g.cR 1 = 0 ∧ 0 < g.r then 1 else 0) := by
  have hk0 : g.k ≠ 0 := by omega
  have hkm := g.km_pos hk; have hkp := g.kp_pos hk
  have hf1 : g.f (-1) = 0 := g.f_zero_off (Or.inl (by omega))
  have hfk : g.f (g.k - 1) = 1 := by
    have := trav_cases g.k (g.k - 1); simp only [f]; omega
  have ho := g.junction_open
  have hdd := g.d0_d1
  rw [hkm, hkp] at ho
  rw [g.cL1, g.cR1, hkm, hkp]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [site, alpha0, beta0, hk0, if_false]; simp
  · simp only [J]; rw [if_neg]; intro h; have := h.1.2.2; rw [Phi0] at this; simp [hk0, hf1] at this
  · simp only [site, alphak g hk0, betak]
  · simp only [J, cut, alphak g hk0, betak, Phik g hk0, hfk]
    have hr := ho.2
    have heps := g.heps
    by_cases hc : g.delta = false ∧ g.d (g.k - 1) = -g.eps ∧ g.d g.k = 0 ∧ 0 < g.r
    · rw [if_pos hc, if_pos]
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · rcases hdd with h | h
        · rw [h.1, hc.2.1]; rcases heps with e | e <;> rw [e] <;> decide
        · exact absurd h.2.2 (by rw [hc.1]; decide)
      · rcases hdd with h | h
        · rw [h.2.1, hc.2.2.1]; omega
        · exact absurd h.2.2 (by rw [hc.1]; decide)
      · rcases hdd with h | h
        · rw [h.1]; omega
        · exact absurd h.2.2 (by rw [hc.1]; decide)
      · exact (hr.2 ⟨hc.2.2.2, Or.inl (by omega)⟩)
    · rw [if_neg hc, if_neg]
      rintro ⟨⟨ha, hb, hp⟩, hin⟩
      apply hc
      have hr' := (hr.1 hin).1
      rcases hdd with h | h
      · rw [h.1] at ha hp; rw [h.2.1] at hb
        refine ⟨h.2.2, by rcases heps with e | e <;> rw [e] at ha ⊢ <;> omega, by omega, hr'⟩
      · rw [h.1] at hp; omega

/-! ### sector k < 0 -/

theorem sec_neg (hk : g.k < 0) :
    g.site 0 = max (g.d (-1) - 1).natAbs (g.cR 1).natAbs ∧
    g.J 0 = (if g.d (-1) = 1 ∧ g.cR 1 = 0 ∧ 0 < g.r then 1 else 0) ∧
    g.site g.k = max (g.cL 1 + g.eps * g.d0).natAbs (g.d g.k - g.eps * g.d1).natAbs ∧
    g.J g.k = (if g.delta = true ∧ g.cL 1 = 0 ∧ g.d g.k = g.eps ∧ 0 < g.ell then 1 else 0) := by
  have hk0 : g.k ≠ 0 := by omega
  have hkm := g.km_neg hk; have hkp := g.kp_neg hk
  have hf1 : g.f (-1) = -1 := by have := trav_cases g.k (-1); simp only [f]; omega
  have hfk : g.f (g.k - 1) = 0 := g.f_zero_off (Or.inl (by omega))
  have ho := g.junction_open
  have hdd := g.d0_d1
  have heps := g.heps
  rw [hkm, hkp] at ho
  rw [g.cL1, g.cR1, hkm, hkp]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [site, alpha0, beta0, hk0, if_false]; simp
  · simp only [J, cut, alpha0, beta0, Phi0, hk0, if_false, hf1]
    by_cases hc : g.d (-1) = 1 ∧ g.d 0 = 0 ∧ 0 < g.r
    · rw [if_pos hc, if_pos]
      exact ⟨⟨by omega, by omega, by omega⟩, ho.2.2 ⟨hc.2.2, Or.inl (by omega)⟩⟩
    · rw [if_neg hc, if_neg]
      rintro ⟨⟨ha, hb, _⟩, hin⟩
      exact hc ⟨by omega, by omega, (ho.2.1 hin).1⟩
  · simp only [site, alphak g hk0, betak]
  · simp only [J, cut, alphak g hk0, betak, Phik g hk0, hfk]
    by_cases hc : g.delta = true ∧ g.d (g.k - 1) = 0 ∧ g.d g.k = g.eps ∧ 0 < g.ell
    · rw [if_pos hc, if_pos]
      rcases hdd with h | h
      · exact absurd h.2.2 (by rw [hc.1]; decide)
      · refine ⟨⟨?_, ?_, ?_⟩, ho.1.2 ⟨hc.2.2.2, Or.inl (by omega)⟩⟩
        · rw [h.1, hc.2.1]; omega
        · rw [h.2.1, hc.2.2.1]; omega
        · rw [h.1]; omega
    · rw [if_neg hc, if_neg]
      rintro ⟨⟨ha, hb, hp⟩, hin⟩
      apply hc
      have hl := (ho.1.1 hin).1
      rcases hdd with h | h
      · rw [h.1] at hp; omega
      · rw [h.1] at ha; rw [h.2.1] at hb
        exact ⟨h.2.2, by omega, by omega, hl⟩

/-! ### sector k = 0 -/

/-- with k = 0: all deposits left of 0 vanish iff ℓ = 0 -/
theorem left_empty_iff (hk : g.k = 0) : (∀ j, j < 0 → g.d j = 0) ↔ g.ell = 0 := by
  have hsp := g.span
  have hkm : g.km = 0 := by simp only [km, hk]; omega
  constructor
  · intro h
    by_cases hl : g.ell = 0
    · exact hl
    · rcases hsp.2.2.1.2 with h0 | h0
      · exact h0
      · exfalso; apply h0; simp only [cL, hkm]; exact h _ (by omega)
  · intro h j hj
    have := hsp.2.2.1.1 (0 - j).toNat (by omega)
    simp only [cL, hkm] at this
    rwa [show (0 : Int) - ((0 - j).toNat : Nat) = j by omega] at this

/-- with k = 0: some deposit at an edge ≥ 0 iff r > 0 -/
theorem right_nonempty_iff (hk : g.k = 0) : (∃ j, 0 ≤ j ∧ g.d j ≠ 0) ↔ 0 < g.r := by
  have hsp := g.span
  have hkp : g.kp = 0 := by simp only [kp, hk]; omega
  constructor
  · rintro ⟨j, hj0, hj⟩
    by_cases hr : g.r = 0
    · exfalso; apply hj
      have := hsp.2.2.2.1 (j + 1).toNat (by omega)
      simp only [cR, hkp] at this
      rwa [show (0 : Int) - 1 + ((j + 1).toNat : Nat) = j by omega] at this
    · omega
  · intro hr
    rcases hsp.2.2.2.2 with h | h
    · omega
    · exact ⟨0 - 1 + g.r, by omega, by simpa [cR, hkp] using h⟩

theorem SF_iff_k0 (hk : g.k = 0) : g.SFb ↔ (g.delta = false ∧ g.ell = 0 ∧ 0 < g.r) := by
  rw [SFb_iff]; unfold SF
  rw [g.left_empty_iff hk, g.right_nonempty_iff hk]
  simp [hk]

theorem sec_zero (hk : g.k = 0) :
    g.site 0 = max (g.cL 1 - 1 + g.eps * g.d0).natAbs (g.cR 1 - g.eps * g.d1).natAbs ∧
    (g.cut 0 ↔ g.delta = false ∧ g.cR 1 = 0 ∧ g.cL 1 = 1 - g.eps) ∧
    g.J 0 + (if g.SFb ∧ g.cut 0 then 1 else 0)
      = (if g.delta = false ∧ g.cR 1 = 0 ∧ g.cL 1 = 1 - g.eps ∧ 0 < g.r then 1 else 0) := by
  have hkm : g.km = 0 := by simp only [km, hk]; omega
  have hkp : g.kp = 0 := by simp only [kp, hk]; omega
  have hf1 : g.f (-1) = 0 := by simp [f, trav, hk]
  have ho := g.junction_open
  rw [hkm, hkp] at ho
  have hdd := g.d0_d1
  have heps := g.heps
  have hsf := g.SF_iff_k0 hk
  rw [g.cL1, g.cR1, hkm, hkp]
  have hcut : g.cut 0 ↔ g.delta = false ∧ g.d 0 = 0 ∧ g.d (0 - 1) = 1 - g.eps := by
    simp only [cut, alpha0, beta0, Phi0, hk, if_true, hf1]
    rcases hdd with h | h
    · rw [h.1, h.2.1]; simp only [h.2.2]
      constructor
      · rintro ⟨ha, hb, _⟩; exact ⟨trivial, by omega, by simp at ha ⊢; omega⟩
      · rintro ⟨_, hb, ha⟩; simp at ha ⊢; omega
    · rw [h.1, h.2.1]; simp only [h.2.2]; simp
  refine ⟨?_, hcut, ?_⟩
  · simp only [site, alpha0, beta0, hk, if_true]; simp
  · simp only [J]
    by_cases hc : g.cut 0
    · have hc' := hcut.1 hc
      by_cases hr : 0 < g.r
      · have hZ : g.delta = false ∧ g.d 0 = 0 ∧ g.d (0 - 1) = 1 - g.eps ∧ 0 < g.r :=
          ⟨hc'.1, hc'.2.1, hc'.2.2, hr⟩
        by_cases hl : 0 < g.ell
        · have hX : g.cut 0 ∧ g.A < 0 ∧ 0 < g.B + 1 := ⟨hc, ho.1.2 ⟨hl, Or.inr hr⟩⟩
          have hY : ¬ (g.SFb ∧ g.cut 0) := fun h => by have := (hsf.1 h.1).2.1; omega
          rw [if_pos hX, if_neg hY, if_pos hZ]
        · have hX : ¬ (g.cut 0 ∧ g.A < 0 ∧ 0 < g.B + 1) := fun h => by
            have := (ho.1.1 h.2).1; omega
          have hY : g.SFb ∧ g.cut 0 := ⟨hsf.2 ⟨hc'.1, by omega, hr⟩, hc⟩
          rw [if_neg hX, if_pos hY, if_pos hZ]
      · have hZ : ¬ (g.delta = false ∧ g.d 0 = 0 ∧ g.d (0 - 1) = 1 - g.eps ∧ 0 < g.r) :=
          fun h => hr h.2.2.2
        have hX : ¬ (g.cut 0 ∧ g.A < 0 ∧ 0 < g.B + 1) := fun h => by
          have := (ho.1.1 h.2).2; omega
        have hY : ¬ (g.SFb ∧ g.cut 0) := fun h => hr (hsf.1 h.1).2.2
        rw [if_neg hX, if_neg hY, if_neg hZ]
    · have hZ : ¬ (g.delta = false ∧ g.d 0 = 0 ∧ g.d (0 - 1) = 1 - g.eps ∧ 0 < g.r) :=
        fun h => hc (hcut.2 ⟨h.1, h.2.1, h.2.2.1⟩)
      have hX : ¬ (g.cut 0 ∧ g.A < 0 ∧ 0 < g.B + 1) := fun h => hc h.1
      have hY : ¬ (g.SFb ∧ g.cut 0) := fun h => hc h.2
      rw [if_neg hX, if_neg hY, if_neg hZ]

/-! ### the pointwise product formula, per sector -/

theorem SFb_false (hk : g.k ≠ 0) : ¬ g.SFb := fun h => hk h.1

/-- **Sector k > 0**: x^{lRTrue} y^{cTrue} = ω(c^L) ω(c^R) · travel · near · far. -/
theorem pointwise_pos (hk : 0 < g.k) :
    g.lRTrue = omegaL g.cL g.ell + omegaL g.cR g.r + g.travelW
        + max (g.cL 1 - 1).natAbs (g.d 0).natAbs
        + max (g.d (g.k - 1) + g.eps * g.d0).natAbs (g.cR 1 - g.eps * g.d1).natAbs ∧
    g.cTrue = gammaC g.cL g.ell + gammaC g.cR g.r
        + (if g.delta = false ∧ g.d (g.k - 1) = -g.eps ∧ g.cR 1 = 0 ∧ 0 < g.r then 1 else 0) := by
  have hk0 : g.k ≠ 0 := by omega
  have hs := g.sec_pos hk
  have hkm := g.km_pos hk; have hkp := g.kp_pos hk
  constructor
  · rw [g.lR_split, hkm, hkp, if_neg hk0, hs.1, hs.2.2.1]
  · have hsf : (if g.SFb ∧ g.cut 0 then 1 else 0) = 0 := if_neg (fun h => g.SFb_false hk0 h.1)
    rw [g.c_split, hkm, hkp, if_neg hk0, hs.2.1, hs.2.2.2, hsf]
    omega

/-- **Sector k < 0**. -/
theorem pointwise_neg (hk : g.k < 0) :
    g.lRTrue = omegaL g.cL g.ell + omegaL g.cR g.r + g.travelW
        + max (g.cL 1 + g.eps * g.d0).natAbs (g.d g.k - g.eps * g.d1).natAbs
        + max (g.d (-1) - 1).natAbs (g.cR 1).natAbs ∧
    g.cTrue = gammaC g.cL g.ell + gammaC g.cR g.r
        + (if g.delta = true ∧ g.cL 1 = 0 ∧ g.d g.k = g.eps ∧ 0 < g.ell then 1 else 0)
        + (if g.d (-1) = 1 ∧ g.cR 1 = 0 ∧ 0 < g.r then 1 else 0) := by
  have hk0 : g.k ≠ 0 := by omega
  have hs := g.sec_neg hk
  have hkm := g.km_neg hk; have hkp := g.kp_neg hk
  constructor
  · rw [g.lR_split, hkm, hkp, if_neg hk0, hs.1, hs.2.2.1]
  · have hsf : (if g.SFb ∧ g.cut 0 then 1 else 0) = 0 := if_neg (fun h => g.SFb_false hk0 h.1)
    rw [g.c_split, hkm, hkp, if_neg hk0, hs.2.1, hs.2.2.2, hsf]
    omega

/-- **Sector k = 0** (no travel block). -/
theorem pointwise_zero (hk : g.k = 0) :
    g.lRTrue = omegaL g.cL g.ell + omegaL g.cR g.r
        + max (g.cL 1 - 1 + g.eps * g.d0).natAbs (g.cR 1 - g.eps * g.d1).natAbs ∧
    g.cTrue = gammaC g.cL g.ell + gammaC g.cR g.r
        + (if g.delta = false ∧ g.cR 1 = 0 ∧ g.cL 1 = 1 - g.eps ∧ 0 < g.r then 1 else 0) := by
  have hs := g.sec_zero hk
  have hkm : g.km = 0 := by simp only [km, hk]; omega
  have ht : g.t = 0 := (g.t_zero_iff).2 hk
  have htw : g.travelW = 0 := by simp [travelW, ht, nsum]
  constructor
  · rw [g.lR_split, hkm, if_pos hk, htw, hs.1]; omega
  · rw [g.c_split, hkm, if_pos hk, ← hs.2.2]; omega

end Elt
end M3
