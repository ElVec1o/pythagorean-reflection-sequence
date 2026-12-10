/-
M3Cfg.lean  --  Mathlib-free (Lean core v4.13.0).  Imports M3Link, M3Sec0.

The configuration of an element g ∈ G (Lemma M3:lem:bij, made concrete), sector by sector:
  k > 0 : (c^L, (d_0..d_{k-2}, (d_{k-1}, (d_{k-1}, ε, δ, c^R))))
  k < 0 : ((d_{-1}, c^R), (d_{-1}..d_{k+1}, (d_k, (d_k, ε, δ, c^L))))      (word read from site 0)
  k = 0 : (ε, δ, c^L, c^R)
with the chains as lists.  `cfg_weight`: the configuration weights (M3SecPM / M3Sec0) equal
lRTrue and cTrue (via M3Junction.pointwise_*, lem:travel = `pathW_listOf`, and `tw_rev` for
k < 0);  `cfg_mem`: the configuration lies in its sector's configuration set.
-/
import M3Port.Link
import M3Port.Sec0

namespace M3

set_option synthInstance.maxSize 4096

abbrev Cfg3 := PosX ⊕ (NegX ⊕ ZX)

def W3 : Cfg3 → Nat
  | .inl x => secPosW x
  | .inr (.inl x) => secNegW x
  | .inr (.inr x) => sec0W x

def C3 : Cfg3 → Nat
  | .inl x => secPosC x
  | .inr (.inl x) => secNegC x
  | .inr (.inr x) => sec0C x

def Sec3P : Cfg3 → Prop
  | .inl x => SecPosP x
  | .inr (.inl x) => SecNegP x
  | .inr (.inr x) => Sec0P x

namespace Elt
variable (g : Elt)

def Lc : List Int := toL g.cL g.ell
def Rc : List Int := toL g.cR g.r
def wF (i : Nat) : Int := g.d (g.km + i)
def wB (i : Nat) : Int := g.d (-1 - i)

theorem evenL : ∀ i, 1 ≤ i → g.cL i % 2 = 0 := fun i hi => by
  simp only [cL]; exact g.even_off (Or.inl (by omega))
theorem evenR : ∀ i, 1 ≤ i → g.cR i % 2 = 0 := fun i hi => by
  simp only [cR]; exact g.even_off (Or.inr (by omega))


theorem oddF (i : Nat) (hi : i < g.t) : g.wF i % 2 = 1 := by
  have := g.t_eq; have := g.odd_on (j := g.km + i) (by omega) (by omega); simp only [wF]; omega

theorem oddB (hk : g.k < 0) (i : Nat) (hi : i < g.t) : g.wB i % 2 = 1 := by
  have := g.t_eq; have hkm := g.km_neg hk; have hkp := g.kp_neg hk
  have := g.odd_on (j := -1 - i) (by omega) (by omega); simp only [wB]; omega

noncomputable def cfgOf : Cfg3 :=
  if 0 < g.k then
    .inl (g.Lc, (listOf g.wF (g.t - 1), (g.wF (g.t - 1), (g.wF (g.t - 1), g.eps, g.delta, g.Rc))))
  else if g.k < 0 then
    .inr (.inl ((g.d (-1), g.Rc), (listOf g.wB (g.t - 1), (g.wB (g.t - 1), (g.wB (g.t - 1), g.eps, g.delta, g.Lc)))))
  else .inr (.inr (g.eps, g.delta, g.Lc, g.Rc))

theorem d0_eq : g.d0 = dz g.delta := rfl
theorem d1_eq : g.d1 = dOne g.delta := rfl

theorem tw_congr {w w' : Nat → Int} {t : Nat} (h : ∀ i, i < t → w i = w' i) : tw w t = tw w' t := by
  simp only [tw]
  have h1 : natSum (fun i => (w i).natAbs) t = natSum (fun i => (w' i).natAbs) t :=
    natSum_congr (fun i hi => by rw [h i hi])
  have h2 : natSum (fun i => if i = 0 then 0 else max (w (i - 1)).natAbs (w i).natAbs) t
      = natSum (fun i => if i = 0 then 0 else max (w' (i - 1)).natAbs (w' i).natAbs) t :=
    natSum_congr (fun i hi => by
      by_cases i0 : i = 0
      · simp [i0]
      · simp only [i0, if_false]; rw [h i hi, h (i - 1) (by omega)])
  rw [h1, h2]

/-- **weights**: the configuration weights are lRTrue and cTrue -/
theorem cfg_weight : W3 g.cfgOf = g.lRTrue ∧ C3 g.cfgOf = g.cTrue := by
  have fL := chain_facts g.cL g.ell g.span.2.2.1 g.evenL; have fR := chain_facts g.cR g.r g.span.2.2.2 g.evenR
  have ht := g.t_eq
  by_cases hk : 0 < g.k
  · have hkm := g.km_pos hk; have hkp := g.kp_pos hk
    have pw := g.pointwise_pos hk
    simp only [cfgOf, if_pos hk, W3, C3, secPosW, secPosC, tailW, farPosW, farPosC, firstDep_listOf]
    have hp := pathW_listOf (g.t - 1) g.wF (fun i hi => g.oddF i (by omega))
    have htw : tw g.wF g.t = g.travelW := (travelW_tw g).symm
    rw [show g.t - 1 + 1 = g.t by omega, htw] at hp
    have e0 : g.wF 0 = g.d 0 := by simp only [wF, hkm]; rfl
    have e1 : g.wF (g.t - 1) = g.d (g.k - 1) := by simp only [wF]; congr 1; omega
    rw [e1] at hp; rw [e0, e1]
    simp only [Lc, Rc]
    simp only [fL.2.2.1, fR.2.2.1, fL.2.2.2.2.1, fR.2.2.2.2.1, fL.2.2.2.1, fR.2.2.2.1]
    simp only [d0_eq, d1_eq] at pw
    refine ⟨by rw [pw.1]; omega, ?_⟩
    rw [pw.2]
    have hr : (toL g.cR g.r ≠ []) ↔ 0 < g.r := fR.2.2.2.2.2.1
    by_cases c : g.delta = false ∧ g.d (g.k - 1) = -g.eps ∧ g.cR 1 = 0 ∧ 0 < g.r
    · rw [if_pos c, if_pos ⟨c.1, c.2.1, c.2.2.1, hr.2 c.2.2.2⟩]; omega
    · rw [if_neg c, if_neg (fun h => c ⟨h.1, h.2.1, h.2.2.1, hr.1 h.2.2.2⟩)]; omega
  by_cases hk' : g.k < 0
  · have hkm := g.km_neg hk'; have hkp := g.kp_neg hk'
    have pw := g.pointwise_neg hk'
    simp only [cfgOf, if_neg hk, if_pos hk', W3, C3, secNegW, secNegC, nearNegW, nearNegC, tailW,
      farNegW, farNegC]
    have hp := pathW_listOf (g.t - 1) g.wB (fun i hi => g.oddB hk' i (by omega))
    rw [show g.t - 1 + 1 = g.t by omega] at hp
    have hrev : tw g.wB g.t = g.travelW := by
      rw [travelW_tw, ← tw_rev (fun i => g.d (g.km + i)) g.t]
      exact tw_congr (fun i hi => by simp only [wB]; congr 1; omega)
    rw [hrev] at hp
    have e1 : g.wB (g.t - 1) = g.d g.k := by simp only [wB]; congr 1; omega
    rw [e1] at hp ⊢
    simp only [Lc, Rc]
    simp only [fL.2.2.1, fR.2.2.1, fL.2.2.2.2.1, fR.2.2.2.2.1, fL.2.2.2.1, fR.2.2.2.1]
    simp only [d0_eq, d1_eq] at pw
    refine ⟨by rw [pw.1]; omega, ?_⟩
    rw [pw.2]
    have hr : (toL g.cR g.r ≠ []) ↔ 0 < g.r := fR.2.2.2.2.2.1
    have hl : (toL g.cL g.ell ≠ []) ↔ 0 < g.ell := fL.2.2.2.2.2.1
    have c1 : (if g.d (-1) = 1 ∧ g.cR 1 = 0 ∧ toL g.cR g.r ≠ [] then 1 else 0)
        = (if g.d (-1) = 1 ∧ g.cR 1 = 0 ∧ 0 < g.r then 1 else 0) := by
      by_cases c : g.d (-1) = 1 ∧ g.cR 1 = 0 ∧ 0 < g.r
      · rw [if_pos c, if_pos ⟨c.1, c.2.1, hr.2 c.2.2⟩]
      · rw [if_neg c, if_neg (fun h => c ⟨h.1, h.2.1, hr.1 h.2.2⟩)]
    have c2 : (if g.delta = true ∧ g.cL 1 = 0 ∧ g.d g.k = g.eps ∧ toL g.cL g.ell ≠ [] then 1 else 0)
        = (if g.delta = true ∧ g.cL 1 = 0 ∧ g.d g.k = g.eps ∧ 0 < g.ell then 1 else 0) := by
      by_cases c : g.delta = true ∧ g.cL 1 = 0 ∧ g.d g.k = g.eps ∧ 0 < g.ell
      · rw [if_pos c, if_pos ⟨c.1, c.2.1, c.2.2.1, hl.2 c.2.2.2⟩]
      · rw [if_neg c, if_neg (fun h => c ⟨h.1, h.2.1, h.2.2.1, hl.1 h.2.2.2⟩)]
    rw [c1, c2]; omega
  · have hk0 : g.k = 0 := by omega
    have pw := g.pointwise_zero hk0
    simp only [cfgOf, if_neg hk, if_neg hk', W3, C3, sec0W, sec0C, j0]
    simp only [Lc, Rc]
    simp only [fL.2.2.1, fR.2.2.1, fL.2.2.2.2.1, fR.2.2.2.2.1, fL.2.2.2.1, fR.2.2.2.1]
    simp only [d0_eq, d1_eq] at pw
    refine ⟨by rw [pw.1], ?_⟩
    rw [pw.2]
    have hr : (toL g.cR g.r ≠ []) ↔ 0 < g.r := fR.2.2.2.2.2.1
    by_cases c : g.delta = false ∧ g.cR 1 = 0 ∧ g.cL 1 = 1 - g.eps ∧ 0 < g.r
    · rw [if_pos c, if_pos ⟨c.1, c.2.1, c.2.2.1, hr.2 c.2.2.2⟩]
    · rw [if_neg c, if_neg (fun h => c ⟨h.1, h.2.1, h.2.2.1, hr.1 h.2.2.2⟩)]

/-- the last deposit is ±(2t'+1) -/
theorem last_odd (D : Int) (h : D % 2 = 1) :
    D = 1 * (2 * ((mag D : Nat) : Int) + 1) ∨ D = -1 * (2 * ((mag D : Nat) : Int) + 1) := by
  simp only [mag]; omega

/-- **membership**: the configuration lies in its sector's set -/
theorem cfg_mem : Sec3P g.cfgOf := by
  have fL := chain_facts g.cL g.ell g.span.2.2.1 g.evenL; have fR := chain_facts g.cR g.r g.span.2.2.2 g.evenR
  have ht := g.t_eq
  by_cases hk : 0 < g.k
  · have hkm := g.km_pos hk; have hkp := g.kp_pos hk
    simp only [cfgOf, if_pos hk, Sec3P, SecPosP]
    refine ⟨fL.1, mag (g.wF 0), mag (g.wF (g.t - 1)), path_listOf _ _ (fun i hi => g.oddF i (by omega)), ?_⟩
    have ho := g.oddF (g.t - 1) (by omega)
    rcases last_odd _ ho with e | e
    · exact Or.inl ⟨by dsimp only; omega, ⟨e, g.heps, fR.1⟩⟩
    · exact Or.inr ⟨by dsimp only; omega, ⟨e, g.heps, fR.1⟩⟩
  by_cases hk' : g.k < 0
  · have hkm := g.km_neg hk'; have hkp := g.kp_neg hk'
    simp only [cfgOf, if_neg hk, if_pos hk', Sec3P, SecNegP]
    refine ⟨fR.1, by rw [firstDep_listOf]; rfl, mag (g.wB 0), mag (g.wB (g.t - 1)),
      path_listOf _ _ (fun i hi => g.oddB hk' i (by omega)), ?_⟩
    have ho := g.oddB hk' (g.t - 1) (by omega)
    rcases last_odd _ ho with e | e
    · exact Or.inl ⟨by dsimp only; omega, ⟨e, g.heps, fL.1⟩⟩
    · exact Or.inr ⟨by dsimp only; omega, ⟨e, g.heps, fL.1⟩⟩
  · simp only [cfgOf, if_neg hk, if_neg hk', Sec3P, Sec0P]
    exact ⟨g.heps, fL.1, fR.1⟩

end Elt

end M3
