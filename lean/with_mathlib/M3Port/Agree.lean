/-
M3Port/Agree.lean
=================
Pointwise link between the Mathlib-free M3 definitions (`../M3Defs.lean`, compiled in place
by the `M3Core` lib of this package, NOT a copy) and their Mathlib counterparts
(`MarkedSite.travel`, `Realisation.PathData.{f, alphaAt, betaAt, PhiAt, siteCost, cut, mu}`,
`CorrectedSpan.{occTrue, ShieldFires}`).

`Agree g h` says that an `M3.Elt` and an `EltBridge.Elt` carry the same marker data and the
same deposits: `k = kstar`, `eps`, `delta`, `d`.  The support data (`N`, resp. `supp`) is
deliberately left out: under `Agree` every object listed above agrees, whatever the supports.

No sorry, no native_decide, no axioms.
-/
import M3Defs
import CorrectedSpan

namespace M3Port

open SiteCost

/-- the travel indicators are literally the same function -/
theorem trav_eq (k j : ℤ) : M3.trav k j = SiteCost.travel k j := by
  unfold M3.trav SiteCost.travel; rfl

/-- same marker data and same deposits -/
structure Agree (g : M3.Elt) (h : EltBridge.Elt) : Prop where
  k : g.k = h.kstar
  eps : g.eps = h.eps
  delta : g.delta = h.delta
  d : ∀ j, g.d j = h.d j

variable {g : M3.Elt} {h : EltBridge.Elt}

theorem f_eq (H : Agree g h) (j : ℤ) : g.f j = h.toPathData.f j := by
  simp only [M3.Elt.f, PathData.f, EltBridge.Elt.toPathData, H.k, trav_eq]

theorem alpha_eq (H : Agree g h) (s : ℤ) : g.alpha s = h.toPathData.alphaAt s := by
  simp only [M3.Elt.alpha, M3.Elt.vArr, M3.Elt.vL, M3.Elt.vD, PathData.alphaAt, SiteCost.vArr,
    PathData.vL, PathData.vD, EltBridge.Elt.toPathData, H.k, H.eps, H.delta, H.d]
  split_ifs <;> simp

theorem beta_eq (H : Agree g h) (s : ℤ) : g.beta s = h.toPathData.betaAt s := by
  simp only [M3.Elt.beta, M3.Elt.vR, M3.Elt.vD, PathData.betaAt, PathData.vR, PathData.vD,
    EltBridge.Elt.toPathData, H.k, H.eps, H.delta, H.d]
  split_ifs <;> simp

theorem Phi_eq (H : Agree g h) (s : ℤ) : g.Phi s = h.toPathData.PhiAt s := by
  simp only [M3.Elt.Phi, M3.Elt.vArr, M3.Elt.vL, M3.Elt.vD, M3.Elt.f, PathData.PhiAt,
    PathData.f, SiteCost.vArr, PathData.vL, PathData.vD, EltBridge.Elt.toPathData, H.k,
    H.delta, trav_eq]
  split_ifs <;> simp

theorem site_eq (H : Agree g h) (s : ℤ) : g.site s = h.toPathData.siteCost s := by
  simp only [M3.Elt.site, PathData.siteCost, alpha_eq H, beta_eq H]

theorem cut_iff (H : Agree g h) (s : ℤ) : g.cut s ↔ h.toPathData.cut s := by
  simp only [M3.Elt.cut, PathData.cut, alpha_eq H, beta_eq H, Phi_eq H]

theorem mu_eq (H : Agree g h) (j : ℤ) : g.mu j = h.toPathData.mu j := by
  simp only [M3.Elt.mu, M3.Elt.f, PathData.mu, EltBridge.Elt.toPathData, H.k, H.d, trav_eq]

theorem occ_iff (H : Agree g h) (j : ℤ) : g.occ j ↔ j ∈ CorrectedSpan.occTrue h := by
  unfold M3.Elt.occ CorrectedSpan.occTrue
  rw [Finset.mem_filter, M3.Elt.f, H.k, H.d, trav_eq]
  constructor
  · intro hj
    refine ⟨?_, hj⟩
    by_contra hs
    have := h.hsupp j hs
    omega
  · exact fun hj => hj.2

theorem SF_iff (H : Agree g h) : g.SF ↔ CorrectedSpan.ShieldFires h := by
  simp only [M3.Elt.SF, CorrectedSpan.ShieldFires, H.k, H.delta, H.d]

end M3Port

#print axioms M3Port.trav_eq
#print axioms M3Port.f_eq
#print axioms M3Port.alpha_eq
#print axioms M3Port.beta_eq
#print axioms M3Port.Phi_eq
#print axioms M3Port.site_eq
#print axioms M3Port.cut_iff
#print axioms M3Port.mu_eq
#print axioms M3Port.occ_iff
#print axioms M3Port.SF_iff
