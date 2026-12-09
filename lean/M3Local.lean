/-
M3Local.lean  --  Mathlib-free (Lean core v4.13.0).  Imports M3Span.

paper2b app:M3prime, Lemma M3:lem:local ("locality").  For a site s that is not a junction
site (s ∉ {k_-, k_+} = {0, k}):
  α_s = d_{s-1},  β_s = d_s,  Φ_s = f_{s-1},  site(s) = max(|d_{s-1}|, |d_s|)    (`loc_*`)
(a) a travel-interior site (k_- < s < k_+) is never a cut                  (`travel_not_cut`)
    and its two edges carry odd deposits                                     (`travel_odd`);
(b) a site off the travel range [k_-, k_+] is a cut iff d_{s-1} = d_s = 0    (`chain_cut_iff`);
(c) an outer site (A when ℓ > 0, B+1 when r > 0) has cost |c_N| and is not a cut
    (`outerL`, `outerR`).
Also: on an edge off the travel range, μ_j = |d_j| + 2[d_j = 0] (`mu_off`), and on a travel
edge μ_j = |d_j| (`mu_on`).
-/
import M3Span

namespace M3
namespace Elt
variable (g : Elt)

theorem km_le_zero : g.km ≤ 0 := by simp [km]; omega
theorem kp_ge_zero : 0 ≤ g.kp := by simp [kp]; omega
theorem km_le_kp : g.km ≤ g.kp := by simp [km, kp]; omega
theorem km_le_k : g.km ≤ g.k := by simp [km]; omega
theorem k_le_kp : g.k ≤ g.kp := by simp [kp]; omega
/-- {k_-, k_+} = {0, k} -/
theorem junction_iff (s : Int) : (s = 0 ∨ s = g.k) ↔ (s = g.km ∨ s = g.kp) := by
  simp [km, kp]; omega

section loc
variable {g}
variable {s : Int} (h0 : s ≠ 0) (hk : s ≠ g.k)
include h0 hk

theorem loc_alpha : g.alpha s = g.d (s - 1) := by
  simp [alpha, vArr, vL, vD, h0, hk]
theorem loc_beta : g.beta s = g.d s := by
  simp [beta, vR, vD, hk]
theorem loc_Phi : g.Phi s = g.f (s - 1) := by
  simp [Phi, vArr, vL, vD, h0, hk]
theorem loc_site : g.site s = max (g.d (s - 1)).natAbs (g.d s).natAbs := by
  simp only [site, loc_alpha h0 hk, loc_beta h0 hk]
theorem loc_cut : g.cut s ↔ g.d (s - 1) = 0 ∧ g.d s = 0 ∧ g.f (s - 1) = 0 := by
  simp only [cut, loc_alpha h0 hk, loc_beta h0 hk, loc_Phi h0 hk]
end loc

/-- non-junction sites in terms of k_±: s ≠ k_-, s ≠ k_+ -/
theorem nj_of {s : Int} (h1 : s ≠ g.km) (h2 : s ≠ g.kp) : s ≠ 0 ∧ s ≠ g.k := by
  have := g.junction_iff s; constructor <;> intro h <;> simp_all

/-- (a) a travel-interior site is never a cut -/
theorem travel_not_cut {s : Int} (h1 : g.km < s) (h2 : s < g.kp) : ¬ g.cut s := by
  have hn := g.nj_of (s := s) (by omega) (by omega)
  rw [loc_cut hn.1 hn.2]
  intro h
  exact g.f_ne_zero_on (j := s - 1) (by omega) (by omega) h.2.2

/-- parity on edges: odd on [k_-, k_+), even off it -/
theorem odd_on {j : Int} (h1 : g.km ≤ j) (h2 : j < g.kp) : g.d j % 2 = 1 ∨ g.d j % 2 = -1 := by
  have hp := g.hpar j
  have := trav_cases g.k j; simp only [km, kp] at h1 h2
  rcases this with h | h | h <;> omega

theorem even_off {j : Int} (h : j < g.km ∨ g.kp ≤ j) : g.d j % 2 = 0 := by
  have hp := g.hpar j
  have hf := g.f_zero_off h; simp only [f] at hf; rw [hf] at hp; simpa using hp

/-- (a') the two edges of a travel-interior site carry odd deposits -/
theorem travel_odd {s : Int} (h1 : g.km < s) (h2 : s < g.kp) :
    (g.d (s - 1)).natAbs % 2 = 1 ∧ (g.d s).natAbs % 2 = 1 := by
  have a := g.odd_on (j := s - 1) (by omega) (by omega)
  have b := g.odd_on (j := s) (by omega) (by omega)
  omega

/-- (b) a site off [k_-, k_+] is a cut iff both its edges are empty -/
theorem chain_cut_iff {s : Int} (h : s < g.km ∨ g.kp < s) :
    g.cut s ↔ g.d (s - 1) = 0 ∧ g.d s = 0 := by
  have := g.km_le_kp
  have hn := g.nj_of (s := s) (by omega) (by omega)
  rw [loc_cut hn.1 hn.2]
  have := g.f_zero_off (j := s - 1) (by omega)
  constructor
  · intro h; exact ⟨h.1, h.2.1⟩
  · intro h; exact ⟨h.1, h.2, this⟩

/-- edge cost off the travel range -/
theorem mu_off {j : Int} (h : j < g.km ∨ g.kp ≤ j) :
    g.mu j = if g.d j = 0 then 2 else (g.d j).natAbs := by
  have hf := g.f_zero_off h
  simp only [mu, hf]
  by_cases hd : g.d j = 0 <;> simp [hd]

/-- edge cost on the travel range -/
theorem mu_on {j : Int} (h1 : g.km ≤ j) (h2 : j < g.kp) : g.mu j = (g.d j).natAbs := by
  have hf := g.f_ne_zero_on h1 h2
  have := trav_cases g.k j
  have ho := g.odd_on h1 h2
  simp only [mu, f, km, kp] at *
  have hd : g.d j ≠ 0 := by intro h; rw [h] at ho; omega
  simp only [hd, false_and, if_false]
  omega

/-- (c) outer site A (ℓ > 0): cost |c^L_ℓ|, not a cut -/
theorem outerL (hl : 0 < g.ell) :
    g.site g.A = (g.cL g.ell).natAbs ∧ ¬ g.cut g.A := by
  have hsp := g.span
  have hA : g.A < g.km := by omega
  have hn := g.nj_of (s := g.A) (by omega) (by have := g.km_le_kp; omega)
  have hz : g.d (g.A - 1) = 0 := by
    have := hsp.2.2.1.1 (g.ell + 1) (by omega); simp only [cL] at this
    rw [← this]; congr 1; push_cast; omega
  have hc : g.cL g.ell = g.d g.A := by simp only [cL]; congr 1; omega
  have hne : g.d g.A ≠ 0 := by
    rcases hsp.2.2.1.2 with h | h
    · omega
    · rw [hc] at h; exact h
  rw [loc_site hn.1 hn.2, loc_cut hn.1 hn.2, hz, hc]
  exact ⟨by simp, fun h => hne h.2.1⟩

/-- (c) outer site B+1 (r > 0): cost |c^R_r|, not a cut -/
theorem outerR (hr : 0 < g.r) :
    g.site (g.B + 1) = (g.cR g.r).natAbs ∧ ¬ g.cut (g.B + 1) := by
  have hsp := g.span
  have hB : g.kp < g.B + 1 := by omega
  have hn := g.nj_of (s := g.B + 1) (by have := g.km_le_kp; omega) (by omega)
  have hz : g.d (g.B + 1) = 0 := by
    have := hsp.2.2.2.1 (g.r + 1) (by omega); simp only [cR] at this
    rw [← this]; congr 1; push_cast; omega
  have hc : g.cR g.r = g.d g.B := by simp only [cR]; congr 1; omega
  have hne : g.d g.B ≠ 0 := by
    rcases hsp.2.2.2.2 with h | h
    · omega
    · rw [hc] at h; exact h
  rw [loc_site hn.1 hn.2, loc_cut hn.1 hn.2, hz, show g.B + 1 - 1 = g.B by omega, hc]
  exact ⟨by simp, fun h => hne h.1⟩

end Elt
end M3
