/-
M3Split.lean  --  Mathlib-free (Lean core v4.13.0).  Imports M3Local, M3Chain.

paper2b app:M3prime: Lemma M3:lem:local ("In particular ℓ_R^true splits as a sum ...; the cut
count c^true splits the same way, except that the junction sites are governed by
Lemma M3:lem:span(iii) and by SF"), Lemma M3:lem:travel (travel edges + travel-interior
sites), and the first sentence of "Conclusion of the proof" (x^{ℓ_R} y^{c} is the product of
the block weights and the junction-site factors).

For every element g, with ℓ, r the chain lengths, t = |k| = k_+ - k_-:

  lRTrue g = ℓ(c^L) + ℓ(c^R) + travelW g + site(k_-) + [k ≠ 0]·site(k_+)          (`lR_split`)
  cTrue  g = γ(c^L) + γ(c^R) + J(k_-) + [k ≠ 0]·J(k_+) + [SF ∧ cut 0]             (`c_split`)

where ℓ(·), γ(·) are the chain weights of app:chains as printed (`omegaL`, `gammaC`),
  travelW g = Σ_{j=k_-}^{k_+-1} |d_j| + Σ_{s=k_-+1}^{k_+-1} max(|d_{s-1}|, |d_s|)
(the travel block of lem:travel), and J(s) = [cut s ∧ A < s < B+1] is the junction cut
indicator, whose open-interval condition is `junction_open` (M3Span).

This is the pointwise (per-element) content of (M3'): every remaining step of app:M3prime
is a computation with generating functions of the blocks.
-/
import M3Local
import M3Chain

namespace M3
namespace Elt
variable (g : Elt)

/-- number of travel edges, t = |k| -/
def t : Nat := (g.kp - g.km).toNat

/-- travel block of lem:travel: travel edges and travel-interior sites -/
def travelW : Nat :=
  nsum (fun j => (g.d j).natAbs) g.km g.t
    + nsum (fun s => max (g.d (s - 1)).natAbs (g.d s).natAbs) (g.km + 1) (g.t - 1)

/-- junction cut indicator: s is a cut and lies in the open interval (A, B+1) -/
def J (s : Int) : Nat := if g.cut s ∧ g.A < s ∧ s < g.B + 1 then 1 else 0

theorem t_eq : (g.t : Int) = g.kp - g.km := by have := g.km_le_kp; simp only [t]; omega
theorem t_zero_iff : g.t = 0 ↔ g.k = 0 := by have := g.t_eq; simp only [km, kp] at *; omega

theorem ell_eq : g.A + g.ell = g.km := by have := g.A_eq; omega
theorem r_eq : g.B + 1 = g.kp + g.r := by have := g.B_eq; omega

/-! ### edges -/

theorem edges_split :
    nsum g.mu g.A (g.B - g.A + 1).toNat
      = csum (fun i => eW (g.cL i)) g.ell + nsum (fun j => (g.d j).natAbs) g.km g.t
        + csum (fun i => eW (g.cR i)) g.r := by
  have hA := g.A_eq; have hB := g.B_eq; have ht := g.t_eq
  have hE : (g.B - g.A + 1).toNat = g.ell + g.t + g.r := by omega
  rw [hE, nsum_append, nsum_append]
  have h1 : g.A + (g.ell : Int) = g.km := by omega
  have h2 : g.A + ((g.ell + g.t : Nat) : Int) = g.kp := by push_cast; omega
  rw [h2, h1]
  congr 1; congr 1
  · -- left chain edges
    rw [hA, nsum_left]
    apply csum_congr
    intro i hi _
    rw [g.mu_off (j := g.km - i) (Or.inl (by omega))]
    simp only [eW, cL]
  · apply nsum_congr
    intro i hi
    exact g.mu_on (by omega) (by omega)
  · rw [nsum_right]
    apply csum_congr
    intro i hi _
    rw [g.mu_off (j := g.kp - 1 + i) (Or.inr (by omega))]
    simp only [eW, cR]

/-! ### sites -/

/-- site cost of a non-junction site -/
theorem site_nj {s : Int} (h1 : s ≠ g.km) (h2 : s ≠ g.kp) :
    g.site s = max (g.d (s - 1)).natAbs (g.d s).natAbs := by
  have hn := g.nj_of h1 h2
  exact loc_site hn.1 hn.2

theorem sites_split :
    nsum g.site g.A (g.B - g.A + 2).toNat
      = csum (fun i => max (g.cL i).natAbs (g.cL (i + 1)).natAbs) g.ell
        + g.site g.km
        + nsum (fun s => max (g.d (s - 1)).natAbs (g.d s).natAbs) (g.km + 1) (g.t - 1)
        + (if g.k = 0 then 0 else g.site g.kp)
        + csum (fun i => max (g.cR i).natAbs (g.cR (i + 1)).natAbs) g.r := by
  have hA := g.A_eq; have hB := g.B_eq; have ht := g.t_eq
  have hkk := g.km_le_kp
  have hleft : nsum g.site g.A g.ell
      = csum (fun i => max (g.cL i).natAbs (g.cL (i + 1)).natAbs) g.ell := by
    rw [hA, nsum_left]
    apply csum_congr
    intro i hi _
    rw [g.site_nj (s := g.km - i) (by omega) (by omega)]
    simp only [cL]
    have : g.km - (i : Int) - 1 = g.km - ((i + 1 : Nat) : Int) := by push_cast; omega
    rw [this, Nat.max_comm]
  have hright : nsum g.site (g.kp + 1) g.r
      = csum (fun i => max (g.cR i).natAbs (g.cR (i + 1)).natAbs) g.r := by
    rw [nsum_right]
    apply csum_congr
    intro i hi _
    rw [g.site_nj (s := g.kp + 1 - 1 + i) (by omega) (by omega)]
    simp only [cR]
    have e1 : g.kp + 1 - 1 + (i : Int) - 1 = g.kp - 1 + (i : Int) := by omega
    have e2 : g.kp + 1 - 1 + (i : Int) = g.kp - 1 + ((i + 1 : Nat) : Int) := by push_cast; omega
    rw [e1, e2]
  have hmid : nsum g.site (g.km + 1) (g.t - 1)
      = nsum (fun s => max (g.d (s - 1)).natAbs (g.d s).natAbs) (g.km + 1) (g.t - 1) := by
    apply nsum_congr
    intro i hi
    exact g.site_nj (by omega) (by omega)
  by_cases hk : g.k = 0
  · have ht0 : g.t = 0 := (g.t_zero_iff).2 hk
    have hkp : g.kp = g.km := by omega
    have hS : (g.B - g.A + 2).toNat = g.ell + (g.r + 1) := by omega
    rw [hS, nsum_append, show g.A + (g.ell : Int) = g.km by omega, nsum_succ_left, ht0]
    simp only [hk, if_true, nsum, Nat.zero_sub]
    rw [hleft, show g.km + 1 = g.kp + 1 by omega, hright]
    omega
  · have htpos : 1 ≤ g.t := by have := g.t_zero_iff; omega
    have hS : (g.B - g.A + 2).toNat = g.ell + ((g.t - 1) + (g.r + 1) + 1) := by omega
    rw [hS, nsum_append, show g.A + (g.ell : Int) = g.km by omega, nsum_succ_left, nsum_append,
      show g.km + 1 + ((g.t - 1 : Nat) : Int) = g.kp by omega, nsum_succ_left]
    simp only [hk, if_false]
    rw [hleft, hmid, hright]
    omega

/-- **Weight additivity for ℓ_R** (M3:lem:local "in particular", M3:lem:travel). -/
theorem lR_split :
    g.lRTrue = omegaL g.cL g.ell + omegaL g.cR g.r + g.travelW
      + g.site g.km + (if g.k = 0 then 0 else g.site g.kp) := by
  have hL := (block_eq g.span.2.2.1).1
  have hR := (block_eq g.span.2.2.2).1
  unfold blockW at hL hR
  rw [csum_add] at hL hR
  unfold lRTrue travelW
  rw [edges_split, sites_split]
  omega

/-! ### cuts -/

/-- indicator of a cut in the open interval (A, B+1) -/
def Jp (s : Int) : Nat := if g.cut s ∧ g.A < s ∧ s < g.B + 1 then 1 else 0

theorem cuts_closed :
    nsum (fun s => if g.cut s then 1 else 0) (g.A + 1) (g.B - g.A).toNat
      = nsum g.Jp g.A (g.B - g.A + 2).toNat := by
  have hA0 := g.A_spec.1; have hB0 := g.B_spec.1
  have h0 : g.Jp g.A = 0 := by simp [Jp]
  by_cases hBA : g.B - g.A = -1
  · rw [show (g.B - g.A).toNat = 0 by omega, show (g.B - g.A + 2).toNat = 0 + 1 by omega,
      nsum_succ, show g.A + ((0 : Nat) : Int) = g.A by omega, h0]
    rfl
  have hS : (g.B - g.A + 2).toNat = (g.B - g.A).toNat + 1 + 1 := by omega
  rw [hS, nsum_succ_left, nsum_succ]
  have h1 : g.Jp (g.A + 1 + ((g.B - g.A).toNat : Int)) = 0 := by
    simp only [Jp]; rw [if_neg]; intro h; omega
  rw [h0, h1, Nat.zero_add, Nat.add_zero]
  apply nsum_congr
  intro i hi
  simp only [Jp]
  by_cases hc : g.cut (g.A + 1 + i)
  · rw [if_pos hc, if_pos ⟨hc, by omega, by omega⟩]
  · rw [if_neg hc, if_neg (fun h => hc h.1)]

/-- **Weight additivity for c** (M3:lem:local "the cut count splits the same way"). -/
theorem c_split :
    g.cTrue = gammaC g.cL g.ell + gammaC g.cR g.r + g.J g.km
      + (if g.k = 0 then 0 else g.J g.kp) + (if g.SFb ∧ g.cut 0 then 1 else 0) := by
  have hA := g.A_eq; have hB := g.B_eq; have ht := g.t_eq
  have hkk := g.km_le_kp
  have hsp := g.span
  rw [← (block_eq hsp.2.2.1).2, ← (block_eq hsp.2.2.2).2]
  unfold cTrue
  rw [cuts_closed]
  congr 1
  have hleft : nsum g.Jp g.A g.ell = blockC g.cL g.ell := by
    rw [hA, nsum_left]
    apply csum_congr
    intro i hi hil
    simp only [Jp, blockC, cL]
    by_cases hlt : i < g.ell
    · have hc := g.chain_cut_iff (s := g.km - i) (Or.inl (by omega))
      have e : g.km - (i : Int) - 1 = g.km - ((i + 1 : Nat) : Int) := by push_cast; omega
      rw [e] at hc
      by_cases hz : g.d (g.km - ((i + 1 : Nat) : Int)) = 0 ∧ g.d (g.km - (i : Int)) = 0
      · rw [if_pos ⟨hc.2 hz, by omega, by omega⟩, if_pos ⟨hz.2, hz.1⟩]
      · rw [if_neg (fun h => hz (hc.1 h.1)), if_neg (fun h => hz ⟨h.2, h.1⟩)]
    · have hi' : i = g.ell := by omega
      rw [if_neg (fun h => by omega)]
      rcases hsp.2.2.1.2 with h | h
      · omega
      · simp only [cL] at h; subst hi'; rw [if_neg (fun h' => h h'.1)]
  have hright : nsum g.Jp (g.kp + 1) g.r = blockC g.cR g.r := by
    rw [nsum_right]
    apply csum_congr
    intro i hi hir
    simp only [Jp, blockC, cR]
    have e1 : g.kp + 1 - 1 + (i : Int) - 1 = g.kp - 1 + (i : Int) := by omega
    have e2 : g.kp + 1 - 1 + (i : Int) = g.kp - 1 + ((i + 1 : Nat) : Int) := by push_cast; omega
    by_cases hlt : i < g.r
    · have hc := g.chain_cut_iff (s := g.kp + 1 - 1 + i) (Or.inr (by omega))
      rw [e1, e2] at hc
      rw [e2]
      by_cases hz : g.d (g.kp - 1 + (i : Int)) = 0 ∧ g.d (g.kp - 1 + ((i + 1 : Nat) : Int)) = 0
      · rw [if_pos ⟨hc.2 hz, by push_cast; omega, by push_cast; omega⟩, if_pos hz]
      · rw [if_neg (fun h => hz (hc.1 h.1)), if_neg hz]
    · have hi' : i = g.r := by omega
      rw [if_neg (fun h => by omega)]
      rcases hsp.2.2.2.2 with h | h
      · omega
      · simp only [cR] at h; subst hi'; rw [if_neg (fun h' => h h'.1)]
  have hmid : nsum g.Jp (g.km + 1) (g.t - 1) = 0 := by
    apply nsum_eq_zero
    intro i hi
    simp only [Jp]
    rw [if_neg (fun h => g.travel_not_cut (s := g.km + 1 + i) (by omega) (by omega) h.1)]
  by_cases hk : g.k = 0
  · have ht0 : g.t = 0 := (g.t_zero_iff).2 hk
    have hS : (g.B - g.A + 2).toNat = g.ell + (g.r + 1) := by omega
    rw [hS, nsum_append, show g.A + (g.ell : Int) = g.km by omega, nsum_succ_left]
    simp only [hk, if_true]
    rw [hleft, show g.km + 1 = g.kp + 1 by omega, hright]
    simp only [J, Jp]
    omega
  · have htpos : 1 ≤ g.t := by have := g.t_zero_iff; omega
    have hS : (g.B - g.A + 2).toNat = g.ell + ((g.t - 1) + (g.r + 1) + 1) := by omega
    rw [hS, nsum_append, show g.A + (g.ell : Int) = g.km by omega, nsum_succ_left, nsum_append,
      show g.km + 1 + ((g.t - 1 : Nat) : Int) = g.kp by omega, nsum_succ_left]
    simp only [hk, if_false]
    rw [hleft, hmid, hright]
    simp only [J, Jp]
    omega

end Elt
end M3
