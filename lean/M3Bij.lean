/-
M3Bij.lean  --  Mathlib-free (Lean core v4.13.0).  Imports M3Span, M3Sums.

paper2b app:M3prime, Lemma M3:lem:classes (second half) and Lemma M3:lem:bij.

(1) `congr_weight`: lRTrue and cTrue depend only on (k, ε, δ, d), not on the support window
    N.  (In the with_mathlib development the corresponding statement is that they are
    constant on SameElt-classes; there the extra field is the Finset `supp`.)  So they are
    functions on the set G of the paper.

(2) `bij_inj` / `bij_surj`: the map
       g ↦ (k, ε, δ, (d_j)_{k_- ≤ j < k_+}, c^L, c^R)
    is a bijection from G onto the tuples (k, ε, δ, word of |k| odd integers, two chains of
    even integers of finite length):
      * `reassemble`: d is recovered from (k, word, c^L, c^R), so the map is injective
        (with (1): equal tuples give equal weights);
      * `bij_surj`: every such tuple comes from an element.
-/
import M3Span
import M3Sums

namespace M3
namespace Elt

/-- (1) the weights do not depend on the support window -/
theorem congr_weight (g g' : Elt) (hk : g.k = g'.k) (he : g.eps = g'.eps)
    (hdl : g.delta = g'.delta) (hd : ∀ j, g.d j = g'.d j) :
    g.lRTrue = g'.lRTrue ∧ g.cTrue = g'.cTrue := by
  have hocc : ∀ j, g.occ j ↔ g'.occ j := by
    intro j; simp only [occ, f, hk, hd]
  have hA : g.A = g'.A := by
    have s := g.A_spec
    exact g'.A_unique g.A s.1 (fun j h => s.2.1 j ((hocc j).2 h))
      (fun h => (hocc _).1 (s.2.2 h))
  have hB : g.B = g'.B := by
    have s := g.B_spec
    exact g'.B_unique g.B s.1 (fun j h => s.2.1 j ((hocc j).2 h))
      (fun h => (hocc _).1 (s.2.2 h))
  have hmu : ∀ j, g.mu j = g'.mu j := by intro j; simp only [mu, f, hk, hd]
  have hal : ∀ s, g.alpha s = g'.alpha s := by
    intro s; simp only [alpha, vL, vD, hk, hd, he, hdl]
  have hbe : ∀ s, g.beta s = g'.beta s := by
    intro s; simp only [beta, vR, vD, hk, hd, he, hdl]
  have hPh : ∀ s, g.Phi s = g'.Phi s := by
    intro s; simp only [Phi, vL, vD, f, hk, hdl]
  have hsite : ∀ s, g.site s = g'.site s := by intro s; simp only [site, hal, hbe]
  have hcut : ∀ s, g.cut s ↔ g'.cut s := by intro s; simp only [cut, hal, hbe, hPh]
  have hSF : g.SFb ↔ g'.SFb := by
    rw [SFb_iff, SFb_iff]; simp only [SF, hk, hdl, hd]
  constructor
  · unfold lRTrue
    rw [hA, hB]
    rw [nsum_congr (fun i _ => hmu _), nsum_congr (fun i _ => hsite _)]
  · unfold cTrue
    rw [hA, hB]
    have h1 : nsum (fun s => if g.cut s then 1 else 0) (g'.A + 1) (g'.B - g'.A).toNat
        = nsum (fun s => if g'.cut s then 1 else 0) (g'.A + 1) (g'.B - g'.A).toNat := by
      apply nsum_congr; intro i _
      by_cases h : g.cut (g'.A + 1 + i)
      · rw [if_pos h, if_pos ((hcut _).1 h)]
      · rw [if_neg h, if_neg (fun h' => h ((hcut _).2 h'))]
    have h2 : (if g.SFb ∧ g.cut 0 then 1 else 0) = (if g'.SFb ∧ g'.cut 0 then 1 else 0) := by
      by_cases h : g.SFb ∧ g.cut 0
      · rw [if_pos h, if_pos ⟨hSF.1 h.1, (hcut 0).1 h.2⟩]
      · rw [if_neg h, if_neg (fun h' => h ⟨hSF.2 h'.1, (hcut 0).2 h'.2⟩)]
    rw [h1, h2]

/-! ### (2) the bijection of lem:bij -/

/-- k_- and k_+ as functions of k -/
def kmOf (k : Int) : Int := min 0 k
def kpOf (k : Int) : Int := max 0 k

/-- reassemble a deposit function from a travel word (positions 0..|k|-1) and two chains -/
def assemble (k : Int) (w cl cr : Nat → Int) (j : Int) : Int :=
  if j < kmOf k then cl (kmOf k - j).toNat
  else if j < kpOf k then w (j - kmOf k).toNat
  else cr (j - kpOf k + 1).toNat

/-- the travel word of g: word i = d_{k_- + i} -/
def word (g : Elt) (i : Nat) : Int := g.d (g.km + i)

theorem reassemble (g : Elt) (j : Int) : assemble g.k g.word g.cL g.cR j = g.d j := by
  have h1 : kmOf g.k = g.km := rfl
  have h2 : kpOf g.k = g.kp := rfl
  simp only [assemble, h1, h2, word, cL, cR]
  by_cases a : j < g.km
  · rw [if_pos a]; congr 1; omega
  · rw [if_neg a]
    by_cases b : j < g.kp
    · rw [if_pos b]; congr 1; omega
    · rw [if_neg b]; congr 1; omega

/-- injectivity of lem:bij: equal tuples give the same (k, ε, δ, d), hence equal weights -/
theorem bij_inj (g g' : Elt) (hk : g.k = g'.k) (he : g.eps = g'.eps) (hdl : g.delta = g'.delta)
    (hw : ∀ i, i < (g.kp - g.km).toNat → g.word i = g'.word i)
    (hl : ∀ i, 1 ≤ i → g.cL i = g'.cL i) (hr : ∀ i, 1 ≤ i → g.cR i = g'.cR i) :
    (∀ j, g.d j = g'.d j) ∧ g.lRTrue = g'.lRTrue ∧ g.cTrue = g'.cTrue := by
  have hd : ∀ j, g.d j = g'.d j := by
    intro j
    rw [← reassemble g j, ← reassemble g' j]
    have hkm : g.km = g'.km := by simp only [km, hk]
    have hkp : g.kp = g'.kp := by simp only [kp, hk]
    simp only [assemble, kmOf, kpOf, ← hk]
    have h1 : min 0 g.k = g.km := rfl
    have h2 : max 0 g.k = g.kp := rfl
    rw [h1, h2]
    by_cases a : j < g.km
    · rw [if_pos a, if_pos a]; exact hl _ (by omega)
    · rw [if_neg a, if_neg a]
      by_cases b : j < g.kp
      · rw [if_pos b, if_pos b]; exact hw _ (by omega)
      · rw [if_neg b, if_neg b]; exact hr _ (by omega)
  exact ⟨hd, congr_weight g g' hk he hdl hd⟩

theorem trav_on (k j : Int) (h1 : kmOf k ≤ j) (h2 : j < kpOf k) : trav k j ≠ 0 := by
  have := trav_cases k j; simp only [kmOf, kpOf] at *; omega
theorem trav_off (k j : Int) (h : j < kmOf k ∨ kpOf k ≤ j) : trav k j = 0 := by
  have := trav_cases k j; simp only [kmOf, kpOf] at *; omega

/-- surjectivity of lem:bij: every tuple (k, ε, δ, odd word, two even chains of finite
length) is the image of an element. -/
theorem bij_surj (k eps : Int) (delta : Bool) (heps : eps = 1 ∨ eps = -1) (w cl cr : Nat → Int)
    (l r : Nat) (hw : ∀ i, i < (kpOf k - kmOf k).toNat → w i % 2 = 1 ∨ w i % 2 = -1)
    (hl : IsChainLen cl l) (hr : IsChainLen cr r)
    (hle : ∀ i, cl i % 2 = 0) (hre : ∀ i, cr i % 2 = 0) :
    ∃ g : Elt, g.k = k ∧ g.eps = eps ∧ g.delta = delta ∧
      (∀ i, i < (g.kp - g.km).toNat → g.word i = w i) ∧
      (∀ i, 1 ≤ i → g.cL i = cl i) ∧ (∀ i, 1 ≤ i → g.cR i = cr i) := by
  let D := assemble k w cl cr
  let N : Nat := k.natAbs + l + r + 1
  have hkk : kmOf k ≤ kpOf k := by simp only [kmOf, kpOf]; omega
  refine ⟨{ k := k, eps := eps, delta := delta, d := D, N := N, heps := heps,
            hpar := ?_, hsupp := ?_, hk := ?_ }, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro j
    simp only [D, assemble]
    by_cases a : j < kmOf k
    · rw [if_pos a, trav_off k j (Or.inl a)]; have := hle (kmOf k - j).toNat; omega
    · rw [if_neg a]
      by_cases b : j < kpOf k
      · rw [if_pos b]
        have ht := trav_cases k j
        have hw' := hw (j - kmOf k).toNat (by omega)
        simp only [kmOf, kpOf] at a b
        omega
      · rw [if_neg b, trav_off k j (Or.inr (by omega))]; have := hre (j - kpOf k + 1).toNat; omega
  · intro j hj
    simp only [D, assemble] at hj
    by_cases a : j < kmOf k
    · rw [if_pos a] at hj
      have : ¬ l < (kmOf k - j).toNat := fun h => hj (hl.1 _ h)
      simp only [kmOf, N] at *; omega
    · rw [if_neg a] at hj
      by_cases b : j < kpOf k
      · simp only [kmOf, kpOf, N] at *; omega
      · rw [if_neg b] at hj
        have : ¬ r < (j - kpOf k + 1).toNat := fun h => hj (hr.1 _ h)
        simp only [kmOf, kpOf, N] at *; omega
  · simp only [N]; omega
  · intro i hi
    simp only [word, km, kp, D, assemble, kmOf, kpOf] at *
    rw [if_neg (by omega), if_pos (by omega)]; congr 1; omega
  · intro i hi
    simp only [cL, km, D, assemble, kmOf, kpOf]
    rw [if_pos (by omega)]; congr 1; omega
  · intro i hi
    simp only [cR, kp, D, assemble, kmOf, kpOf]
    rw [if_neg (by omega), if_neg (by omega)]; congr 1; omega

end Elt
end M3
