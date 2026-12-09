/-
DevPhi.lean  --  Mathlib-free (Lean core v4.13.0).  Imports DevSums.

Definition def:Phi of deviation_depth.tex.  A Laurent polynomial b ∈ Λ = Z[t, t⁻¹] is its
coefficient function `b : Int → Int` (coefficient of t^k is `b k`), required to be finitely
supported (`FinSupp`).  For b ≠ 0 with lowest exponent p = ord b and highest exponent
q = deg b = p + s (`IsSpan b p s`, which determines p and s uniquely, `span_unique`; it exists
for every nonzero finitely supported b, `span_exists`):

  b̃_k = max(|b_k|, 1) for p ≤ k ≤ q, 0 otherwise                 (`prof b p s`)
  Φ(b) = 4 Σ_k b̃_k + Σ_k |b̃_{k+1} - b̃_k|                         (`PhiW b p s`)

The second sum runs over k = p-1, …, q (all other terms vanish).

Proved here: Φ is invariant under b ↦ -b, under shifts b ↦ t^j b and under b(t) ↦ b(t⁻¹);
and the comparison lemma used in the proof of Theorem thm:length: if D ≥ b̃ ≥ 0 on
[p-1, q+1] then 4 Σ_{[p-1,q+1]} D + TV_{[p-1,q+1]}(D) ≥ Φ(b) (`phi_le_of_dom`).
-/
import DevSums

namespace Dev

/-- finitely supported coefficient function = element of Λ -/
def FinSupp (b : Int → Int) : Prop := ∃ N : Nat, ∀ k, b k ≠ 0 → -(N : Int) ≤ k ∧ k ≤ N

/-- `b` has lowest exponent `p` and highest exponent `p + s` (so `b ≠ 0`) -/
def IsSpan (b : Int → Int) (p : Int) (s : Nat) : Prop :=
  b p ≠ 0 ∧ b (p + s) ≠ 0 ∧ ∀ k, b k ≠ 0 → p ≤ k ∧ k ≤ p + s

/-- the profile b̃ -/
def prof (b : Int → Int) (p : Int) (s : Nat) (k : Int) : Int :=
  if p ≤ k ∧ k ≤ p + s then mx1 (iabs (b k)) else 0

/-- Φ(b), for `b` with span `[p, p+s]` -/
def PhiW (b : Int → Int) (p : Int) (s : Nat) : Int :=
  4 * sumI (prof b p s) p (s + 1) + tvI (prof b p s) (p - 1) (s + 2)

/-- `Φ(b) = v` (b ≠ 0) -/
def PhiEq (b : Int → Int) (v : Int) : Prop := ∃ p s, IsSpan b p s ∧ PhiW b p s = v

theorem IsSpan.fin {b : Int → Int} {p : Int} {s : Nat} (h : IsSpan b p s) : FinSupp b := by
  refine ⟨p.natAbs + s, fun k hk => ?_⟩
  have := h.2.2 k hk; omega

theorem span_unique {b : Int → Int} {p p' : Int} {s s' : Nat}
    (h : IsSpan b p s) (h' : IsSpan b p' s') : p = p' ∧ s = s' := by
  have a1 := h.2.2 p' h'.1
  have a2 := h'.2.2 p h.1
  have a3 := h.2.2 (p' + s') h'.2.1
  have a4 := h'.2.2 (p + s) h.2.1
  omega

theorem PhiEq_unique {b : Int → Int} {v v' : Int} (h : PhiEq b v) (h' : PhiEq b v') : v = v' := by
  obtain ⟨p, s, hs, rfl⟩ := h
  obtain ⟨p', s', hs', rfl⟩ := h'
  obtain ⟨rfl, rfl⟩ := span_unique hs hs'
  rfl

/-! ## existence of the span -/

theorem exists_least (P : Int → Prop) (lo : Int) :
    ∀ n : Nat, (∃ k, P k ∧ lo ≤ k ∧ k ≤ lo + n) →
      ∃ k, P k ∧ lo ≤ k ∧ ∀ j, lo ≤ j → j < k → ¬ P j
  | 0, ⟨k, hk, h1, h2⟩ => ⟨k, hk, h1, fun j hj1 hj2 => by omega⟩
  | n + 1, ⟨k, hk, h1, h2⟩ => by
    by_cases hex : ∃ k, P k ∧ lo ≤ k ∧ k ≤ lo + n
    · exact exists_least P lo n hex
    · refine ⟨k, hk, h1, fun j hj1 hj2 hj => hex ⟨j, hj, hj1, ?_⟩⟩
      have : k = lo + (n + 1 : Nat) := by
        refine Classical.byContradiction fun hne => hex ⟨k, hk, h1, ?_⟩
        push_cast at h2 ⊢; omega
      push_cast at this; omega

theorem span_exists {b : Int → Int} (hb : FinSupp b) (hne : ∃ k, b k ≠ 0) :
    ∃ p s, IsSpan b p s := by
  obtain ⟨N, hN⟩ := hb
  obtain ⟨k0, hk0⟩ := hne
  have hk0N := hN k0 hk0
  -- least element of the support
  obtain ⟨p, hp, hp1, hp2⟩ := exists_least (fun k => b k ≠ 0) (-(N : Int)) (2 * N)
    ⟨k0, hk0, hk0N.1, by omega⟩
  -- greatest element: least element of the reflected support
  obtain ⟨r, hr, hr1, hr2⟩ := exists_least (fun k => b (-k) ≠ 0) (-(N : Int)) (2 * N)
    ⟨-k0, by simp [hk0], by omega, by omega⟩
  have hpk : ∀ k, b k ≠ 0 → p ≤ k := fun k hk => by
    have := hN k hk
    refine Classical.byContradiction fun h => hp2 k (by omega) (by omega) hk
  have hrk : ∀ k, b k ≠ 0 → k ≤ -r := fun k hk => by
    have := hN k hk
    refine Classical.byContradiction fun h => hr2 (-k) (by omega) (by omega) (by simp [hk])
  have hpr : p ≤ -r := hpk (-r) hr
  refine ⟨p, (-r - p).toNat, hp, ?_, fun k hk => ⟨hpk k hk, ?_⟩⟩
  · have : p + ((-r - p).toNat : Int) = -r := by omega
    rw [this]; exact hr
  · have := hrk k hk; omega

/-! ## basic facts about the profile -/

theorem prof_nonneg (b : Int → Int) (p : Int) (s : Nat) (k : Int) : 0 ≤ prof b p s k := by
  unfold prof; split
  · have := mx1_def (iabs (b k)); omega
  · omega

theorem prof_in {b : Int → Int} {p : Int} {s : Nat} {k : Int} (h1 : p ≤ k) (h2 : k ≤ p + s) :
    prof b p s k = mx1 (iabs (b k)) := by
  unfold prof; rw [if_pos ⟨h1, h2⟩]

theorem prof_out {b : Int → Int} {p : Int} {s : Nat} {k : Int} (h : k < p ∨ p + s < k) :
    prof b p s k = 0 := by
  unfold prof; rw [if_neg (by omega)]

theorem prof_ge_one {b : Int → Int} {p : Int} {s : Nat} {k : Int} (h1 : p ≤ k) (h2 : k ≤ p + s) :
    1 ≤ prof b p s k := by
  rw [prof_in h1 h2]; have := mx1_def (iabs (b k)); omega

theorem prof_ge_abs {b : Int → Int} {p : Int} {s : Nat} {k : Int} (h1 : p ≤ k) (h2 : k ≤ p + s) :
    iabs (b k) ≤ prof b p s k := by
  rw [prof_in h1 h2]; have := mx1_def (iabs (b k)); omega

/-- the profile at a nonzero coefficient is |b_k| -/
theorem prof_eq_abs {b : Int → Int} {p : Int} {s : Nat} {k : Int} (h1 : p ≤ k) (h2 : k ≤ p + s)
    (hk : b k ≠ 0) : prof b p s k = iabs (b k) := by
  rw [prof_in h1 h2]; have := mx1_def (iabs (b k)); have := iabs_def (b k); omega

/-- the window sum of the profile may be taken over [p-1, q+1] -/
theorem sum_prof_wide (b : Int → Int) (p : Int) (s : Nat) :
    sumI (prof b p s) (p - 1) (s + 3) = sumI (prof b p s) p (s + 1) := by
  rw [show s + 3 = (1 + (s + 1)) + 1 by omega, sumI_succ, sumI_append]
  have e1 : sumI (prof b p s) (p - 1) 1 = 0 := by
    simp only [sumI_succ, sumI_zero]; rw [prof_out (by omega)]; rfl
  have e2 : prof b p s (p - 1 + ((1 + (s + 1) : Nat) : Int)) = 0 := prof_out (by push_cast; omega)
  rw [e1, e2, show p - 1 + ((1 : Nat) : Int) = p by push_cast; omega]; omega

/-! ## invariances -/

theorem PhiW_congr {b c : Int → Int} {p : Int} {s : Nat}
    (h : ∀ k, iabs (b k) = iabs (c k)) : PhiW b p s = PhiW c p s := by
  have : prof b p s = prof c p s := by
    funext k; unfold prof; rw [h k]
  unfold PhiW; rw [this]

theorem PhiW_neg (b : Int → Int) (p : Int) (s : Nat) : PhiW (fun k => - b k) p s = PhiW b p s :=
  PhiW_congr (fun k => iabs_neg (b k))

theorem iabs_sub_comm (x y : Int) : iabs (x - y) = iabs (y - x) := by
  have := iabs_def (x - y); have := iabs_def (y - x); omega

theorem PhiW_shift (b : Int → Int) (p j : Int) (s : Nat) :
    PhiW (fun k => b (k + j)) (p - j) s = PhiW b p s := by
  have hp : prof (fun k => b (k + j)) (p - j) s = fun k => prof b p s (k + j) := by
    funext k; unfold prof
    by_cases h : p - j ≤ k ∧ k ≤ p - j + s
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  unfold PhiW tvI; rw [hp]
  have e1 : sumI (fun k => prof b p s (k + j)) (p - j) (s + 1) = sumI (prof b p s) p (s + 1) := by
    rw [sumI_shift, show p - j + j = p by omega]
  have e2 : sumI (fun k => iabs (prof b p s (k + 1 + j) - prof b p s (k + j))) (p - j - 1) (s + 2)
      = sumI (fun k => iabs (prof b p s (k + 1) - prof b p s k)) (p - 1) (s + 2) := by
    rw [show p - 1 = p - j - 1 + j by omega, ← sumI_shift]
    apply sumI_congr; intro i _
    show iabs (prof b p s (p - j - 1 + i + 1 + j) - _) = iabs (prof b p s (p - j - 1 + i + j + 1) - _)
    rw [show p - j - 1 + (i : Int) + 1 + j = p - j - 1 + i + j + 1 by omega]
  rw [e1]; exact congrArg (4 * sumI (prof b p s) p (s + 1) + ·) e2

theorem PhiW_rev (b : Int → Int) (p : Int) (s : Nat) :
    PhiW (fun k => b (-k)) (-(p + s)) s = PhiW b p s := by
  have hp : prof (fun k => b (-k)) (-(p + s)) s = fun k => prof b p s (-k) := by
    funext k; unfold prof
    by_cases h : -(p + s) ≤ k ∧ k ≤ -(p + s) + s
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  unfold PhiW tvI; rw [hp]
  have e1 : sumI (fun k => prof b p s (-k)) (-(p + s)) (s + 1) = sumI (prof b p s) p (s + 1) := by
    apply sumI_rev; intro i hi
    show prof b p s _ = prof b p s _
    congr 1; push_cast; omega
  have e2 : sumI (fun k => iabs (prof b p s (-(k + 1)) - prof b p s (-k))) (-(p + s) - 1) (s + 2)
      = sumI (fun k => iabs (prof b p s (k + 1) - prof b p s k)) (p - 1) (s + 2) := by
    apply sumI_rev; intro i hi
    show iabs (prof b p s (-(-(p + s) - 1 + i + 1)) - prof b p s (-(-(p + s) - 1 + i))) =
      iabs (prof b p s (p - 1 + (((s + 2 : Nat) : Int) - 1 - i) + 1) -
        prof b p s (p - 1 + (((s + 2 : Nat) : Int) - 1 - i)))
    have h1 : -(-(p + s) - 1 + (i : Int) + 1) = p - 1 + (((s + 2 : Nat) : Int) - 1 - i) := by
      push_cast; omega
    have h2 : -(-(p + s) - 1 + (i : Int)) = p - 1 + (((s + 2 : Nat) : Int) - 1 - i) + 1 := by
      push_cast; omega
    rw [h1, h2, iabs_sub_comm]
  rw [e1]; exact congrArg (4 * sumI (prof b p s) p (s + 1) + ·) e2

/-! ## the comparison lemma -/

/-- if `D ≥ b̃ ≥ 0` on `[p-1, q+1]` then `4 Σ D + TV(D) ≥ Φ(b)` (window `[p-1, q+1]`) -/
theorem phi_le_of_dom (b D : Int → Int) (p : Int) (s : Nat)
    (hD : ∀ i : Nat, i < s + 3 → prof b p s (p - 1 + i) ≤ D (p - 1 + i)) :
    PhiW b p s ≤ 4 * sumI D (p - 1) (s + 3) + tvI D (p - 1) (s + 2) := by
  let δ : Int → Int := fun k => D k - prof b p s k
  have hδ : ∀ i : Nat, i < s + 3 → 0 ≤ δ (p - 1 + i) := fun i hi => by
    have := hD i hi; show 0 ≤ D _ - _; omega
  -- sums
  have hsum : sumI D (p - 1) (s + 3) = sumI (prof b p s) (p - 1) (s + 3) + sumI δ (p - 1) (s + 3) := by
    rw [← sumI_add]; apply sumI_congr; intro i _; show D _ = _ + (D _ - _); omega
  -- total variations
  have htv1 : tvI (prof b p s) (p - 1) (s + 2) ≤ tvI D (p - 1) (s + 2) + tvI (fun k => - δ k) (p - 1) (s + 2) := by
    have : tvI (prof b p s) (p - 1) (s + 2) = tvI (fun k => D k + - δ k) (p - 1) (s + 2) := by
      apply tvI_congr; intro i _; show _ = D _ + -(D _ - _); omega
    rw [this]; exact tvI_add_le _ _ _ _
  have htv2 : tvI (fun k => - δ k) (p - 1) (s + 2) ≤ 2 * sumI δ (p - 1) (s + 3) := by
    have hle : tvI (fun k => - δ k) (p - 1) (s + 2) ≤
        sumI (fun k => δ (k + 1) + δ k) (p - 1) (s + 2) := by
      unfold tvI; apply sumI_le; intro i hi
      have a1 := hδ i (by omega)
      have a2 := hδ (i + 1) (by omega)
      rw [show p - 1 + ((i + 1 : Nat) : Int) = p - 1 + i + 1 by push_cast; omega] at a2
      have := iabs_def (-δ (p - 1 + i + 1) - -δ (p - 1 + i))
      show iabs (-δ (p - 1 + i + 1) - -δ (p - 1 + i)) ≤ δ (p - 1 + i + 1) + δ (p - 1 + i)
      omega
    rw [sumI_add] at hle
    have h1 : sumI (fun k => δ (k + 1)) (p - 1) (s + 2) = sumI δ p (s + 2) := by
      rw [sumI_shift]; congr 1; omega
    have h2 : sumI δ p (s + 2) ≤ sumI δ (p - 1) (s + 3) := by
      rw [show s + 3 = 1 + (s + 2) by omega, sumI_append δ (p - 1) 1 (s + 2)]
      have : sumI δ (p - 1) 1 = δ (p - 1) := by simp [sumI_succ, sumI_zero]
      have h0 := hδ 0 (by omega)
      rw [show p - 1 + ((0 : Nat) : Int) = p - 1 by omega] at h0
      rw [this, show p - 1 + ((1 : Nat) : Int) = p by push_cast; omega]; omega
    have h3 : sumI δ (p - 1) (s + 2) ≤ sumI δ (p - 1) (s + 3) := by
      rw [show s + 3 = s + 2 + 1 from rfl, sumI_succ δ (p - 1) (s + 2)]
      have := hδ (s + 2) (by omega); omega
    omega
  have hw := sum_prof_wide b p s
  have hpos : 0 ≤ sumI δ (p - 1) (s + 3) := sumI_nonneg hδ
  unfold PhiW
  omega

end Dev
