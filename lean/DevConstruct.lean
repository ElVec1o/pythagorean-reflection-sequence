/-
DevConstruct.lean  --  Mathlib-free (Lean core v4.13.0).  Imports DevSweep.

The construction in the proof of thm:length(c) (deviation_depth.tex): for every b ≠ 0 with span
[p, p+s] there is a closed walk of length exactly Φ(b) collecting 2b, which passes through 1 when
p ≤ 0 ≤ p+s.

The draft attaches one sweep to each pair (I, j), I a maximal interval of {b̃ ≥ j}, and inserts
the level-j sweeps into the level-(j−1) ones.  Here the same walk is built by induction on Σ b̃:
if some |b_k| ≥ 2, take a top plateau [l, r] (b̃ = J = max on it, < J next to it, `peel`),
lower |b_k| by one on it (`lower1`), build the walk for the lowered b, and insert the sweep of
[l, r] at the vertex −s_l t^{l−1}σ, which that walk passes through (`peel_good`); Φ drops by
exactly 4(r−l+1)+2, the length of the sweep (`phi_split`).  If all |b_k| ≤ 1 one sweep of
[p, p+s] does it (`base_good`), with s↑_k = −1, s↓_k = +1 at the zeros.
-/
import DevSweep

namespace Dev

/-! ## sums of interval indicators and the split of Φ -/

theorem sum_interval_gen (l r a : Int) (hal : a ≤ l) (hlr : l ≤ r) : ∀ n : Nat,
    sumI (fun k => ind (l ≤ k ∧ k ≤ r)) a n =
      if a + n ≤ l then 0 else if a + n ≤ r + 1 then a + n - l else r - l + 1
  | 0 => by rw [sumI_zero, if_pos (show a + ((0 : Nat) : Int) ≤ l by omega)]
  | n + 1 => by
    show sumI (fun k => ind (l ≤ k ∧ k ≤ r)) a n + ind (l ≤ a + (n : Int) ∧ a + (n : Int) ≤ r) = _
    rw [sum_interval_gen l r a hal hlr n]
    have := ind_def (l ≤ a + (n : Int) ∧ a + (n : Int) ≤ r)
    have e : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [e]
    (repeat' split) <;> omega

theorem sum_interval (l r p : Int) (s : Nat) (hpl : p ≤ l) (hlr : l ≤ r) (hrq : r ≤ p + s) :
    sumI (fun k => ind (l ≤ k ∧ k ≤ r)) p (s + 1) = r - l + 1 := by
  rw [sum_interval_gen l r p hpl hlr (s + 1)]
  (repeat' split) <;> omega

theorem tv_drop (P P' : Int → Int) (l r J : Int)
    (hP' : ∀ k, P' k = P k - ind (l ≤ k ∧ k ≤ r)) (hJ : ∀ k, l ≤ k → k ≤ r → P k = J)
    (hL : P (l - 1) ≤ J - 1) (hR : P (r + 1) ≤ J - 1) (hlr : l ≤ r) (k : Int) :
    iabs (P (k + 1) - P k) = iabs (P' (k + 1) - P' k) + ind (k = l - 1) + ind (k = r) := by
  rw [hP' (k + 1), hP' k]
  have d0 := ind_def (l ≤ k ∧ k ≤ r); have d1 := ind_def (l ≤ k + 1 ∧ k + 1 ≤ r)
  have e1 := ind_def (k = l - 1); have e2 := ind_def (k = r)
  have a1 := iabs_def (P (k + 1) - P k)
  have a2 := iabs_def (P (k + 1) - ind (l ≤ k + 1 ∧ k + 1 ≤ r) - (P k - ind (l ≤ k ∧ k ≤ r)))
  by_cases c1 : k = l - 1
  · have := hJ (k + 1) (by omega) (by omega)
    have : P k ≤ J - 1 := by rw [c1]; exact hL
    omega
  by_cases c2 : k = r
  · have := hJ k (by omega) (by omega)
    have : P (k + 1) ≤ J - 1 := by rw [c2]; exact hR
    omega
  by_cases c3 : l ≤ k ∧ k < r
  · have := hJ k (by omega) (by omega); have := hJ (k + 1) (by omega) (by omega); omega
  · omega

/-- lowering a plateau [l, r] at the top level J by one lowers Φ by 4(r − l + 1) + 2 -/
theorem phi_split (P P' : Int → Int) (p : Int) (s : Nat) (l r J : Int) (hpl : p ≤ l)
    (hlr : l ≤ r) (hrq : r ≤ p + s)
    (hP' : ∀ k, P' k = P k - ind (l ≤ k ∧ k ≤ r)) (hJ : ∀ k, l ≤ k → k ≤ r → P k = J)
    (hL : P (l - 1) ≤ J - 1) (hR : P (r + 1) ≤ J - 1) :
    4 * sumI P p (s + 1) + tvI P (p - 1) (s + 2) =
      4 * sumI P' p (s + 1) + tvI P' (p - 1) (s + 2) + (4 * (r - l + 1) + 2) := by
  have hs : sumI P p (s + 1) = sumI P' p (s + 1) + (r - l + 1) := by
    rw [← sum_interval l r p s hpl hlr hrq, ← sumI_add]
    apply sumI_congr; intro i _; rw [hP']; omega
  have ht : tvI P (p - 1) (s + 2) = tvI P' (p - 1) (s + 2) + 2 := by
    unfold tvI
    have e : sumI (fun k => iabs (P (k + 1) - P k)) (p - 1) (s + 2) =
        sumI (fun k => (iabs (P' (k + 1) - P' k) + ind (k = l - 1)) + ind (k = r)) (p - 1) (s + 2) :=
      sumI_congr (fun i _ => tv_drop P P' l r J hP' hJ hL hR hlr _)
    rw [e, sumI_add, sumI_add]
    have h1 := sumI_single (l - 1) 1 (p - 1) (s + 2)
    have h2 := sumI_single r 1 (p - 1) (s + 2)
    have e1 : sumI (fun k => ind (k = l - 1)) (p - 1) (s + 2) =
        sumI (fun k => if k = l - 1 then 1 else 0) (p - 1) (s + 2) := rfl
    have e2 : sumI (fun k => ind (k = r)) (p - 1) (s + 2) =
        sumI (fun k => if k = r then 1 else 0) (p - 1) (s + 2) := rfl
    rw [e1, e2, h1, h2, if_pos (by omega), if_pos (by omega)]; omega
  rw [hs, ht]; omega

/-! ## the top plateau -/

theorem window_max (f : Int → Int) (a : Int) : ∀ n : Nat,
    ∃ m, a ≤ m ∧ m ≤ a + n ∧ ∀ k, a ≤ k → k ≤ a + n → f k ≤ f m
  | 0 => ⟨a, Int.le_refl _, by omega, fun k h1 h2 => by
      have : k = a := by omega
      rw [this]; exact Int.le_refl _⟩
  | n + 1 => by
    obtain ⟨m, h1, h2, h3⟩ := window_max f a n
    by_cases hf : f (a + ((n + 1 : Nat) : Int)) ≤ f m
    · refine ⟨m, h1, by omega, fun k hk1 hk2 => ?_⟩
      by_cases e : k = a + ((n + 1 : Nat) : Int)
      · rw [e]; exact hf
      · exact h3 k hk1 (by omega)
    · refine ⟨a + ((n + 1 : Nat) : Int), by omega, Int.le_refl _, fun k hk1 hk2 => ?_⟩
      by_cases e : k = a + ((n + 1 : Nat) : Int)
      · rw [e]; exact Int.le_refl _
      · have := h3 k hk1 (by omega); omega

theorem iabs_zero : iabs 0 = 0 := by decide

theorem span_out {b : Int → Int} {p : Int} {s : Nat} (hs : IsSpan b p s) {k : Int}
    (hk : k < p ∨ p + s < k) : b k = 0 :=
  Classical.byContradiction fun hne => by have := hs.2.2 k hne; omega

theorem peel {b : Int → Int} {p : Int} {s : Nat} (hs : IsSpan b p s)
    (hbig : ∃ k, 2 ≤ iabs (b k)) :
    ∃ l r J : Int, p ≤ l ∧ l ≤ r ∧ r ≤ p + s ∧ 2 ≤ J ∧
      (∀ k, l ≤ k → k ≤ r → iabs (b k) = J) ∧ iabs (b (l - 1)) < J ∧ iabs (b (r + 1)) < J := by
  obtain ⟨k0, hk0⟩ := hbig
  have hk0in : p ≤ k0 ∧ k0 ≤ p + s :=
    hs.2.2 k0 (fun h => by rw [h, iabs_zero] at hk0; omega)
  obtain ⟨km, hm1, hm2, hmax0⟩ := window_max (fun k => iabs (b k)) p s
  have hmax : ∀ k, p ≤ k → k ≤ p + s → iabs (b k) ≤ iabs (b km) := hmax0
  have hJ2 : 2 ≤ iabs (b km) := by have := hmax k0 hk0in.1 hk0in.2; omega
  obtain ⟨l, hl2', hl1, hlmin'⟩ :=
    exists_least (fun k => iabs (b k) = iabs (b km)) p s ⟨km, rfl, hm1, hm2⟩
  have hl2 : iabs (b l) = iabs (b km) := hl2'
  have hlmin : ∀ j, p ≤ j → j < l → ¬ iabs (b j) = iabs (b km) := hlmin'
  have hlkm : l ≤ km := Classical.byContradiction fun h => hlmin km hm1 (by omega) rfl
  have hq1 : iabs (b (p + s + 1)) < iabs (b km) := by
    rw [span_out hs (Or.inr (by omega)), iabs_zero]; omega
  obtain ⟨r, hr2', hr1, hrmin'⟩ :=
    exists_least (fun k => iabs (b (k + 1)) < iabs (b km)) l (p + s - l).toNat
      ⟨p + s, hq1, by omega, by omega⟩
  have hr2 : iabs (b (r + 1)) < iabs (b km) := hr2'
  have hrmin : ∀ j, l ≤ j → j < r → ¬ iabs (b (j + 1)) < iabs (b km) := hrmin'
  have hrq : r ≤ p + s := Classical.byContradiction fun h => hrmin (p + s) (by omega) (by omega) hq1
  refine ⟨l, r, iabs (b km), hl1, hr1, hrq, hJ2, ?_, ?_, hr2⟩
  · intro k h1 h2
    by_cases e : k = l
    · rw [e]; exact hl2
    · have h3 := hrmin (k - 1) (by omega) (by omega)
      rw [show k - 1 + 1 = k by omega] at h3
      have := hmax k (by omega) (by omega)
      omega
  · by_cases e : p ≤ l - 1
    · have h3 := hlmin (l - 1) e (by omega)
      have := hmax (l - 1) e (by omega)
      omega
    · rw [span_out hs (Or.inl (by omega)), iabs_zero]; omega

/-! ## lowering a plateau -/

def lower1 (b : Int → Int) (l r : Int) (k : Int) : Int :=
  if l ≤ k ∧ k ≤ r then (if b k < 0 then b k + 1 else b k - 1) else b k

theorem sgnI_true : sgnI true = -1 := rfl
theorem sgnI_false : sgnI false = 1 := rfl

theorem lower1_in {b : Int → Int} {l r k J : Int} (hk : l ≤ k ∧ k ≤ r) (hJ : iabs (b k) = J)
    (h2 : 2 ≤ J) :
    iabs (lower1 b l r k) = J - 1 ∧ b k = lower1 b l r k + sgnI (decide (b k < 0)) ∧
      decide (lower1 b l r k < 0) = decide (b k < 0) ∧ lower1 b l r k ≠ 0 := by
  unfold lower1; rw [if_pos hk]
  have a1 := iabs_def (b k)
  by_cases hn : b k < 0
  · rw [if_pos hn, decide_eq_true hn, sgnI_true, decide_eq_true (show b k + 1 < 0 by omega)]
    have a2 := iabs_def (b k + 1)
    exact ⟨by omega, by omega, rfl, by omega⟩
  · rw [if_neg hn, decide_eq_false hn, sgnI_false, decide_eq_false (show ¬ b k - 1 < 0 by omega)]
    have a2 := iabs_def (b k - 1)
    exact ⟨by omega, by omega, rfl, by omega⟩

theorem lower1_out {b : Int → Int} {l r k : Int} (hk : ¬(l ≤ k ∧ k ≤ r)) : lower1 b l r k = b k := by
  unfold lower1; rw [if_neg hk]

/-! ## the walks -/

/-- a closed walk from v for 2b of length Φ(b), through 1 if 0 ∈ [p, p+s], and through every
−s_k t^{k−1}σ with b_k ≠ 0 -/
def Good (p : Int) (s : Nat) (b : Int → Int) (v : LEl) (W : List Gen) : Prop :=
  endV v W = v ∧ (∀ j, charge v W j = 2 * b j) ∧ (W.length : Int) = PhiW b p s ∧
  (p ≤ 0 → 0 ≤ p + s → LEl.one ∈ path v W) ∧
  ∀ k, p ≤ k → k ≤ p + s → b k ≠ 0 → (⟨!(decide (b k < 0)), k - 1, true⟩ : LEl) ∈ path v W

def suB (b : Int → Int) (k : Int) : Bool := decide (b k ≤ 0)
def sdB (b : Int → Int) (k : Int) : Bool := decide (b k < 0)

theorem sg_eq {b : Int → Int} {k : Int} (h : b k ≠ 0) : suB b k = sdB b k := by
  unfold suB sdB
  by_cases hn : b k < 0
  · rw [decide_eq_true hn, decide_eq_true (show b k ≤ 0 by omega)]
  · rw [decide_eq_false hn, decide_eq_false (show ¬ b k ≤ 0 by omega)]

theorem base_good {b : Int → Int} {p : Int} {s : Nat} (hs : IsSpan b p s)
    (hsmall : ∀ k, iabs (b k) ≤ 1) : ∃ v W, Good p s b v W := by
  obtain ⟨hc, hch, hlen, hvis, hone⟩ :=
    sweep_spec (suB b) (sdB b) p s (sg_eq hs.1) (sg_eq hs.2.1)
  refine ⟨_, _, hc, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [hch j]
    by_cases hj : p ≤ j ∧ j ≤ p + s
    · rw [if_pos hj]
      unfold suB sdB
      have := hsmall j; have := iabs_def (b j)
      by_cases h1 : b j < 0
      · rw [decide_eq_true h1, decide_eq_true (show b j ≤ 0 by omega), sgnI_true]; omega
      · by_cases h2 : b j = 0
        · rw [decide_eq_false h1, decide_eq_true (show b j ≤ 0 by omega), sgnI_true, sgnI_false]
          omega
        · rw [decide_eq_false h1, decide_eq_false (show ¬ b j ≤ 0 by omega), sgnI_false]; omega
    · rw [if_neg hj, span_out hs (by omega)]; rfl
  · rw [hlen]
    have hP' : ∀ k, (fun _ => (0 : Int)) k = prof b p s k - ind (p ≤ k ∧ k ≤ p + s) := by
      intro k
      by_cases hk : p ≤ k ∧ k ≤ p + s
      · rw [prof_in hk.1 hk.2, ind_pos hk]
        have := hsmall k; have := mx1_def (iabs (b k)); have := iabs_nonneg (b k)
        show (0 : Int) = _; omega
      · rw [prof_out (by omega), ind_neg hk]; rfl
    have hJ : ∀ k, p ≤ k → k ≤ p + s → prof b p s k = 1 := by
      intro k h1 h2
      rw [prof_in h1 h2]; have := hsmall k; have := mx1_def (iabs (b k)); omega
    have := phi_split (prof b p s) (fun _ => 0) p s p (p + s) 1 (Int.le_refl _) (by omega)
      (Int.le_refl _) hP' hJ (by rw [prof_out (by omega)]; decide)
      (by rw [prof_out (by omega)]; decide)
    have z1 : sumI (fun _ => (0 : Int)) p (s + 1) = 0 := sumI_const_zero _ _
    have z2 : tvI (fun _ => (0 : Int)) (p - 1) (s + 2) = 0 := by
      unfold tvI
      rw [sumI_congr (g := fun _ => 0) (fun i _ => by show iabs (0 - 0) = 0; decide)]
      exact sumI_const_zero _ _
    unfold PhiW; rw [this, z1, z2]; omega
  · intro hp0 h0s
    apply hone hp0 h0s
    by_cases h : b 0 ≤ 0
    · left; exact decide_eq_true h
    · right; exact decide_eq_false (by omega)
  · intro k h1 h2 hk
    have := hvis k h1 h2
    rw [sg_eq hk] at this
    exact this

theorem peel_good {b : Int → Int} {p : Int} {s : Nat} (hs : IsSpan b p s)
    (hbig : ∃ k, 2 ≤ iabs (b k)) :
    ∃ b', IsSpan b' p s ∧ sumI (prof b' p s) p (s + 1) + 1 ≤ sumI (prof b p s) p (s + 1) ∧
      ∀ v W, Good p s b' v W → ∃ v W, Good p s b v W := by
  obtain ⟨l, r, J, hpl, hlr, hrq, hJ2, hJ, hL, hR⟩ := peel hs hbig
  have hin := fun k (hk : l ≤ k ∧ k ≤ r) => lower1_in (b := b) hk (hJ k hk.1 hk.2) hJ2
  -- the lowered b has the same span
  have hne : ∀ k, lower1 b l r k ≠ 0 ↔ b k ≠ 0 := by
    intro k
    by_cases hk : l ≤ k ∧ k ≤ r
    · have := (hin k hk).2.2.2; have := hJ k hk.1 hk.2
      exact ⟨fun _ => fun h0 => by rw [h0, iabs_zero] at this; omega, fun _ => by assumption⟩
    · rw [lower1_out hk]
  have hs' : IsSpan (lower1 b l r) p s :=
    ⟨(hne p).2 hs.1, (hne (p + s)).2 hs.2.1, fun k hk => hs.2.2 k ((hne k).1 hk)⟩
  -- the profiles
  have hP' : ∀ k, prof (lower1 b l r) p s k = prof b p s k - ind (l ≤ k ∧ k ≤ r) := by
    intro k
    by_cases hk : p ≤ k ∧ k ≤ p + s
    · rw [prof_in hk.1 hk.2, prof_in hk.1 hk.2]
      by_cases hi : l ≤ k ∧ k ≤ r
      · rw [ind_pos hi, (hin k hi).1, hJ k hi.1 hi.2]
        have := mx1_def (J - 1); have := mx1_def J; omega
      · rw [ind_neg hi, lower1_out hi]; omega
    · rw [prof_out (by omega), prof_out (by omega), ind_neg (by omega)]; rfl
  have hPJ : ∀ k, l ≤ k → k ≤ r → prof b p s k = J := by
    intro k h1 h2
    rw [prof_in (by omega) (by omega), hJ k h1 h2]; have := mx1_def J; omega
  have hside : ∀ k, iabs (b k) < J → prof b p s k ≤ J - 1 := by
    intro k hk
    by_cases h : p ≤ k ∧ k ≤ p + s
    · rw [prof_in h.1 h.2]; have := mx1_def (iabs (b k)); omega
    · rw [prof_out (by omega)]; omega
  have hsplit := phi_split (prof b p s) (prof (lower1 b l r) p s) p s l r J hpl hlr hrq hP' hPJ
    (hside _ hL) (hside _ hR)
  have hsum : sumI (prof b p s) p (s + 1) =
      sumI (prof (lower1 b l r) p s) p (s + 1) + (r - l + 1) := by
    rw [← sum_interval l r p s hpl hlr hrq, ← sumI_add]
    apply sumI_congr; intro i _; rw [hP']; omega
  refine ⟨lower1 b l r, hs', by omega, ?_⟩
  -- inserting the sweep of [l, r]
  intro v W ⟨hc, hch, hlen, hone, hvis⟩
  have hn : l + ((r - l).toNat : Int) = r := by omega
  obtain ⟨sc, sch, slen, _, _⟩ := sweep_spec (sdB b) (sdB b) l (r - l).toNat rfl rfl
  have hz : (⟨!sdB b l, l - 1, true⟩ : LEl) ∈ path v W := by
    have := hvis l hpl (by omega) ((hne l).2 (by
      intro h0; have := hJ l (Int.le_refl _) hlr; rw [h0, iabs_zero] at this; omega))
    rw [(hin l ⟨Int.le_refl _, hlr⟩).2.2.1] at this
    exact this
  obtain ⟨W', e1, e2, e3, e4, _⟩ := insert_walk hz sc
  refine ⟨v, W', by rw [e1, hc], ?_, ?_, fun h1 h2 => e4 _ (hone h1 h2), ?_⟩
  · intro j
    rw [e2, hch, sch, hn]
    by_cases hj : l ≤ j ∧ j ≤ r
    · rw [if_pos hj]
      have := (hin j hj).2.1
      unfold sdB; omega
    · rw [if_neg hj, lower1_out hj]; omega
  · rw [e3]; push_cast; rw [hlen, slen]
    unfold PhiW; rw [hsplit]; omega
  · intro k h1 h2 hk
    have := hvis k h1 h2 ((hne k).2 hk)
    by_cases hi : l ≤ k ∧ k ≤ r
    · rw [(hin k hi).2.2.1] at this; exact e4 _ this
    · rw [lower1_out hi] at this; exact e4 _ this

/-- **the construction**: a closed walk for 2b of length exactly Φ(b) -/
theorem construct (p : Int) (s : Nat) : ∀ (n : Nat) (b : Int → Int), IsSpan b p s →
    sumI (prof b p s) p (s + 1) ≤ n → ∃ v W, Good p s b v W := by
  intro n
  induction n with
  | zero =>
    intro b hs hm
    by_cases hbig : ∃ k, 2 ≤ iabs (b k)
    · obtain ⟨b', hs', hm', _⟩ := peel_good hs hbig
      have : 0 ≤ sumI (prof b' p s) p (s + 1) := sumI_nonneg (fun i _ => prof_nonneg _ _ _ _)
      omega
    · exact base_good hs (fun k => Classical.byContradiction fun h => hbig ⟨k, by omega⟩)
  | succ n ih =>
    intro b hs hm
    by_cases hbig : ∃ k, 2 ≤ iabs (b k)
    · obtain ⟨b', hs', hm', htr⟩ := peel_good hs hbig
      obtain ⟨v, W, hg⟩ := ih b' hs' (by omega)
      exact htr v W hg
    · exact base_good hs (fun k => Classical.byContradiction fun h => hbig ⟨k, by omega⟩)

end Dev
