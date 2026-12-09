/-
DevLower.lean  --  Mathlib-free (Lean core v4.13.0).  Imports DevCount.

Theorem thm:length (a) and (b) of deviation_depth.tex: the lower bound ℓ(τ_A) ≥ Φ(A/2).

* `tau_even` (thm:length(a)): if a word represents τ_A (A ∈ Λ, i.e. finitely supported), then
  every coefficient of A is even.
* `lower_bound`: every closed walk (from any vertex of L) collecting A = 2b, b ≠ 0, has length
  ≥ Φ(b).  The draft takes a shortest word in the conjugacy class; here the same reduction is
  done on closed walks: deleting `ss` and rotating a closed walk keep the collected A exactly
  (`cancel_pair`, `rotate_closed`), so no conjugation formula is needed.  For a closed walk h·u
  without `hh` cyclically, `count_main` combines the word count, the bounce count, the window
  count and m_k ≥ 2 b̃_k with `phi_le_of_dom`.
* `length_lower` / `isLen_lower` (thm:length(b), inequality): every word for τ_A has length
  ≥ Φ(A/2); so does the word length.
-/
import DevCount

namespace Dev

theorem count_main (v : LEl) (u : List Gen) (b : Int → Int) (p : Int) (s : Nat)
    (hc : endV v (Gen.h :: u) = v) (hno : noHH (Gen.h :: u ++ [Gen.h]))
    (hA : ∀ j, charge v (Gen.h :: u) j = 2 * b j) (hs : IsSpan b p s) :
    PhiW b p s ≤ ((Gen.h :: u).length : Int) := by
  have ec : crs v (.h :: u) = crossOf v :: crs (step v .h) u := by
    show (if Gen.h = Gen.h then [crossOf v] else []) ++ _ = _
    rw [if_pos rfl]; rfl
  have hch : ChainFrom v.k (crossOf v :: crs (step v .h) u) v.k := by
    have := crs_chain v (Gen.h :: u); rw [hc, ec] at this; exact this
  have hwc := word_count v u hc hno
  rw [ec] at hwc
  have hcb : ∀ k, iabs (b k) ≤ cntD (crossOf v :: crs (step v .h) u) k := by
    intro k
    have h1 := (charge_bound v (Gen.h :: u) k).1
    rw [ec, hA k] at h1
    have := cnt_closed hch k
    have := iabs_def (2 * b k); have := iabs_def (b k)
    omega
  generalize crs (step v .h) u = R at hch hwc hcb
  generalize hC : crossOf v :: R = C at hch hwc hcb
  have hcl : ∀ k, cntU C k = cntD C k := cnt_closed hch
  -- the profile is dominated by the crossing counts
  have hone : ∀ k, p ≤ k → k ≤ p + s → 1 ≤ cntD C k := by
    intro k h1 h2
    have hp : 1 ≤ cntD C p + cntU C p := by
      have := hcb p; have := hcl p; have := iabs_def (b p); have := hs.1; omega
    have hq : 1 ≤ cntD C (p + s) + cntU C (p + s) := by
      have := hcb (p + s); have := hcl (p + s); have := iabs_def (b (p + s)); have := hs.2.1; omega
    exact all_rungs hch hp hq h1 h2
  have hprof : ∀ k, prof b p s k ≤ cntD C k := by
    intro k
    by_cases hk : p ≤ k ∧ k ≤ p + s
    · rw [prof_in hk.1 hk.2]
      have := mx1_def (iabs (b k)); have := hcb k; have := hone k hk.1 hk.2; omega
    · rw [prof_out (by omega)]; exact cntD_nonneg C k
  have hphi := phi_le_of_dom b (cntD C) p s (fun i _ => hprof _)
  -- the window sum
  have hsum : 2 * sumI (cntD C) (p - 1) (s + 3) ≤ (C.length : Int) := by
    have := cnt_window C (p - 1) (s + 3)
    rw [sumI_add (cntD C) (cntU C)] at this
    have e : sumI (cntU C) (p - 1) (s + 3) = sumI (cntD C) (p - 1) (s + 3) :=
      sumI_congr (fun i _ => hcl _)
    omega
  -- the total variation
  have htv : tvI (cntD C) (p - 1) (s + 2) ≤ psum turnI (crossOf v) C := by
    have e : tvI (cntD C) (p - 1) (s + 2) = tvI (cntU C) (p - 1) (s + 2) :=
      tvI_congr (fun i _ => (hcl _).symm)
    rw [e]; subst hC; exact tv_le_turns hch (p - 1) (s + 2)
  omega

theorem charge_noh (v : LEl) (w : List Gen) (hw : ∀ x ∈ w, x ≠ Gen.h) (j : Int) :
    charge v w j = 0 := by
  induction w generalizing v with
  | nil => rfl
  | cons s w ih =>
    rw [charge_cons, if_neg (hw s (List.Mem.head _)),
      ih (step v s) (fun x hx => hw x (List.Mem.tail _ hx))]
    rfl

theorem has_h {v : LEl} {w : List Gen} {b : Int → Int} {p : Int} {s : Nat}
    (hA : ∀ j, charge v w j = 2 * b j) (hs : IsSpan b p s) : Gen.h ∈ w := by
  refine Classical.byContradiction fun hn => ?_
  have := charge_noh v w (fun x hx hxe => hn (hxe ▸ hx)) p
  rw [hA p] at this
  exact hs.1 (by omega)

/-- **lower bound for closed walks**: a closed walk from any vertex collecting `2b`, `b ≠ 0`,
has length ≥ Φ(b) -/
theorem lower_bound (n : Nat) : ∀ (v : LEl) (w : List Gen) (b : Int → Int) (p : Int) (s : Nat),
    w.length ≤ n → endV v w = v → (∀ j, charge v w j = 2 * b j) → IsSpan b p s →
    PhiW b p s ≤ (w.length : Int) := by
  induction n with
  | zero =>
    intro v w b p s hl _ hA hs
    have hm := has_h hA hs
    have : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; cases hm
  | succ n ih =>
    intro v w b p s hl hc hA hs
    obtain ⟨w1, w2, rfl⟩ := List.append_of_mem (has_h hA hs)
    obtain ⟨hc', hA'⟩ := rotate_closed v w1 (Gen.h :: w2) hc
    have hlen : (w1 ++ Gen.h :: w2).length = (Gen.h :: (w2 ++ w1)).length := by
      simp only [List.length_append, List.length_cons]; omega
    rw [hlen]
    have hc2 : endV (endV v w1) (Gen.h :: (w2 ++ w1)) = endV v w1 := hc'
    have hA2 : ∀ j, charge (endV v w1) (Gen.h :: (w2 ++ w1)) j = 2 * b j :=
      fun j => (hA' j).trans (hA j)
    have hl2 : (Gen.h :: (w2 ++ w1)).length ≤ n + 1 := by rw [← hlen]; exact hl
    generalize endV v w1 = V at hc2 hA2
    generalize w2 ++ w1 = U at hc2 hA2 hl2 ⊢
    rcases hh_split U Gen.h with hno | ⟨x1, x2, hx⟩ | ⟨U', hU⟩ | ⟨_, hU⟩
    · exact count_main V U b p s hc2 hno hA2 hs
    · rw [hx] at hc2 hA2 hl2 ⊢
      obtain ⟨e1, e2⟩ := cancel_pair V x1 x2 Gen.h
      have hl3 : (x1 ++ Gen.h :: Gen.h :: x2).length = (x1 ++ x2).length + 2 := by
        simp only [List.length_append, List.length_cons]; omega
      have := ih V (x1 ++ x2) b p s (by omega) (by rw [← e1]; exact hc2)
        (fun j => by rw [← e2]; exact hA2 j) hs
      omega
    · subst hU
      obtain ⟨r1, r2⟩ := rotate_closed V (Gen.h :: U') [Gen.h] hc2
      obtain ⟨e1, e2⟩ := cancel_pair (endV V (Gen.h :: U')) [] U' Gen.h
      have hc3 : endV (endV V (Gen.h :: U')) U' = endV V (Gen.h :: U') := e1.symm.trans r1
      have hA3 : ∀ j, charge (endV V (Gen.h :: U')) U' j = 2 * b j :=
        fun j => (e2 j).symm.trans ((r2 j).trans (hA2 j))
      have hl3 : (Gen.h :: (U' ++ [Gen.h])).length = U'.length + 2 := by
        simp only [List.length_append, List.length_cons, List.length_nil]
      have := ih _ U' b p s (by omega) hc3 hA3 hs
      omega
    · subst hU
      have e : (step V Gen.h).refl = V.refl := congrArg LEl.refl hc2
      rw [step_refl] at e
      generalize V.refl = t at e
      cases t <;> exact absurd e (by decide)

/-! ## thm:length (a) and the inequality in (b) -/

theorem finSupp_of_two {A b : Int → Int} (hAb : ∀ j, A j = 2 * b j) (hb : FinSupp b) :
    FinSupp A := by
  obtain ⟨N, hN⟩ := hb
  exact ⟨N, fun k hk => hN k (fun h0 => hk (by rw [hAb, h0]; rfl))⟩

/-- **thm:length(a)**: if τ_A ∈ G (A ∈ Λ) then A ∈ 2Λ -/
theorem tau_even {A : Int → Int} (hA : FinSupp A) {w : List Gen} (hw : eval w = tau A) :
    ∀ j, ∃ t, A j = 2 * t := by
  obtain ⟨hcl, hch⟩ := (eval_eq_tau hA).1 hw
  intro j
  obtain ⟨t, ht⟩ := (charge_bound LEl.one w j).2
  have hc := crs_chain LEl.one w
  rw [hcl] at hc
  have := cnt_closed hc j
  rw [hch j] at ht
  exact ⟨t - cntD (crs LEl.one w) j, by omega⟩

/-- **thm:length(b), inequality**: every word for τ_A, A = 2b ≠ 0, has length ≥ Φ(b) -/
theorem length_lower {A b : Int → Int} {p : Int} {s : Nat} (hAb : ∀ j, A j = 2 * b j)
    (hs : IsSpan b p s) {w : List Gen} (hw : eval w = tau A) : PhiW b p s ≤ (w.length : Int) := by
  obtain ⟨hcl, hch⟩ := (eval_eq_tau (finSupp_of_two hAb hs.fin)).1 hw
  exact lower_bound w.length LEl.one w b p s (Nat.le_refl _) hcl
    (fun j => (hch j).trans (hAb j)) hs

theorem isLen_lower {A b : Int → Int} {p : Int} {s : Nat} (hAb : ∀ j, A j = 2 * b j)
    (hs : IsSpan b p s) {n : Nat} (hn : IsLen (tau A) n) : PhiW b p s ≤ (n : Int) := by
  obtain ⟨⟨w, hw, hl⟩, _⟩ := hn
  have := length_lower hAb hs hw
  rw [hl] at this; exact this

end Dev
