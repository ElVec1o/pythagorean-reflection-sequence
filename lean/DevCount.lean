/-
DevCount.lean  --  Mathlib-free (Lean core v4.13.0).  Imports DevWalk.

The counting half of the proof of thm:length(b) in deviation_depth.tex.

* `tv_le_turns`: for a closed chain of crossings, the total variation of k ↦ (number of upward
  crossings of rung k) over any window is at most the number of direction changes ("bounces",
  `psum turnI`) of the cyclic crossing sequence.  This is the per-cell count of the draft
  (a cell entered π_k times from above and left below ...), done as a sum over consecutive pairs.
* `cnt_window`: the crossings counted over any window of rungs are at most the number M of all
  crossings.
* `L_count` / `word_count`: a closed walk h·u with no `hh` (cyclically) has length
  ≥ 2M + (number of direction changes): a letter h at a rotation crosses downward, at a reflection
  upward, and each letter flips rotation/reflection, so a block of x,y-letters between two crossings
  has ≥ 1 letter, and ≥ 2 if the direction changes (the passes/bounces count of the draft).
* `all_rungs`: a closed chain that crosses rungs p and q crosses every rung in between.
-/
import DevWalk

namespace Dev

/-! ## sums over the cyclic sequence of consecutive pairs -/

/-- Σ g(c_i, c_{i+1}) over consecutive pairs of `C`, the last element paired with `c0` -/
def psum (g : Cr → Cr → Int) (c0 : Cr) : List Cr → Int
  | [] => 0
  | [c] => g c c0
  | c :: c' :: C => g c c' + psum g c0 (c' :: C)

theorem psum_add (f g : Cr → Cr → Int) (c0 : Cr) :
    ∀ C : List Cr, psum (fun x y => f x y + g x y) c0 C = psum f c0 C + psum g c0 C
  | [] => rfl
  | [_] => rfl
  | c :: c' :: C => by
    show f c c' + g c c' + psum _ c0 (c' :: C) =
      (f c c' + psum f c0 (c' :: C)) + (g c c' + psum g c0 (c' :: C))
    rw [psum_add f g c0 (c' :: C)]; omega

theorem psum_le {f g : Cr → Cr → Int} (c0 : Cr) (h : ∀ x y, f x y ≤ g x y) :
    ∀ C : List Cr, psum f c0 C ≤ psum g c0 C
  | [] => Int.le_refl _
  | [c] => h c c0
  | c :: c' :: C => by
    show f c c' + psum f c0 (c' :: C) ≤ g c c' + psum g c0 (c' :: C)
    have := psum_le c0 h (c' :: C); have := h c c'; omega

theorem psum_nonneg {f : Cr → Cr → Int} (c0 : Cr) (h : ∀ x y, 0 ≤ f x y) (C : List Cr) :
    0 ≤ psum f c0 C := by
  have := psum_le (f := fun _ _ => 0) c0 h C
  have e : psum (fun _ _ => (0 : Int)) c0 C = 0 := by
    have := psum_add (fun _ _ => (0 : Int)) (fun _ _ => 0) c0 C
    simp only [Int.add_zero] at this; omega
  omega

theorem psum_sumI (F : Int → Cr → Cr → Int) (c0 : Cr) (a : Int) (n : Nat) :
    ∀ C : List Cr, sumI (fun j => psum (F j) c0 C) a n =
      psum (fun x y => sumI (fun j => F j x y) a n) c0 C
  | [] => sumI_const_zero a n
  | [_] => rfl
  | c :: c' :: C => by
    show sumI (fun j => F j c c' + psum (F j) c0 (c' :: C)) a n =
      sumI (fun j => F j c c') a n + psum _ c0 (c' :: C)
    rw [sumI_add (fun j => F j c c') (fun j => psum (F j) c0 (c' :: C)), psum_sumI F c0 a n (c' :: C)]

theorem psum_congr_chain {f g : Cr → Cr → Int} {c0 : Cr} {b : Int}
    (hf : ∀ x y, land x = dep y → f x y = g x y) (h0 : dep c0 = b) :
    ∀ (C : List Cr) (a : Int) (c : Cr), ChainFrom a (c :: C) b →
      psum f c0 (c :: C) = psum g c0 (c :: C)
  | [], a, c, h => by
    have h2 : land c = b := (show dep c = a ∧ land c = b from h).2
    exact hf c c0 (h2.trans h0.symm)
  | c' :: C, a, c, h => by
    have h2 : ChainFrom (land c) (c' :: C) b := (show dep c = a ∧ _ from h).2
    have h3 : dep c' = land c := (show dep c' = land c ∧ _ from h2).1
    show f c c' + psum f c0 (c' :: C) = g c c' + psum g c0 (c' :: C)
    rw [hf c c' h3.symm, psum_congr_chain hf h0 C (land c) c' h2]

/-! ## the per-pair quantities -/

/-- an upward crossing of rung j -/
def upI (j : Int) (x : Cr) : Int := bif x.1 then 0 else ind (j = x.2)
/-- up across rung j, then down across rung j (a bounce at the top of cell j) -/
def PP (j : Int) (x y : Cr) : Int := bif x.1 then 0 else (bif y.1 then ind (j = x.2) else 0)
/-- up across rung j, then up across rung j+1 -/
def UU (j : Int) (x y : Cr) : Int := bif x.1 then 0 else (bif y.1 then 0 else ind (j = x.2))
/-- down across rung j+1, then up across rung j+1 (a bounce at the bottom of cell j) -/
def VV (j : Int) (x y : Cr) : Int := bif x.1 then (bif y.1 then 0 else ind (j + 1 = x.2)) else 0
/-- a change of direction -/
def turnI (x y : Cr) : Int := bif xor x.1 y.1 then 1 else 0

theorem id1 (j : Int) (x y : Cr) : upI j x = PP j x y + UU j x y := by
  rcases x with ⟨d, r⟩; rcases y with ⟨d', r'⟩
  cases d <;> cases d'
  · show ind (j = r) = 0 + ind (j = r); omega
  · show ind (j = r) = ind (j = r) + 0; omega
  · show (0 : Int) = 0 + 0; rfl
  · show (0 : Int) = 0 + 0; rfl

theorem id2 (j : Int) (x y : Cr) (h : land x = dep y) : upI (j + 1) y = UU j x y + VV j x y := by
  rcases x with ⟨d, r⟩; rcases y with ⟨d', r'⟩
  cases d <;> cases d'
  · have e : r = r' - 1 := h
    show ind (j + 1 = r') = ind (j = r) + 0
    have := ind_def (j + 1 = r'); have := ind_def (j = r); omega
  · show (0 : Int) = 0 + 0; rfl
  · have e : r - 1 = r' - 1 := h
    show ind (j + 1 = r') = 0 + ind (j + 1 = r)
    have := ind_def (j + 1 = r'); have := ind_def (j + 1 = r); omega
  · show (0 : Int) = 0 + 0; rfl

theorem PP_nonneg (j : Int) (x y : Cr) : 0 ≤ PP j x y := by
  rcases x with ⟨d, r⟩; rcases y with ⟨d', r'⟩
  cases d <;> cases d'
  · show (0 : Int) ≤ 0; decide
  · exact ind_nonneg _
  · show (0 : Int) ≤ 0; decide
  · show (0 : Int) ≤ 0; decide

theorem VV_nonneg (j : Int) (x y : Cr) : 0 ≤ VV j x y := by
  rcases x with ⟨d, r⟩; rcases y with ⟨d', r'⟩
  cases d <;> cases d'
  · show (0 : Int) ≤ 0; decide
  · show (0 : Int) ≤ 0; decide
  · exact ind_nonneg _
  · show (0 : Int) ≤ 0; decide

theorem ind_window (r a : Int) (n : Nat) : sumI (fun j => ind (j = r)) a n ≤ 1 := by
  have h := sumI_single r 1 a n
  have e : sumI (fun j => ind (j = r)) a n = sumI (fun k => if k = r then 1 else 0) a n := rfl
  rw [e, h]; split <;> omega

theorem pv_window (x y : Cr) (a : Int) (n : Nat) :
    sumI (fun j => PP j x y + VV j x y) a n ≤ turnI x y := by
  rcases x with ⟨d, r⟩; rcases y with ⟨d', r'⟩
  cases d <;> cases d'
  · have e : sumI (fun j => PP j (false, r) (false, r') + VV j (false, r) (false, r')) a n =
        sumI (fun _ => 0) a n := sumI_congr (fun i _ => rfl)
    rw [e, sumI_const_zero]; show (0 : Int) ≤ 0; decide
  · have e : sumI (fun j => PP j (false, r) (true, r') + VV j (false, r) (true, r')) a n =
        sumI (fun j => ind (j = r)) a n := sumI_congr (fun i _ => by
          show ind (a + i = r) + 0 = ind (a + i = r); omega)
    rw [e]; exact ind_window r a n
  · have e : sumI (fun j => PP j (true, r) (false, r') + VV j (true, r) (false, r')) a n =
        sumI (fun j => ind (j = r - 1)) a n := sumI_congr (fun i _ => by
          show 0 + ind (a + i + 1 = r) = ind (a + i = r - 1)
          have := ind_def (a + i + 1 = r); have := ind_def (a + i = r - 1); omega)
    rw [e]; exact ind_window (r - 1) a n
  · have e : sumI (fun j => PP j (true, r) (true, r') + VV j (true, r) (true, r')) a n =
        sumI (fun _ => 0) a n := sumI_congr (fun i _ => rfl)
    rw [e, sumI_const_zero]; show (0 : Int) ≤ 0; decide

theorem psum_fst (j : Int) (c0 : Cr) :
    ∀ C : List Cr, psum (fun x _ => upI j x) c0 C = cntU C j
  | [] => rfl
  | [c] => by show upI j c = upI j c + 0; omega
  | c :: c' :: C => by
    show upI j c + psum _ c0 (c' :: C) = upI j c + cntU (c' :: C) j
    rw [psum_fst j c0 (c' :: C)]

theorem psum_snd (j : Int) (c0 : Cr) :
    ∀ (C : List Cr) (c : Cr), psum (fun _ y => upI j y) c0 (c :: C) = cntU C j + upI j c0
  | [], c => by show upI j c0 = 0 + upI j c0; omega
  | c' :: C, c => by
    show upI j c' + psum _ c0 (c' :: C) = (upI j c' + cntU C j) + upI j c0
    rw [psum_snd j c0 C c']; omega

/-- **the bounce count**: TV of the crossing profile ≤ number of direction changes -/
theorem tv_le_turns {a : Int} {c0 : Cr} {R : List Cr} (h : ChainFrom a (c0 :: R) a)
    (lo : Int) (n : Nat) : tvI (cntU (c0 :: R)) lo n ≤ psum turnI c0 (c0 :: R) := by
  have h0 : dep c0 = a := (show dep c0 = a ∧ _ from h).1
  have key : ∀ j, iabs (cntU (c0 :: R) (j + 1) - cntU (c0 :: R) j) ≤
      psum (fun x y => PP j x y + VV j x y) c0 (c0 :: R) := by
    intro j
    have e1 : cntU (c0 :: R) j = psum (PP j) c0 (c0 :: R) + psum (UU j) c0 (c0 :: R) := by
      rw [← psum_fst j c0 (c0 :: R), ← psum_add]
      have : (fun x (_ : Cr) => upI j x) = (fun x y => PP j x y + UU j x y) := by
        funext x y; exact id1 j x y
      rw [this]
    have e2 : cntU (c0 :: R) (j + 1) = psum (UU j) c0 (c0 :: R) + psum (VV j) c0 (c0 :: R) := by
      have s1 : cntU (c0 :: R) (j + 1) = psum (fun _ y => upI (j + 1) y) c0 (c0 :: R) := by
        rw [psum_snd]; show upI (j + 1) c0 + cntU R (j + 1) = _; omega
      rw [s1, ← psum_add]
      exact psum_congr_chain (fun x y hxy => id2 j x y hxy) h0 R a c0 h
    rw [psum_add, e1, e2]
    have := psum_nonneg c0 (PP_nonneg j) (c0 :: R)
    have := psum_nonneg c0 (VV_nonneg j) (c0 :: R)
    have := iabs_def (psum (UU j) c0 (c0 :: R) + psum (VV j) c0 (c0 :: R) -
      (psum (PP j) c0 (c0 :: R) + psum (UU j) c0 (c0 :: R)))
    omega
  calc tvI (cntU (c0 :: R)) lo n
      ≤ sumI (fun j => psum (fun x y => PP j x y + VV j x y) c0 (c0 :: R)) lo n :=
        sumI_le (fun i _ => key (lo + i))
    _ = psum (fun x y => sumI (fun j => PP j x y + VV j x y) lo n) c0 (c0 :: R) :=
        psum_sumI (fun j x y => PP j x y + VV j x y) c0 lo n (c0 :: R)
    _ ≤ psum turnI c0 (c0 :: R) := psum_le c0 (fun x y => pv_window x y lo n) _

/-- the crossings over a window of rungs are at most all crossings -/
theorem cnt_window : ∀ (C : List Cr) (a : Int) (n : Nat),
    sumI (fun k => cntD C k + cntU C k) a n ≤ (C.length : Int)
  | [], a, n => by
    have : sumI (fun k => cntD [] k + cntU [] k) a n = sumI (fun _ => 0) a n :=
      sumI_congr (fun i _ => rfl)
    rw [this, sumI_const_zero, List.length_nil]; omega
  | (d, r) :: C, a, n => by
    have e : sumI (fun k => cntD ((d, r) :: C) k + cntU ((d, r) :: C) k) a n =
        sumI (fun k => ind (k = r) + (cntD C k + cntU C k)) a n := by
      apply sumI_congr; intro i _
      cases d
      · show (0 + cntD C (a + i)) + (ind (a + i = r) + cntU C (a + i)) = _; omega
      · show (ind (a + i = r) + cntD C (a + i)) + (0 + cntU C (a + i)) = _; omega
    rw [e, sumI_add (fun k => ind (k = r)) (fun k => cntD C k + cntU C k), List.length_cons]
    have := ind_window r a n; have := cnt_window C a n; omega

/-! ## the word count: |w| ≥ 2M + (direction changes) -/

/-- no two adjacent letters h -/
def noHH : List Gen → Prop
  | a :: b :: l => ¬(a = Gen.h ∧ b = Gen.h) ∧ noHH (b :: l)
  | _ => True

theorem noHH_tail {a : Gen} : ∀ {l : List Gen}, noHH (a :: l) → noHH l
  | [], _ => trivial
  | b :: l, h => (show _ ∧ noHH (b :: l) from h).2

theorem noHH_suffix : ∀ (l1 l2 : List Gen), noHH (l1 ++ l2) → noHH l2
  | [], _, h => h
  | _ :: l1, l2, h => noHH_suffix l1 l2 (noHH_tail h)

/-- direction changes along d, D, e -/
def turnsSeq : Bool → List Bool → Bool → Int
  | d, [], e => bif xor d e then 1 else 0
  | d, d1 :: D, e => (bif xor d d1 then 1 else 0) + turnsSeq d1 D e

theorem psum_turn (c0 : Cr) :
    ∀ (C : List Cr) (c : Cr), psum turnI c0 (c :: C) = turnsSeq c.1 (C.map Prod.fst) c0.1
  | [], _ => rfl
  | c' :: C, c => by
    show turnI c c' + psum turnI c0 (c' :: C) = _ + turnsSeq c'.1 (C.map Prod.fst) c0.1
    rw [psum_turn c0 C c']; rfl

/-- k letters x,y read since the last crossing, which had direction d; v the current vertex -/
def Inv (k : Nat) (v : LEl) (d : Bool) : Prop :=
  (k = 0 ∧ v.refl = d) ∨ (k = 1 ∧ v.refl = !d) ∨ 2 ≤ k

theorem inv_ok {k : Nat} {v : LEl} {d : Bool} (hi : Inv k v d) (hk : k ≠ 0) :
    1 + (bif xor d (!v.refl) then (1 : Int) else 0) ≤ k := by
  rcases hi with ⟨h1, _⟩ | ⟨h1, h2⟩ | h1
  · exact absurd h1 hk
  · rw [h2]; cases d
    · show (1 : Int) + 0 ≤ k; omega
    · show (1 : Int) + 0 ≤ k; omega
  · have : (bif xor d (!v.refl) then (1 : Int) else 0) ≤ 1 := by
      generalize xor d (!v.refl) = t; cases t <;> decide
    omega

theorem inv_h (v : LEl) : Inv 0 (step v .h) (!v.refl) := Or.inl ⟨rfl, step_refl v .h⟩

theorem inv_xy {k : Nat} {v : LEl} {d : Bool} (hi : Inv k v d) (s : Gen) :
    Inv (k + 1) (step v s) d := by
  rcases hi with ⟨h1, h2⟩ | ⟨h1, _⟩ | h1
  · right; left; exact ⟨by omega, by rw [step_refl, h2]⟩
  · right; right; omega
  · right; right; omega

theorem L_count : ∀ (u : List Gen) (v : LEl) (d : Bool) (k : Nat), Inv k v d →
    noHH ((if k = 0 then [Gen.h] else []) ++ u ++ [Gen.h]) →
    2 * ((crs v u).length : Int) + 1 + turnsSeq d ((crs v u).map Prod.fst) (!(endV v u).refl)
      ≤ (u.length : Int) + k
  | [], v, d, k, hi, hno => by
    have hk : k ≠ 0 := by
      intro h0; subst h0
      have : noHH [Gen.h, Gen.h] := hno
      exact (show ¬(Gen.h = Gen.h ∧ Gen.h = Gen.h) ∧ _ from this).1 ⟨rfl, rfl⟩
    have := inv_ok hi hk
    show 2 * ((0 : Nat) : Int) + 1 + (bif xor d (!v.refl) then (1 : Int) else 0) ≤ ((0 : Nat) : Int) + k
    omega
  | s :: u, v, d, k, hi, hno => by
    by_cases hs : s = .h
    · subst hs
      have hk : k ≠ 0 := by
        intro h0; subst h0
        have : noHH (Gen.h :: Gen.h :: (u ++ [Gen.h])) := hno
        exact (show ¬(Gen.h = Gen.h ∧ Gen.h = Gen.h) ∧ _ from this).1 ⟨rfl, rfl⟩
      have hno' : noHH ((if (0 : Nat) = 0 then [Gen.h] else []) ++ u ++ [Gen.h]) := by
        rw [if_neg hk] at hno
        rw [if_pos rfl]
        exact hno
      have ih := L_count u (step v .h) (!v.refl) 0 (inv_h v) hno'
      have := inv_ok hi hk
      have ec : crs v (.h :: u) = crossOf v :: crs (step v .h) u := by
        show (if Gen.h = Gen.h then [crossOf v] else []) ++ _ = _
        rw [if_pos rfl]; rfl
      have ee : endV v (.h :: u) = endV (step v .h) u := rfl
      rw [ec, ee]
      show 2 * (((crs (step v .h) u).length + 1 : Nat) : Int) + 1 +
        ((bif xor d (!v.refl) then (1 : Int) else 0) +
          turnsSeq (!v.refl) ((crs (step v .h) u).map Prod.fst) (!(endV (step v .h) u).refl))
        ≤ ((u.length + 1 : Nat) : Int) + k
      omega
    · have hno' : noHH ((if k + 1 = 0 then [Gen.h] else []) ++ u ++ [Gen.h]) := by
        rw [if_neg (Nat.succ_ne_zero k)]
        have h1 : noHH ((if k = 0 then [Gen.h] else []) ++ (s :: u ++ [Gen.h])) := by
          rw [← List.append_assoc]; exact hno
        exact noHH_tail (noHH_suffix _ _ h1)
      have ih := L_count u (step v s) d (k + 1) (inv_xy hi s) hno'
      have ec : crs v (s :: u) = crs (step v s) u := by
        show (if s = .h then [crossOf v] else []) ++ _ = _
        rw [if_neg hs]; rfl
      have ee : endV v (s :: u) = endV (step v s) u := rfl
      rw [ec, ee]
      show _ ≤ ((u.length + 1 : Nat) : Int) + k
      have e3 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
      omega

/-- **the word count** for a closed walk h·u without `hh` (read cyclically) -/
theorem word_count (v : LEl) (u : List Gen) (hc : endV v (Gen.h :: u) = v)
    (hno : noHH (Gen.h :: u ++ [Gen.h])) :
    2 * ((crs v (Gen.h :: u)).length : Int) + psum turnI (crossOf v) (crs v (Gen.h :: u))
      ≤ ((Gen.h :: u).length : Int) := by
  have hno' : noHH ((if (0 : Nat) = 0 then [Gen.h] else []) ++ u ++ [Gen.h]) := by
    rw [if_pos rfl]; exact hno
  have L := L_count u (step v .h) (!v.refl) 0 (inv_h v) hno'
  have ee : endV (step v .h) u = v := hc
  rw [ee] at L
  have ec : crs v (.h :: u) = crossOf v :: crs (step v .h) u := by
    show (if Gen.h = Gen.h then [crossOf v] else []) ++ _ = _
    rw [if_pos rfl]; rfl
  rw [ec, psum_turn]
  show 2 * (((crs (step v .h) u).length + 1 : Nat) : Int) +
    turnsSeq (!v.refl) ((crs (step v .h) u).map Prod.fst) (!v.refl) ≤ ((u.length + 1 : Nat) : Int)
  omega

/-- either no `hh` cyclically, or an `hh` to cancel, or the word is `h` -/
theorem hh_split : ∀ (u : List Gen) (a : Gen),
    noHH (a :: u ++ [Gen.h]) ∨ (∃ w1 w2, a :: u = w1 ++ Gen.h :: Gen.h :: w2) ∨
      (∃ u', u = u' ++ [Gen.h]) ∨ (a = Gen.h ∧ u = [])
  | [], a => by
    by_cases ha : a = .h
    · right; right; right; exact ⟨ha, rfl⟩
    · left; exact (show ¬(a = Gen.h ∧ Gen.h = Gen.h) ∧ True from ⟨fun h => ha h.1, trivial⟩)
  | b :: u, a => by
    by_cases hab : a = .h ∧ b = .h
    · right; left; exact ⟨[], u, by rw [hab.1, hab.2]; rfl⟩
    · rcases hh_split u b with h | ⟨w1, w2, h⟩ | ⟨u', h⟩ | ⟨h1, h2⟩
      · left; exact (show ¬(a = Gen.h ∧ b = Gen.h) ∧ noHH (b :: u ++ [Gen.h]) from ⟨hab, h⟩)
      · right; left; exact ⟨a :: w1, w2, by rw [h]; rfl⟩
      · right; right; left; exact ⟨b :: u', by rw [h]; rfl⟩
      · right; right; left; exact ⟨[], by rw [h1, h2]; rfl⟩

/-! ## a closed chain crossing rungs p and q crosses every rung between -/

theorem exists_rung : ∀ (C : List Cr) (k : Int), 1 ≤ cntD C k + cntU C k → ∃ c ∈ C, c.2 = k
  | [], k, h => by have h' : (1 : Int) ≤ 0 + 0 := h; omega
  | (d, r) :: C, k, h => by
    by_cases e : k = r
    · exact ⟨(d, r), List.Mem.head _, e.symm⟩
    · have e2 : cntD ((d, r) :: C) k + cntU ((d, r) :: C) k = cntD C k + cntU C k := by
        cases d
        · show (0 + cntD C k) + (ind (k = r) + cntU C k) = _; rw [ind_neg e]; omega
        · show (ind (k = r) + cntD C k) + (0 + cntU C k) = _; rw [ind_neg e]; omega
      obtain ⟨c, hc, hc2⟩ := exists_rung C k (by omega)
      exact ⟨c, List.Mem.tail _ hc, hc2⟩

theorem prefix_cross {a z k : Int} {P : List Cr} (Q : List Cr) (hP : ChainFrom a P z)
    (hk : (a < k ∧ k ≤ z) ∨ (z < k ∧ k ≤ a)) : 1 ≤ cntD (P ++ Q) k + cntU (P ++ Q) k := by
  have := cnt_net hP k
  have := ind_def (a < k ∧ k ≤ z); have := ind_def (z < k ∧ k ≤ a)
  rw [cntD_append, cntU_append]
  have := cntD_nonneg P k; have := cntU_nonneg P k
  have := cntD_nonneg Q k; have := cntU_nonneg Q k
  omega

theorem touch {a b z k : Int} {C : List Cr} {c : Cr} (h : ChainFrom a C b) (hc : c ∈ C)
    (hz : z = dep c ∨ z = land c) (hk : (a < k ∧ k ≤ z) ∨ (z < k ∧ k ≤ a)) :
    1 ≤ cntD C k + cntU C k := by
  obtain ⟨P, R, rfl⟩ := List.append_of_mem hc
  obtain ⟨m, hP, hR⟩ := chain_append.1 h
  have hd : dep c = m := (show dep c = m ∧ _ from hR).1
  rcases hz with rfl | rfl
  · rw [← hd] at hP; exact prefix_cross (c :: R) hP hk
  · have hP' : ChainFrom a (P ++ [c]) (land c) :=
      chain_append.2 ⟨m, hP, (show dep c = m ∧ land c = land c from ⟨hd, rfl⟩)⟩
    have := prefix_cross R hP' hk
    rw [List.append_assoc] at this; exact this

theorem all_rungs {a p q k : Int} {C : List Cr} (h : ChainFrom a C a)
    (hp : 1 ≤ cntD C p + cntU C p) (hq : 1 ≤ cntD C q + cntU C q) (hpk : p ≤ k) (hkq : k ≤ q) :
    1 ≤ cntD C k := by
  obtain ⟨c, hc, hc2⟩ := exists_rung C p hp
  obtain ⟨c', hc', hc2'⟩ := exists_rung C q hq
  have z1 : p - 1 = dep c ∨ p - 1 = land c := by
    rcases c with ⟨d, r⟩
    have e : r = p := hc2
    subst e
    cases d
    · left; rfl
    · right; rfl
  have z2 : q = dep c' ∨ q = land c' := by
    rcases c' with ⟨d, r⟩
    have e : r = q := hc2'
    subst e
    cases d
    · right; rfl
    · left; rfl
  have hcl := cnt_closed h k
  have : 1 ≤ cntD C k + cntU C k := by
    by_cases hak : a < k
    · exact touch h hc' z2 (Or.inl ⟨hak, hkq⟩)
    · exact touch h hc z1 (Or.inr ⟨by omega, by omega⟩)
  omega

end Dev
