import HTLL1

/-!
# HTLL16: the two-list word-problem algorithm for `F ≀ ℤ` (pure model) and its correctness

Cells are pairs `(mark, lamp)`.  `L` holds the cells strictly left of the lamplighter (top = position `pos - 1`),
`R` the cells from the lamplighter rightwards (top = position `pos`).  The cell at position `0` is the only marked one.
`wp w` runs the algorithm on a word `w` of generator labels and decides `(w.map gen).prod = 1`.
This file is the algorithm and its correctness proof only (no machine model, no time bound).
-/

namespace LL

section Pure

variable {F : Type*} [Group F] [DecidableEq F]

/-- one letter of the algorithm. -/
def stepWP (x : Bool × F) (s : List (Bool × F) × List (Bool × F)) :
    List (Bool × F) × List (Bool × F) :=
  if x.1 then
    ((((s.2.headD (false, 1)).1, (s.2.headD (false, 1)).2 * x.2)) :: s.1, s.2.tail)
  else
    (s.1.tail, (((s.1.headD (false, 1)).1, (s.1.headD (false, 1)).2 * x.2⁻¹)) :: s.2)

def runWP : List (Bool × F) → List (Bool × F) × List (Bool × F) → List (Bool × F) × List (Bool × F)
  | [], s => s
  | x :: w, s => runWP w (stepWP x s)

def cellsOne (l : List (Bool × F)) : Bool := l.all fun c => decide (c.2 = 1)

def acceptWP (s : List (Bool × F) × List (Bool × F)) : Bool :=
  (s.2.headD (false, 1)).1 && cellsOne s.2 && cellsOne s.1

def wp (w : List (Bool × F)) : Bool := acceptWP (runWP w ([], [(true, 1)]))

/-- the cell at offset `j` from the lamplighter. -/
def cellAt (s : List (Bool × F) × List (Bool × F)) (j : ℤ) : Bool × F :=
  if 0 ≤ j then s.2.getD j.toNat (false, 1) else s.1.getD (-j - 1).toNat (false, 1)

def Inv (s : List (Bool × F) × List (Bool × F)) (h : Wr F) : Prop :=
  ∀ i : ℤ, cellAt s (i - h.pos) = (decide (i = 0), h.lamp i)

lemma headD_eq_getD (l : List (Bool × F)) : l.headD (false, 1) = l.getD 0 (false, 1) := by
  cases l <;> simp

lemma getD_tail (l : List (Bool × F)) (n : ℕ) : l.tail.getD n (false, 1) = l.getD (n + 1) (false, 1) := by
  cases l <;> simp

lemma inv_init : Inv ([], [(true, 1)]) (1 : Wr F) := by
  intro i
  by_cases hi : i = 0
  · subst hi; simp [cellAt]
  · simp only [Wr.one_pos, sub_zero, Wr.one_lamp, hi, decide_false]
    by_cases h0 : 0 ≤ i
    · have : i.toNat ≠ 0 := by omega
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero this
      simp [cellAt, h0, hm]
    · simp [cellAt, h0]

lemma inv_fwd {s : List (Bool × F) × List (Bool × F)} {h : Wr F} (hs : Inv s h) (f : F) :
    Inv (stepWP (true, f) s) (h * up f) := by
  intro i
  have hl := congrFun (mul_up h f) i
  rw [mul_up_pos]
  simp only [stepWP, if_true]
  rw [hl]
  have h0 := hs h.pos
  simp only [sub_self] at h0
  have hc : s.2.headD (false, 1) = (decide (h.pos = 0), h.lamp h.pos) := by
    rw [← h0, headD_eq_getD]; simp [cellAt]
  by_cases hj : 0 ≤ i - (h.pos + 1)
  · have hne : i ≠ h.pos := by omega
    have := hs i
    simp only [cellAt, hj, if_true, hne, if_false] at this ⊢
    have e : (i - (h.pos + 1)).toNat + 1 = (i - h.pos).toNat := by omega
    have hp : 0 ≤ i - h.pos := by omega
    simp only [hp, if_true] at this
    rw [getD_tail, e]; exact this
  · by_cases he : i = h.pos
    · subst he
      simp only [cellAt, hj, if_false, if_true]
      have : (-(h.pos - (h.pos + 1)) - 1).toNat = 0 := by omega
      rw [this, List.getD_cons_zero, hc]
    · have hne : i - (h.pos + 1) ≠ -1 := by omega
      have := hs i
      have hp : ¬ 0 ≤ i - h.pos := by omega
      simp only [cellAt, hj, if_false, hp, he] at this ⊢
      have e : (-(i - (h.pos + 1)) - 1).toNat = (-(i - h.pos) - 1).toNat + 1 := by omega
      rw [e, List.getD_cons_succ]; exact this

lemma inv_bwd {s : List (Bool × F) × List (Bool × F)} {h : Wr F} (hs : Inv s h) (f : F) :
    Inv (stepWP (false, f) s) (h * (up f)⁻¹) := by
  intro i
  have hl := congrFun (mul_up_inv h f) i
  rw [mul_up_inv_pos]
  simp only [stepWP, Bool.false_eq_true, if_false]
  rw [hl]
  have h0 := hs (h.pos - 1)
  simp only [sub_sub_cancel_left] at h0
  have hc : s.1.headD (false, 1) = (decide (h.pos - 1 = 0), h.lamp (h.pos - 1)) := by
    rw [← h0, headD_eq_getD]
    have : ¬ (0 ≤ -1 : Prop) := by omega
    simp [cellAt]
  by_cases hj : 0 < i - (h.pos - 1)
  · have hne : i ≠ h.pos - 1 := by omega
    have := hs i
    have hp : 0 ≤ i - h.pos := by omega
    simp only [cellAt, hp, if_true, hne, if_false] at this
    have hj' : 0 ≤ i - (h.pos - 1) := by omega
    simp only [cellAt, hj', if_true, hne, if_false]
    have e : (i - (h.pos - 1)).toNat = (i - h.pos).toNat + 1 := by omega
    rw [e, List.getD_cons_succ]; exact this
  · by_cases he : i = h.pos - 1
    · subst he
      simp only [cellAt, sub_self, Int.toNat_zero, le_refl, if_true, List.getD_cons_zero]
      rw [hc]
    · have := hs i
      have hp : ¬ 0 ≤ i - h.pos := by omega
      have hj' : ¬ 0 ≤ i - (h.pos - 1) := by omega
      simp only [cellAt, hp, if_false, he] at this
      simp only [cellAt, hj', if_false, he]
      have e : (-(i - (h.pos - 1)) - 1).toNat + 1 = (-(i - h.pos) - 1).toNat := by omega
      rw [getD_tail, e]; exact this

lemma foldl_gen (w : List (Bool × F)) (h : Wr F) :
    h * (w.map gen).prod = w.foldl (fun h x => h * gen x) h := by
  induction w generalizing h with
  | nil => simp
  | cons x w ih => simp [List.foldl, ← ih, mul_assoc]

lemma inv_run (w : List (Bool × F)) :
    ∀ (s : List (Bool × F) × List (Bool × F)) (h : Wr F), Inv s h →
      Inv (runWP w s) (w.foldl (fun h x => h * gen x) h) := by
  induction w with
  | nil => intro s h hs; exact hs
  | cons x w ih =>
    intro s h hs
    obtain ⟨b, f⟩ := x
    cases b
    · exact ih _ _ (by simpa [gen] using inv_bwd hs f)
    · exact ih _ _ (by simpa [gen] using inv_fwd hs f)

lemma cellsOne_iff (l : List (Bool × F)) : cellsOne l = true ↔ ∀ c ∈ l, c.2 = 1 := by
  simp [cellsOne]

lemma getD_lt (l : List (Bool × F)) (n : ℕ) (hn : n < l.length) :
    l.getD n (false, 1) = l[n] := by
  simp [List.getD_eq_getElem?_getD, hn]

lemma getD_ge (l : List (Bool × F)) (n : ℕ) (hn : l.length ≤ n) :
    l.getD n (false, 1) = (false, 1) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hn]

lemma getD_one {l : List (Bool × F)} (hl : ∀ c ∈ l, c.2 = 1) (n : ℕ) :
    (l.getD n (false, 1)).2 = 1 := by
  by_cases hn : n < l.length
  · rw [getD_lt _ _ hn]; exact hl _ (List.getElem_mem hn)
  · rw [getD_ge _ _ (by omega)]

lemma accept_iff {s : List (Bool × F) × List (Bool × F)} {h : Wr F} (hs : Inv s h) :
    acceptWP s = true ↔ h = 1 := by
  have key : h = 1 ↔ h.pos = 0 ∧ ∀ i, h.lamp i = 1 := by
    constructor
    · rintro rfl; simp
    · rintro ⟨h1, h2⟩; ext i <;> simp [h1, h2]
  rw [key]
  simp only [acceptWP, Bool.and_eq_true, cellsOne_iff]
  constructor
  · rintro ⟨⟨hm, hR⟩, hL⟩
    have h0 := hs h.pos
    simp only [sub_self] at h0
    have hc : (s.2.headD (false, 1)) = (decide (h.pos = 0), h.lamp h.pos) := by
      rw [← h0, headD_eq_getD]; simp [cellAt]
    rw [hc] at hm
    refine ⟨by simpa using hm, fun i => ?_⟩
    have this : (cellAt s (i - h.pos)).2 = h.lamp i := congrArg Prod.snd (hs i)
    rw [← this]
    unfold cellAt
    split_ifs
    · exact getD_one hR _
    · exact getD_one hL _
  · rintro ⟨hp, hl⟩
    have hs' : ∀ i, cellAt s i = (decide (i = 0), 1) := by
      intro i
      have := hs i
      simpa [hp, hl] using this
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have := hs' 0
      rw [headD_eq_getD]; simpa [cellAt] using congrArg Prod.fst this
    · intro c hc
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
      have := hs' k
      simp only [cellAt, Int.natCast_nonneg, if_true, Int.toNat_natCast] at this
      rw [getD_lt _ _ hk] at this
      simpa using congrArg Prod.snd this
    · intro c hc
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
      have := hs' (-(k : ℤ) - 1)
      have hn : ¬ (0 ≤ -(k : ℤ) - 1) := by omega
      simp only [cellAt, hn, if_false] at this
      have e : (-(-(k : ℤ) - 1) - 1).toNat = k := by omega
      rw [e, getD_lt _ _ hk] at this
      simpa using congrArg Prod.snd this

/-- correctness of the two-list algorithm. -/
theorem wp_correct (w : List (Bool × F)) : wp w = true ↔ (w.map gen).prod = 1 := by
  have h1 := inv_run w _ _ (inv_init (F := F))
  have h2 := accept_iff h1
  have h3 := foldl_gen w 1
  rw [one_mul] at h3
  unfold wp
  exact h2.trans (by rw [h3])

end Pure

end LL
