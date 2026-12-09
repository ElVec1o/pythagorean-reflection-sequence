/-
DevSweep.lean  --  Mathlib-free (Lean core v4.13.0).  Imports DevWalk.

The sweeps of the construction in the proof of thm:length(c) (deviation_depth.tex).
Vertices: `⟨ε, k, false⟩` is the rotation εt^k, `⟨ε, k, true⟩` the reflection εt^kσ (ε = −1 iff
the flag is `true`).  Signs s ∈ {±1} are Bool flags (`true` = −1), `sgnI` their value.

* `upW su k n` crosses rungs k, k+1, ..., k+n upward, starting at −s↑_k t^{k−1}σ, with one letter
  between consecutive crossings (`conn`).
* `downW sd k n` crosses rungs k, k−1, ..., k−n downward, starting at s↓_k t^k.
* `sweep su sd l n` = upW, then xy, then downW, then xy (the sweep of [l, l+n]).

`sweep_spec`: if s↑ and s↓ agree at both ends, the sweep is a closed walk from −s↑_l t^{l−1}σ of
length 4(n+1)+2 that collects Σ_{l≤k≤l+n} (s↑_k + s↓_k) t^k, passes through every −s↑_k t^{k−1}σ,
and passes through 1 if 0 ∈ [l, l+n] and (s↑_0 = −1 or s↓_0 = +1).

`insert_walk`: a closed walk can be inserted into a walk at any vertex the walk passes through.
-/
import DevWalk

namespace Dev

/-! ## vertices visited -/

def path (v : LEl) : List Gen → List LEl
  | [] => [v]
  | s :: w => v :: path (step v s) w

theorem mem_path_start (v : LEl) (w : List Gen) : v ∈ path v w := by
  cases w <;> exact List.Mem.head _

theorem mem_path_append_left {z : LEl} : ∀ {v : LEl} {u : List Gen} (w : List Gen),
    z ∈ path v u → z ∈ path v (u ++ w)
  | v, [], w, h => by
    have : z = v := by cases h with | head => rfl | tail _ h' => cases h'
    rw [this]; exact mem_path_start v w
  | v, s :: u, w, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_path_append_left w h')

theorem mem_path_append_right {z : LEl} : ∀ {v : LEl} (u : List Gen) {w : List Gen},
    z ∈ path (endV v u) w → z ∈ path v (u ++ w)
  | _, [], _, h => h
  | v, s :: u, _, h => List.Mem.tail _ (mem_path_append_right (v := step v s) u h)

theorem mem_path_append_inv {z : LEl} : ∀ {v : LEl} (u : List Gen) {w : List Gen},
    z ∈ path v (u ++ w) → z ∈ path v u ∨ z ∈ path (endV v u) w
  | _, [], _, h => Or.inr h
  | v, s :: u, w, h => by
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ h' =>
      rcases mem_path_append_inv (v := step v s) u h' with h1 | h1
      · exact Or.inl (List.Mem.tail _ h1)
      · exact Or.inr h1

theorem mem_path_split {z : LEl} : ∀ {v : LEl} {w : List Gen},
    z ∈ path v w → ∃ w1 w2, w = w1 ++ w2 ∧ endV v w1 = z
  | v, [], h => by
    have : z = v := by cases h with | head => rfl | tail _ h' => cases h'
    exact ⟨[], [], rfl, this.symm⟩
  | v, s :: w, h => by
    cases h with
    | head => exact ⟨[], s :: w, rfl, rfl⟩
    | tail _ h' =>
      obtain ⟨w1, w2, e, e2⟩ := mem_path_split (v := step v s) h'
      exact ⟨s :: w1, w2, by rw [e]; rfl, e2⟩

/-- inserting a closed walk `S` (from `z`) into `W` at a visit of `z` -/
theorem insert_walk {v z : LEl} {W S : List Gen} (hz : z ∈ path v W) (hS : endV z S = z) :
    ∃ W', endV v W' = endV v W ∧ (∀ j, charge v W' j = charge v W j + charge z S j) ∧
      W'.length = W.length + S.length ∧ (∀ y, y ∈ path v W → y ∈ path v W') ∧
      (∀ y, y ∈ path z S → y ∈ path v W') := by
  obtain ⟨w1, w2, rfl, hw1⟩ := mem_path_split hz
  refine ⟨w1 ++ (S ++ w2), ?_, ?_, ?_, ?_, ?_⟩
  · rw [endV_append, endV_append, endV_append, hw1, hS]
  · intro j
    rw [charge_append, charge_append, charge_append, hw1, hS]; omega
  · simp only [List.length_append]; omega
  · intro y hy
    rcases mem_path_append_inv w1 hy with h1 | h1
    · exact mem_path_append_left _ h1
    · apply mem_path_append_right w1
      rw [hw1] at h1 ⊢
      apply mem_path_append_right S
      rw [hS]; exact h1
  · intro y hy
    apply mem_path_append_right w1
    rw [hw1]; exact mem_path_append_left _ hy

/-! ## single steps -/

theorem st_ref_h (a : Bool) (c : Int) : step ⟨a, c, true⟩ .h = ⟨a, c + 1, false⟩ := by
  cases a <;> simp [step, gen, LEl.mul]

theorem st_rot_h (a : Bool) (c : Int) : step ⟨a, c, false⟩ .h = ⟨a, c - 1, true⟩ := by
  cases a <;> simp [step, gen, LEl.mul] <;> omega

theorem st_x (a : Bool) (c : Int) (r : Bool) : step ⟨a, c, r⟩ .x = ⟨a, c, !r⟩ := by
  cases a <;> cases r <;> simp [step, gen, LEl.mul]

theorem st_y (a : Bool) (c : Int) (r : Bool) : step ⟨a, c, r⟩ .y = ⟨!a, c, !r⟩ := by
  cases a <;> cases r <;> simp [step, gen, LEl.mul]

/-- the letter x or y leading from flag a to flag b -/
def conn (a b : Bool) : Gen := if a = b then .x else .y

theorem conn_ne_h (a b : Bool) : conn a b ≠ .h := by
  unfold conn; split <;> decide

theorem st_conn (a b : Bool) (c : Int) (r : Bool) : step ⟨a, c, r⟩ (conn a b) = ⟨b, c, !r⟩ := by
  cases a <;> cases b <;> cases r <;> simp [conn, step, gen, LEl.mul]

theorem st_conn' (a b : Bool) (c : Int) (r : Bool) :
    step ⟨!a, c, r⟩ (conn a b) = ⟨!b, c, !r⟩ := by
  cases a <;> cases b <;> cases r <;> simp [conn, step, gen, LEl.mul]

theorem st_conn_ref (a b : Bool) (c : Int) : step ⟨a, c, true⟩ (conn a b) = ⟨b, c, false⟩ :=
  st_conn a b c true

theorem st_conn_rot (a b : Bool) (c : Int) : step ⟨!a, c, false⟩ (conn a b) = ⟨!b, c, true⟩ :=
  st_conn' a b c false

def sgnI (f : Bool) : Int := if f then -1 else 1

theorem gam_ref (a : Bool) (c j : Int) :
    gam ⟨a, c, true⟩ j = if j = c + 1 then (if a then 1 else -1) else 0 := rfl

theorem gam_rot (a : Bool) (c j : Int) :
    gam ⟨a, c, false⟩ j = if j = c then (if a then -1 else 1) else 0 := rfl

theorem charge_xy (v : LEl) (j : Int) : charge v [Gen.x, Gen.y] j = 0 := by
  rw [charge_cons, charge_cons, if_neg (by decide), if_neg (by decide)]; rfl

/-! ## the upward part -/

def upW (su : Int → Bool) (k : Int) : Nat → List Gen
  | 0 => [.h]
  | n + 1 => .h :: conn (su k) (su (k + 1)) :: upW su (k + 1) n

theorem upW_length (su : Int → Bool) : ∀ (n : Nat) (k : Int), (upW su k n).length = 2 * n + 1
  | 0, _ => rfl
  | n + 1, k => by
    show (upW su (k + 1) n).length + 1 + 1 = _
    rw [upW_length su n (k + 1)]; omega

theorem endV_upW (su : Int → Bool) : ∀ (n : Nat) (k c : Int), c + 1 = k →
    endV ⟨!su k, c, true⟩ (upW su k n) = ⟨!su (k + n), k + n, false⟩
  | 0, k, c, hk => by
    subst hk
    show step ⟨!su (c + 1), c, true⟩ .h = _
    rw [st_ref_h]; simp
  | n + 1, k, c, hk => by
    subst hk
    show endV (step (step ⟨!su (c + 1), c, true⟩ .h) (conn (su (c + 1)) (su (c + 1 + 1))))
      (upW su (c + 1 + 1) n) = _
    rw [st_ref_h, st_conn_rot, endV_upW su n (c + 1 + 1) (c + 1) rfl]
    have e : c + 1 + 1 + (n : Int) = c + 1 + ((n + 1 : Nat) : Int) := by omega
    rw [e]

theorem charge_upW (su : Int → Bool) : ∀ (n : Nat) (k c : Int), c + 1 = k → ∀ j,
    charge ⟨!su k, c, true⟩ (upW su k n) j = if k ≤ j ∧ j ≤ k + n then sgnI (su j) else 0
  | 0, k, c, hk, j => by
    subst hk
    show (if Gen.h = Gen.h then gam ⟨!su (c + 1), c, true⟩ j else 0) + 0 = _
    rw [if_pos rfl, gam_ref]
    by_cases hj : j = c + 1
    · rw [if_pos hj, if_pos (show c + 1 ≤ j ∧ j ≤ c + 1 + ((0 : Nat) : Int) by omega), hj]
      cases su (c + 1) <;> decide
    · rw [if_neg hj, if_neg (show ¬(c + 1 ≤ j ∧ j ≤ c + 1 + ((0 : Nat) : Int)) by omega)]; rfl
  | n + 1, k, c, hk, j => by
    subst hk
    rw [show upW su (c + 1) (n + 1) = .h :: conn (su (c + 1)) (su (c + 1 + 1)) ::
      upW su (c + 1 + 1) n from rfl, charge_cons, charge_cons, if_pos rfl,
      if_neg (conn_ne_h _ _), st_ref_h, st_conn_rot, charge_upW su n (c + 1 + 1) (c + 1) rfl, gam_ref]
    by_cases hj : j = c + 1
    · rw [if_pos hj, if_neg (show ¬(c + 1 + 1 ≤ j ∧ j ≤ c + 1 + 1 + (n : Int)) by omega),
        if_pos (show c + 1 ≤ j ∧ j ≤ c + 1 + ((n + 1 : Nat) : Int) by omega), hj]
      cases su (c + 1) <;> decide
    · rw [if_neg hj]
      by_cases hj2 : c + 1 + 1 ≤ j ∧ j ≤ c + 1 + 1 + (n : Int)
      · rw [if_pos hj2, if_pos (show c + 1 ≤ j ∧ j ≤ c + 1 + ((n + 1 : Nat) : Int) by omega)]; omega
      · rw [if_neg hj2, if_neg (show ¬(c + 1 ≤ j ∧ j ≤ c + 1 + ((n + 1 : Nat) : Int)) by omega)]; rfl

theorem mem_upW_ref (su : Int → Bool) : ∀ (n : Nat) (k c : Int), c + 1 = k → ∀ i, k ≤ i →
    i ≤ k + n → (⟨!su i, i - 1, true⟩ : LEl) ∈ path ⟨!su k, c, true⟩ (upW su k n)
  | 0, k, c, hk, i, h1, h2 => by
    have e : i = k := by omega
    subst e; subst hk
    rw [show c + 1 - 1 = c by omega]; exact List.Mem.head _
  | n + 1, k, c, hk, i, h1, h2 => by
    subst hk
    by_cases e : i = c + 1
    · subst e; rw [show c + 1 - 1 = c by omega]; exact List.Mem.head _
    · show _ ∈ (⟨!su (c + 1), c, true⟩ : LEl) :: path (step ⟨!su (c + 1), c, true⟩ .h)
        (conn (su (c + 1)) (su (c + 1 + 1)) :: upW su (c + 1 + 1) n)
      apply List.Mem.tail
      rw [st_ref_h]
      apply List.Mem.tail
      rw [st_conn_rot]
      exact mem_upW_ref su n (c + 1 + 1) (c + 1) rfl i (by omega) (by omega)

theorem mem_upW_rot (su : Int → Bool) : ∀ (n : Nat) (k c : Int), c + 1 = k → ∀ i, k ≤ i →
    i ≤ k + n → (⟨!su i, i, false⟩ : LEl) ∈ path ⟨!su k, c, true⟩ (upW su k n)
  | 0, k, c, hk, i, h1, h2 => by
    have e : i = k := by omega
    subst e; subst hk
    show _ ∈ (⟨!su (c + 1), c, true⟩ : LEl) :: path (step ⟨!su (c + 1), c, true⟩ .h) []
    rw [st_ref_h]; exact List.Mem.tail _ (List.Mem.head _)
  | n + 1, k, c, hk, i, h1, h2 => by
    subst hk
    show _ ∈ (⟨!su (c + 1), c, true⟩ : LEl) :: path (step ⟨!su (c + 1), c, true⟩ .h)
        (conn (su (c + 1)) (su (c + 1 + 1)) :: upW su (c + 1 + 1) n)
    apply List.Mem.tail
    rw [st_ref_h]
    by_cases e : i = c + 1
    · subst e; exact List.Mem.head _
    · apply List.Mem.tail
      rw [st_conn_rot]
      exact mem_upW_rot su n (c + 1 + 1) (c + 1) rfl i (by omega) (by omega)

/-! ## the downward part -/

def downW (sd : Int → Bool) (k : Int) : Nat → List Gen
  | 0 => [.h]
  | n + 1 => .h :: conn (sd k) (sd (k - 1)) :: downW sd (k - 1) n

theorem downW_length (sd : Int → Bool) : ∀ (n : Nat) (k : Int), (downW sd k n).length = 2 * n + 1
  | 0, _ => rfl
  | n + 1, k => by
    show (downW sd (k - 1) n).length + 1 + 1 = _
    rw [downW_length sd n (k - 1)]; omega

theorem endV_downW (sd : Int → Bool) : ∀ (n : Nat) (k : Int),
    endV ⟨sd k, k, false⟩ (downW sd k n) = ⟨sd (k - n), k - n - 1, true⟩
  | 0, k => by
    show step ⟨sd k, k, false⟩ .h = _
    rw [st_rot_h]; simp
  | n + 1, k => by
    show endV (step (step ⟨sd k, k, false⟩ .h) (conn (sd k) (sd (k - 1)))) (downW sd (k - 1) n) = _
    rw [st_rot_h, st_conn_ref, endV_downW sd n (k - 1)]
    have e : k - 1 - (n : Int) = k - ((n + 1 : Nat) : Int) := by omega
    rw [e]

theorem charge_downW (sd : Int → Bool) : ∀ (n : Nat) (k : Int) (j : Int),
    charge ⟨sd k, k, false⟩ (downW sd k n) j = if k - n ≤ j ∧ j ≤ k then sgnI (sd j) else 0
  | 0, k, j => by
    show (if Gen.h = Gen.h then gam ⟨sd k, k, false⟩ j else 0) + 0 = _
    rw [if_pos rfl, gam_rot]
    by_cases hj : j = k
    · rw [if_pos hj, if_pos (show k - ((0 : Nat) : Int) ≤ j ∧ j ≤ k by omega), hj]
      cases sd k <;> decide
    · rw [if_neg hj, if_neg (show ¬(k - ((0 : Nat) : Int) ≤ j ∧ j ≤ k) by omega)]; rfl
  | n + 1, k, j => by
    rw [show downW sd k (n + 1) = .h :: conn (sd k) (sd (k - 1)) :: downW sd (k - 1) n from rfl,
      charge_cons, charge_cons, if_pos rfl, if_neg (conn_ne_h _ _), st_rot_h, st_conn_ref,
      charge_downW sd n (k - 1), gam_rot]
    by_cases hj : j = k
    · rw [if_pos hj, if_neg (show ¬(k - 1 - (n : Int) ≤ j ∧ j ≤ k - 1) by omega),
        if_pos (show k - ((n + 1 : Nat) : Int) ≤ j ∧ j ≤ k by omega), hj]
      cases sd k <;> decide
    · rw [if_neg hj]
      by_cases hj2 : k - 1 - (n : Int) ≤ j ∧ j ≤ k - 1
      · rw [if_pos hj2, if_pos (show k - ((n + 1 : Nat) : Int) ≤ j ∧ j ≤ k by omega)]; omega
      · rw [if_neg hj2, if_neg (show ¬(k - ((n + 1 : Nat) : Int) ≤ j ∧ j ≤ k) by omega)]; rfl

theorem mem_downW_rot (sd : Int → Bool) : ∀ (n : Nat) (k i : Int), k - n ≤ i → i ≤ k →
    (⟨sd i, i, false⟩ : LEl) ∈ path ⟨sd k, k, false⟩ (downW sd k n)
  | 0, k, i, h1, h2 => by
    have e : i = k := by omega
    subst e; exact List.Mem.head _
  | n + 1, k, i, h1, h2 => by
    by_cases e : i = k
    · subst e; exact List.Mem.head _
    · show _ ∈ (⟨sd k, k, false⟩ : LEl) :: path (step ⟨sd k, k, false⟩ .h)
        (conn (sd k) (sd (k - 1)) :: downW sd (k - 1) n)
      apply List.Mem.tail
      rw [st_rot_h]
      apply List.Mem.tail
      rw [st_conn_ref]
      exact mem_downW_rot sd n (k - 1) i (by omega) (by omega)

/-! ## the sweep -/

def sweep (su sd : Int → Bool) (l : Int) (n : Nat) : List Gen :=
  upW su l n ++ ([Gen.x, Gen.y] ++ (downW sd (l + n) n ++ [Gen.x, Gen.y]))

theorem sweep_spec (su sd : Int → Bool) (l : Int) (n : Nat) (h1 : su l = sd l)
    (h2 : su (l + n) = sd (l + n)) :
    endV ⟨!su l, l - 1, true⟩ (sweep su sd l n) = ⟨!su l, l - 1, true⟩ ∧
    (∀ j, charge ⟨!su l, l - 1, true⟩ (sweep su sd l n) j =
      if l ≤ j ∧ j ≤ l + n then sgnI (su j) + sgnI (sd j) else 0) ∧
    ((sweep su sd l n).length : Int) = 4 * n + 6 ∧
    (∀ i, l ≤ i → i ≤ l + n → (⟨!su i, i - 1, true⟩ : LEl) ∈ path ⟨!su l, l - 1, true⟩ (sweep su sd l n)) ∧
    (l ≤ 0 → 0 ≤ l + n → (su 0 = true ∨ sd 0 = false) →
      LEl.one ∈ path ⟨!su l, l - 1, true⟩ (sweep su sd l n)) := by
  have hl : l - 1 + 1 = l := by omega
  have e1 := endV_upW su n l (l - 1) hl
  have exy : endV ⟨!su (l + n), l + n, false⟩ [Gen.x, Gen.y] = ⟨sd (l + n), l + n, false⟩ := by
    show step (step _ .x) .y = _
    rw [st_x, st_y, Bool.not_not, h2]; rfl
  have e3 := endV_downW sd n (l + n)
  have e4 : l + n - (n : Int) = l := by omega
  rw [e4] at e3
  have exy2 : endV ⟨sd l, l - 1, true⟩ [Gen.x, Gen.y] = ⟨!su l, l - 1, true⟩ := by
    show step (step _ .x) .y = _
    rw [st_x, st_y, h1]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold sweep
    rw [endV_append, e1, endV_append, exy, endV_append, e3, exy2]
  · intro j
    unfold sweep
    rw [charge_append, e1, charge_append, exy, charge_append, e3, charge_xy, charge_xy,
      charge_upW su n l (l - 1) hl, charge_downW, e4]
    by_cases hj : l ≤ j ∧ j ≤ l + n
    · rw [if_pos hj, if_pos hj, if_pos hj]; omega
    · rw [if_neg hj, if_neg hj, if_neg hj]; rfl
  · unfold sweep
    simp only [List.length_append, upW_length, downW_length, List.length_cons, List.length_nil]
    omega
  · intro i hi1 hi2
    unfold sweep
    exact mem_path_append_left _ (mem_upW_ref su n l (l - 1) hl i hi1 hi2)
  · intro hl0 hn0 hs
    unfold sweep
    rcases hs with hs | hs
    · have := mem_upW_rot su n l (l - 1) hl 0 hl0 hn0
      rw [hs] at this
      exact mem_path_append_left _ this
    · have := mem_downW_rot sd n (l + n) 0 (by omega) hn0
      rw [hs] at this
      apply mem_path_append_right
      rw [e1]
      apply mem_path_append_right
      rw [exy]
      exact mem_path_append_left _ this

end Dev
