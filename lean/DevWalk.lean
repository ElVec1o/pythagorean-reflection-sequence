/-
DevWalk.lean  --  Mathlib-free (Lean core v4.13.0).  Imports DevGroup.

The ladder of deviation_depth.tex: the cells C_k = {±t^k, ±t^kσ} (the cell of a vertex is its
field `k`), and the crossings of rungs.  A letter h at a rotation εt^k crosses rung k downward
(cell k → k−1); at a reflection εt^kσ it crosses rung k+1 upward (cell k → k+1); x and y stay
in the cell and swap rotations and reflections.  A crossing is recorded as (down?, rung)
(`crossOf`, `crs`).

Proved: the crossing list is a chain of cells (`crs_chain`); in a closed walk every rung is
crossed as often upward as downward (`cnt_closed`); |A_k| ≤ m_k and A_k ≡ m_k mod 2, with m_k
the number of crossings of rung k (`charge_bound`), eq. (charge) of the draft; rotations of
closed walks and deletions of `gg` preserve the collected A (`rotate_closed`, `cancel_pair`).
-/
import DevGroup

namespace Dev

/-! ## indicator -/

def ind (p : Prop) [Decidable p] : Int := if p then 1 else 0

theorem ind_def (p : Prop) [Decidable p] : (p ∧ ind p = 1) ∨ (¬ p ∧ ind p = 0) := by
  unfold ind; by_cases h : p
  · left; simp [h]
  · right; simp [h]

theorem ind_nonneg (p : Prop) [Decidable p] : 0 ≤ ind p := by
  unfold ind; split <;> decide

theorem ind_pos {p : Prop} [Decidable p] (h : p) : ind p = 1 := by unfold ind; rw [if_pos h]
theorem ind_neg {p : Prop} [Decidable p] (h : ¬ p) : ind p = 0 := by unfold ind; rw [if_neg h]

/-! ## steps -/

theorem step_refl (v : LEl) (s : Gen) : (step v s).refl = !v.refl := by
  rcases v with ⟨n, k, r⟩; cases s <;> cases r <;> rfl

theorem step_k_xy (v : LEl) (s : Gen) (hs : s ≠ .h) : (step v s).k = v.k := by
  rcases v with ⟨n, k, r⟩
  cases s
  · cases r <;> simp [step, gen, LEl.mul]
  · cases r <;> simp [step, gen, LEl.mul]
  · exact absurd rfl hs


theorem step_step (v : LEl) (s : Gen) : step (step v s) s = v := by
  rcases v with ⟨n, k, r⟩
  cases s <;> cases n <;> cases r <;> simp [step, gen, LEl.mul] <;> omega

theorem endV_append (v : LEl) (u w : List Gen) : endV v (u ++ w) = endV (endV v u) w := by
  induction u generalizing v with
  | nil => rfl
  | cons s u ih => exact ih _

theorem charge_append (v : LEl) (u w : List Gen) (j : Int) :
    charge v (u ++ w) j = charge v u j + charge (endV v u) w j := by
  induction u generalizing v with
  | nil => simp [charge, endV]
  | cons s u ih =>
    rw [List.cons_append, charge_cons, charge_cons, ih]
    show _ = _ + _ + charge (endV (step v s) u) w j; omega

/-- a walk visiting `g` twice in a row collects nothing there -/
theorem charge_pair (v : LEl) (s : Gen) (j : Int) : charge v [s, s] j = 0 := by
  simp only [charge_cons, charge]
  cases s
  · simp
  · simp
  · simp only [if_pos rfl]
    rcases v with ⟨n, k, r⟩
    cases n <;> cases r <;> simp [gam, step, gen, LEl.mul] <;>
      (by_cases h1 : j = k <;> by_cases h2 : j = k + 1 <;> by_cases h3 : j = k - 1 <;>
        simp [h1, h2, h3] <;> omega)

/-- deleting `ss` keeps the end vertex and the collected A -/
theorem cancel_pair (v : LEl) (w1 w2 : List Gen) (s : Gen) :
    endV v (w1 ++ s :: s :: w2) = endV v (w1 ++ w2) ∧
    ∀ j, charge v (w1 ++ s :: s :: w2) j = charge v (w1 ++ w2) j := by
  have e : endV (endV v w1) [s, s] = endV v w1 := step_step _ _
  refine ⟨?_, fun j => ?_⟩
  · rw [endV_append, endV_append, show s :: s :: w2 = [s, s] ++ w2 from rfl, endV_append, e]
  · rw [charge_append, charge_append, show s :: s :: w2 = [s, s] ++ w2 from rfl, charge_append,
      charge_pair, e]; omega

/-- rotating a closed walk -/
theorem rotate_closed (v : LEl) (u w : List Gen) (hc : endV v (u ++ w) = v) :
    endV (endV v u) (w ++ u) = endV v u ∧
    ∀ j, charge (endV v u) (w ++ u) j = charge v (u ++ w) j := by
  rw [endV_append] at hc
  refine ⟨by rw [endV_append, hc], fun j => ?_⟩
  rw [charge_append, charge_append, hc]; omega

/-! ## crossings -/

abbrev Cr := Bool × Int

/-- the cell a crossing leaves (`c.1` = downward, `c.2` = rung) -/
def dep (c : Cr) : Int := bif c.1 then c.2 else c.2 - 1
/-- the cell a crossing enters -/
def land (c : Cr) : Int := bif c.1 then c.2 - 1 else c.2

/-- the rung crossed by a letter h at vertex v -/
def rung (v : LEl) : Int := bif v.refl then v.k + 1 else v.k

/-- the crossing made by a letter h at vertex v -/
def crossOf (v : LEl) : Cr := (!v.refl, rung v)

theorem step_k_h (v : LEl) : (step v .h).k = land (crossOf v) := by
  rcases v with ⟨n, k, r⟩; cases r <;> simp [step, gen, LEl.mul, land, crossOf, rung] <;> omega

theorem dep_cross (v : LEl) : dep (crossOf v) = v.k := by
  rcases v with ⟨n, k, r⟩; cases r <;> simp [dep, crossOf, rung]

def crs (v : LEl) : List Gen → List Cr
  | [] => []
  | s :: w => (if s = .h then [crossOf v] else []) ++ crs (step v s) w

/-- number of downward crossings of rung k -/
def cntD : List Cr → Int → Int
  | [], _ => 0
  | c :: C, k => (bif c.1 then ind (k = c.2) else 0) + cntD C k

/-- number of upward crossings of rung k -/
def cntU : List Cr → Int → Int
  | [], _ => 0
  | c :: C, k => (bif c.1 then 0 else ind (k = c.2)) + cntU C k

theorem cntD_append (C D : List Cr) (k : Int) : cntD (C ++ D) k = cntD C k + cntD D k := by
  induction C with
  | nil => show cntD D k = 0 + cntD D k; omega
  | cons c C ih => show _ + cntD (C ++ D) k = _ + cntD C k + cntD D k; rw [ih]; omega

theorem cntU_append (C D : List Cr) (k : Int) : cntU (C ++ D) k = cntU C k + cntU D k := by
  induction C with
  | nil => show cntU D k = 0 + cntU D k; omega
  | cons c C ih => show _ + cntU (C ++ D) k = _ + cntU C k + cntU D k; rw [ih]; omega

theorem cntD_nonneg (C : List Cr) (k : Int) : 0 ≤ cntD C k := by
  induction C with
  | nil => show (0:Int) ≤ 0; decide
  | cons c C ih =>
    rcases c with ⟨d, r⟩
    cases d
    · show 0 ≤ 0 + cntD C k; omega
    · show 0 ≤ ind (k = r) + cntD C k; have := ind_nonneg (k = r); omega

theorem cntU_nonneg (C : List Cr) (k : Int) : 0 ≤ cntU C k := by
  induction C with
  | nil => show (0:Int) ≤ 0; decide
  | cons c C ih =>
    rcases c with ⟨d, r⟩
    cases d
    · show 0 ≤ ind (k = r) + cntU C k; have := ind_nonneg (k = r); omega
    · show 0 ≤ 0 + cntU C k; omega

theorem cntD_pos {C : List Cr} {k : Int} (h : 1 ≤ cntD C k) : (true, k) ∈ C := by
  induction C with
  | nil => have h' : (1:Int) ≤ 0 := h; omega
  | cons c C ih =>
    rcases c with ⟨d, r⟩
    cases d
    · have h' : 1 ≤ 0 + cntD C k := h
      exact List.Mem.tail _ (ih (by omega))
    · by_cases e : k = r
      · rw [e]; exact List.Mem.head _
      · have h' : 1 ≤ ind (k = r) + cntD C k := h
        rw [ind_neg e] at h'
        exact List.Mem.tail _ (ih (by omega))

theorem cntD_of_mem {C : List Cr} {k : Int} (h : (true, k) ∈ C) : 1 ≤ cntD C k := by
  induction C with
  | nil => cases h
  | cons c C ih =>
    cases h with
    | head =>
      show 1 ≤ ind (k = k) + cntD C k
      rw [ind_pos rfl]; have := cntD_nonneg C k; omega
    | tail _ h' =>
      have := ih h'
      rcases c with ⟨d, r⟩
      cases d
      · show 1 ≤ 0 + cntD C k; omega
      · show 1 ≤ ind (k = r) + cntD C k; have := ind_nonneg (k = r); omega

theorem crs_append (v : LEl) (u w : List Gen) : crs v (u ++ w) = crs v u ++ crs (endV v u) w := by
  induction u generalizing v with
  | nil => rfl
  | cons s u ih =>
    show (if s = .h then [crossOf v] else []) ++ crs (step v s) (u ++ w) =
      ((if s = .h then [crossOf v] else []) ++ crs (step v s) u) ++ crs (endV (step v s) u) w
    rw [ih, List.append_assoc]

/-! ## chains -/

/-- a chain of crossings from cell a to cell b -/
def ChainFrom : Int → List Cr → Int → Prop
  | a, [], b => a = b
  | a, c :: C, b => dep c = a ∧ ChainFrom (land c) C b

theorem crs_chain (v : LEl) (w : List Gen) : ChainFrom v.k (crs v w) (endV v w).k := by
  induction w generalizing v with
  | nil => rfl
  | cons s w ih =>
    by_cases hs : s = .h
    · subst hs
      show ChainFrom v.k ([crossOf v] ++ crs (step v .h) w) (endV (step v .h) w).k
      refine ⟨dep_cross v, ?_⟩
      rw [← step_k_h]; exact ih _
    · show ChainFrom v.k ((if s = .h then [crossOf v] else []) ++ crs (step v s) w) _
      rw [if_neg hs, List.nil_append, ← step_k_xy v s hs]
      exact ih _

theorem chain_append {a b : Int} {C D : List Cr} :
    ChainFrom a (C ++ D) b ↔ ∃ c, ChainFrom a C c ∧ ChainFrom c D b := by
  induction C generalizing a with
  | nil => exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨c, h1, h2⟩ => by rw [show a = c from h1]; exact h2⟩
  | cons x C ih =>
    show (dep x = a ∧ ChainFrom (land x) (C ++ D) b) ↔ _
    constructor
    · rintro ⟨h1, h2⟩; obtain ⟨c, h3, h4⟩ := ih.1 h2; exact ⟨c, ⟨h1, h3⟩, h4⟩
    · rintro ⟨c, ⟨h1, h3⟩, h4⟩; exact ⟨h1, ih.2 ⟨c, h3, h4⟩⟩

/-- net crossing of rung k by a chain from cell a to cell b -/
theorem cnt_net {a b : Int} {C : List Cr} (h : ChainFrom a C b) (k : Int) :
    cntU C k - cntD C k = ind (a < k ∧ k ≤ b) - ind (b < k ∧ k ≤ a) := by
  induction C generalizing a with
  | nil =>
    have e : a = b := h
    subst e
    have := ind_def (a < k ∧ k ≤ a)
    show (0 : Int) - 0 = _; omega
  | cons c C ih =>
    obtain ⟨h1, h2⟩ := h
    have ih' := ih h2
    rcases c with ⟨d, r⟩
    cases d
    · have e : r - 1 = a := h1
      have el : land (false, r) = r := rfl
      rw [el] at ih'
      show (ind (k = r) + cntU C k) - (0 + cntD C k) = _
      have := ind_def (k = r); have := ind_def (a < k ∧ k ≤ b); have := ind_def (b < k ∧ k ≤ a)
      have := ind_def (r < k ∧ k ≤ b); have := ind_def (b < k ∧ k ≤ r)
      omega
    · have e : r = a := h1
      have el : land (true, r) = r - 1 := rfl
      rw [el] at ih'
      show (0 + cntU C k) - (ind (k = r) + cntD C k) = _
      have := ind_def (k = r); have := ind_def (a < k ∧ k ≤ b); have := ind_def (b < k ∧ k ≤ a)
      have := ind_def (r - 1 < k ∧ k ≤ b); have := ind_def (b < k ∧ k ≤ r - 1)
      omega

/-- in a closed chain every rung is crossed as often upward as downward -/
theorem cnt_closed {a : Int} {C : List Cr} (h : ChainFrom a C a) (k : Int) :
    cntU C k = cntD C k := by
  have := cnt_net h k; have := ind_def (a < k ∧ k ≤ a); omega

/-! ## the collected A and the crossings: eq. (charge) -/

theorem gam_cross (v : LEl) (k : Int) :
    (gam v k = ind (k = rung v) ∨ gam v k = - ind (k = rung v)) ∧
    cntD [crossOf v] k + cntU [crossOf v] k = ind (k = rung v) := by
  rcases v with ⟨n, kk, r⟩
  cases n <;> cases r <;> simp [gam, rung, crossOf, cntD, cntU, ind] <;>
    (try split) <;> (try split) <;> omega

theorem charge_bound (v : LEl) (w : List Gen) (k : Int) :
    iabs (charge v w k) ≤ cntD (crs v w) k + cntU (crs v w) k ∧
    ∃ t, charge v w k + cntD (crs v w) k + cntU (crs v w) k = 2 * t := by
  induction w generalizing v with
  | nil =>
    refine ⟨?_, 0, by show (0 : Int) + 0 + 0 = 2 * 0; decide⟩
    show iabs 0 ≤ (0 : Int) + 0
    have := iabs_def 0; omega
  | cons s w ih =>
    obtain ⟨h1, t, h2⟩ := ih (step v s)
    have ecr : crs v (s :: w) = (if s = .h then [crossOf v] else []) ++ crs (step v s) w := rfl
    rw [charge_cons, ecr, cntD_append, cntU_append]
    by_cases hs : s = .h
    · rw [if_pos hs, if_pos hs]
      obtain ⟨hg, hc⟩ := gam_cross v k
      have := ind_def (k = rung v)
      have := iabs_def (charge (step v s) w k)
      have := iabs_def (gam v k + charge (step v s) w k)
      rcases hg with hg | hg
      · exact ⟨by omega, ind (k = rung v) + t, by omega⟩
      · exact ⟨by omega, t, by omega⟩
    · rw [if_neg hs, if_neg hs]
      have z1 : cntD [] k = 0 := rfl
      have z2 : cntU [] k = 0 := rfl
      rw [z1, z2]
      simp only [Int.zero_add]
      exact ⟨h1, t, h2⟩

end Dev
