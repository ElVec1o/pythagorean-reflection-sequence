/-
HTGM1: copy of `lean/GammaMetric.lean` (namespace renamed, proofs unchanged) so that it builds in the
hypertrans tree (v4.30.0). The proof is the Lipschitz/descent one, NOT the arcs-and-pairings proof of the
referee (see NOTES_gm.md).

The word metric of `Γ = ⟨a, ν⟩` (gamma.tex, v12.0.0, Theorem `thm:metric`).

Model.  An element is a triple `(s, k, φ)`: a mode `s` (`true` = `+1`), a marker
position `k : Int`, and a finitely supported `φ : Int → Int`.  The lamp values of
the paper are `x_j = 2 φ_j - τ_j` (`xf`), so the parity condition
`x_j ≡ τ_j (mod 2)` holds by construction and every triple satisfying it is a
`G`.  The generators act exactly by the paper's rules (§1, "Coordinates"):
`ν` flips `s`; `a` moves the marker `k → k+1` and, if `s = +1`, adds 1 to
`φ_k`; `a⁻¹` moves it `k → k-1` and, if `s = +1`, subtracts 1 from `φ_{k-1}`.

`wordLength g` is the least `n` such that some word of length `n` in
`{a, a⁻¹, ν}` evaluates (from the identity, composing on the right) to `g`;
`ell g` is the paper's `ℓ(g) = E(g) + V(g)`, the edge part summed over the
edges of the hull (`w(0) = 2`, `w(x) = |x|`) and the vertex part
`Σ_v |c_v + [v=k][s=+1]|`.  Main theorem: `wordLength_eq_ell`.

The lower bound is proved by the 1-Lipschitz property `ell (g γ) ≤ ell g + 1`
(a consequence of the paper's Lemma `lem:local`), not by the paper's run count;
the upper bound is the paper's descent lemma `lem:descent`, case by case.

Affine identification (Part 5): `Phi` sends `(s,k,φ)` to the affine map
`z ↦ ±t^k z + P(t)` with `P = Σ x_j (t^j - t^{j+1})`; Laurent polynomials are
coefficient functions `Int → Int`; `Aff.comp` is proved to be composition of
the maps (`Aff.apply_comp`), `Phi` is injective and intertwines the generator
actions with right composition by `a : z ↦ tz+1-t`, `a⁻¹`, `ν : z ↦ -z`.
Not formalised: that `t` is a generic (transcendental) unit of modulus one, the
reflections `R_i`, and Lemma `lem:index`.

No imports: core Lean 4 only.
-/

namespace HTGM1

open Classical

/-! ## Part 0. Finite sums of finitely supported `Int → Nat` functions -/

/-- Sum over the window `[-n, n)`. -/
def sumWin (f : Int → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumWin f n + f (n : Int) + f (-(n : Int) - 1)

def SuppNat (f : Int → Nat) (N : Nat) : Prop :=
  ∀ j : Int, ((N : Int) ≤ j ∨ j < -(N : Int)) → f j = 0

theorem SuppNat.mono {f : Int → Nat} {N M : Nat} (h : SuppNat f N) (hNM : N ≤ M) :
    SuppNat f M := fun j hj => h j (by omega)

theorem sumWin_stable {f : Int → Nat} {N : Nat} (h : SuppNat f N) :
    ∀ m : Nat, sumWin f (N + m) = sumWin f N := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    show sumWin f (N + m) + f ((N + m : Nat) : Int) + f (-((N + m : Nat) : Int) - 1) = _
    rw [ih, h _ (by omega), h _ (by omega)]
    rfl

theorem sumWin_eq_of_le {f : Int → Nat} {N M : Nat} (h : SuppNat f N) (hNM : N ≤ M) :
    sumWin f M = sumWin f N := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hNM
  exact sumWin_stable h m

/-- The (finite) sum of a finitely supported function; `0` if not finitely supported. -/
noncomputable def fsum (f : Int → Nat) : Nat :=
  if h : ∃ N, SuppNat f N then sumWin f (Classical.choose h) else 0

theorem fsum_eq {f : Int → Nat} {N : Nat} (h : SuppNat f N) : fsum f = sumWin f N := by
  have hex : ∃ N, SuppNat f N := ⟨N, h⟩
  unfold fsum
  rw [dif_pos hex]
  have h2 := Classical.choose_spec hex
  exact (sumWin_eq_of_le h2 (Nat.le_add_right (Classical.choose hex) N)).symm.trans
    (sumWin_eq_of_le h (Nat.le_add_left N (Classical.choose hex)))

theorem sumWin_congr {f g : Int → Nat} (n : Nat)
    (h : ∀ j : Int, -(n : Int) ≤ j → j < n → f j = g j) : sumWin f n = sumWin g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumWin]
    rw [ih (fun j h1 h2 => h j (by omega) (by omega)), h _ (by omega) (by omega),
      h _ (by omega) (by omega)]

theorem sumWin_point {f g : Int → Nat} (i : Int) (hfg : ∀ j, j ≠ i → f j = g j) :
    ∀ n : Nat, -(n : Int) ≤ i → i < n → sumWin g n + f i = sumWin f n + g i := by
  intro n
  induction n with
  | zero => intro h1 h2; omega
  | succ n ih =>
    intro h1 h2
    simp only [sumWin]
    have hc := sumWin_congr (f := f) (g := g) n
    by_cases hi1 : i = (n : Int)
    · have e := hc (fun j _ h2 => hfg j (by omega))
      rw [hfg (-(n : Int) - 1) (by omega), ← hi1]
      omega
    · by_cases hi2 : i = -(n : Int) - 1
      · have e := hc (fun j h1 _ => hfg j (by omega))
        rw [hfg (n : Int) (by omega), ← hi2]
        omega
      · have := ih (by omega) (by omega)
        rw [hfg (n : Int) (by omega), hfg (-(n : Int) - 1) (by omega)]
        omega

/-- Changing a finitely supported function at one point changes its sum by the difference. -/
theorem fsum_point {f g : Int → Nat} {N M : Nat} (hf : SuppNat f N) (hg : SuppNat g M)
    (i : Int) (hfg : ∀ j, j ≠ i → f j = g j) : fsum g + f i = fsum f + g i := by
  have hf' := SuppNat.mono hf (show N ≤ N + M + i.natAbs + 1 by omega)
  have hg' := SuppNat.mono hg (show M ≤ N + M + i.natAbs + 1 by omega)
  rw [fsum_eq hf', fsum_eq hg']
  exact sumWin_point i hfg _ (by omega) (by omega)

theorem fsum_zero {f : Int → Nat} (h : ∀ j, f j = 0) : fsum f = 0 :=
  (fsum_eq (N := 0) (fun j _ => h j)).trans rfl

/-! ## Part 1. The model of `Γ` -/

def SuppZ (f : Int → Int) (N : Nat) : Prop :=
  ∀ j : Int, ((N : Int) ≤ j ∨ j < -(N : Int)) → f j = 0

/-- An element `(s, k, φ)` of `Γ`; `s = true` is mode `+1`. -/
structure G where
  s : Bool
  k : Int
  φ : Int → Int
  fin : ∃ N : Nat, SuppZ φ N

theorem G.ext' {g h : G} (hs : g.s = h.s) (hk : g.k = h.k) (hφ : ∀ j, g.φ j = h.φ j) :
    g = h := by
  cases g; cases h
  simp only [G.mk.injEq]
  exact ⟨hs, hk, funext hφ⟩

/-- `±1` from the mode. -/
def sg (b : Bool) : Int := bif b then 1 else -1

theorem sg_cases (b : Bool) : sg b = 1 ∨ sg b = -1 := by cases b <;> simp [sg]

def one : G := ⟨true, 0, fun _ => 0, ⟨0, fun _ _ => rfl⟩⟩

/-- right multiplication by `a` -/
def actA (g : G) : G where
  s := g.s
  k := g.k + 1
  φ := fun j => g.φ j + (if j = g.k then (bif g.s then 1 else 0) else 0)
  fin := by
    obtain ⟨N, hN⟩ := g.fin
    refine ⟨N + g.k.natAbs + 1, fun j hj => ?_⟩
    show g.φ j + (if j = g.k then (bif g.s then 1 else 0) else 0) = 0
    rw [hN j (by omega), if_neg (show ¬ j = g.k by omega)]
    rfl

/-- right multiplication by `a⁻¹` -/
def actAi (g : G) : G where
  s := g.s
  k := g.k - 1
  φ := fun j => g.φ j - (if j = g.k - 1 then (bif g.s then 1 else 0) else 0)
  fin := by
    obtain ⟨N, hN⟩ := g.fin
    refine ⟨N + g.k.natAbs + 2, fun j hj => ?_⟩
    show g.φ j - (if j = g.k - 1 then (bif g.s then 1 else 0) else 0) = 0
    rw [hN j (by omega), if_neg (show ¬ j = g.k - 1 by omega)]
    rfl

/-- right multiplication by `ν` -/
def actNu (g : G) : G := ⟨!g.s, g.k, g.φ, g.fin⟩

inductive Gen
  | a
  | ai
  | nu
  deriving DecidableEq

def Gen.inv : Gen → Gen
  | .a => .ai
  | .ai => .a
  | .nu => .nu

def act (g : G) : Gen → G
  | .a => actA g
  | .ai => actAi g
  | .nu => actNu g

/-- Value of a word, read left to right from the identity (right multiplication). -/
def eval (w : List Gen) : G := w.foldl act one

theorem eval_append (w : List Gen) (γ : Gen) : eval (w ++ [γ]) = act (eval w) γ := by
  simp [eval, List.foldl_append]

theorem act_inv (g : G) (γ : Gen) : act (act g γ) γ.inv = g := by
  cases γ
  · refine G.ext' ?_ ?_ ?_
    · rfl
    · show g.k + 1 - 1 = g.k; omega
    intro j
    show g.φ j + (if j = g.k then (bif g.s then 1 else 0) else 0)
        - (if j = g.k + 1 - 1 then (bif g.s then 1 else 0) else 0) = g.φ j
    cases g.s <;> simp only [cond_true, cond_false] <;> (repeat' split) <;> omega
  · refine G.ext' ?_ ?_ ?_
    · rfl
    · show g.k - 1 + 1 = g.k; omega
    intro j
    show g.φ j - (if j = g.k - 1 then (bif g.s then 1 else 0) else 0)
        + (if j = g.k - 1 then (bif g.s then 1 else 0) else 0) = g.φ j
    cases g.s <;> simp only [cond_true, cond_false] <;> (repeat' split) <;> omega
  · exact G.ext' (Bool.not_not g.s) rfl (fun _ => rfl)

/-- Words and word length.  `Reach g n`: some word of length exactly `n` evaluates to `g`. -/
def Reach (g : G) (n : Nat) : Prop := ∃ w : List Gen, eval w = g ∧ w.length = n

/-- `least P n`: the least `m ≤ n` with `P m`, if there is one. -/
noncomputable def least (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n + 1 => if P (least P n) then least P n else n + 1

theorem least_inv (P : Nat → Prop) : ∀ n : Nat,
    least P n ≤ n ∧ (∀ m, m < least P n → ¬ P m) ∧ (¬ P (least P n) → least P n = n)
  | 0 => ⟨Nat.le_refl 0, fun m hm => absurd hm (Nat.not_lt_zero m), fun _ => rfl⟩
  | n + 1 => by
    obtain ⟨h1, h2, h3⟩ := least_inv P n
    by_cases hP : P (least P n)
    · have e : least P (n + 1) = least P n := by simp only [least, if_pos hP]
      rw [e]
      exact ⟨by omega, h2, fun h => absurd hP h⟩
    · have e : least P (n + 1) = n + 1 := by simp only [least, if_neg hP]
      have hn := h3 hP
      rw [e]
      refine ⟨Nat.le_refl _, fun m hm hPm => ?_, fun _ => rfl⟩
      by_cases hmn : m < least P n
      · exact h2 m hmn hPm
      · have hm' : m = n := by omega
        rw [hn] at hP
        subst hm'
        exact hP hPm

theorem least_spec {P : Nat → Prop} {n : Nat} (h : P n) :
    P (least P n) ∧ ∀ m, m < least P n → ¬ P m := by
  obtain ⟨_, h2, h3⟩ := least_inv P n
  refine ⟨?_, h2⟩
  by_cases hP : P (least P n)
  · exact hP
  · rw [h3 hP]; exact h

/-- Word length of `g` with respect to `{a, a⁻¹, ν}`: the least length of a word for `g`
(`0` only if no word reaches `g`, which `exists_word` rules out). -/
noncomputable def wordLength (g : G) : Nat :=
  if h : ∃ n, Reach g n then least (Reach g) (Classical.choose h) else 0

theorem wordLength_spec {g : G} {n : Nat} (h : Reach g n) :
    Reach g (wordLength g) ∧ ∀ m, m < wordLength g → ¬ Reach g m := by
  have hex : ∃ n, Reach g n := ⟨n, h⟩
  unfold wordLength
  rw [dif_pos hex]
  exact least_spec (Classical.choose_spec hex)

/-! ## Part 2. Lamp values, hull, and the length function `ℓ` -/

/-- travel edges: `τ_j = 1` for `0 ≤ j < k`, `-1` for `k ≤ j < 0`, else `0` -/
def tau (k j : Int) : Int := if 0 ≤ j ∧ j < k then 1 else if k ≤ j ∧ j < 0 then -1 else 0

/-- the lamp value `x_j = 2 φ_j - τ_j` of edge `j` (between vertices `j`, `j+1`) -/
def xf (g : G) (j : Int) : Int := 2 * g.φ j - tau g.k j

/-- vertices that the hull must contain: `0`, `k`, and endpoints of edges with `x ≠ 0` -/
def Mk (g : G) (v : Int) : Prop := v = 0 ∨ v = g.k ∨ xf g v ≠ 0 ∨ xf g (v - 1) ≠ 0

/-- edge `j` lies in `hull(g)`, the smallest vertex interval containing all `Mk` vertices -/
def InHull (g : G) (j : Int) : Prop := (∃ u, u ≤ j ∧ Mk g u) ∧ (∃ v, j + 1 ≤ v ∧ Mk g v)

/-- edge term: `w(x_j)` on hull edges (`w(0) = 2`), `0` off the hull -/
noncomputable def eT (g : G) (j : Int) : Nat :=
  if xf g j = 0 then (if InHull g j then 2 else 0) else (xf g j).natAbs

def cc (g : G) (v : Int) : Int := g.φ v - g.φ (v - 1) - (if v = 0 then 1 else 0)

def mkr (g : G) (v : Int) : Int := if v = g.k then (bif g.s then 1 else 0) else 0

/-- vertex term `|c_v + [v=k][s=+1]|` -/
def vT (g : G) (v : Int) : Nat := (cc g v + mkr g v).natAbs

/-- `ℓ(g) = E(g) + V(g)` -/
noncomputable def ell (g : G) : Nat := fsum (eT g) + fsum (vT g)

theorem xf_zero (g : G) {N : Nat} (hN : SuppZ g.φ N) (j : Int)
    (hj : (N : Int) + g.k.natAbs + 1 ≤ j ∨ j < -((N : Int) + g.k.natAbs + 1)) : xf g j = 0 := by
  unfold xf tau
  rw [hN j (by omega)]
  (repeat' split) <;> omega

theorem supp_eT (g : G) : ∃ N, SuppNat (eT g) N := by
  obtain ⟨N, hN⟩ := g.fin
  refine ⟨N + g.k.natAbs + 2, fun j hj => ?_⟩
  have hx : xf g j = 0 := xf_zero g hN j (by omega)
  have hH : ¬ InHull g j := by
    rintro ⟨⟨u, hu, hmu⟩, ⟨v, hv, hmv⟩⟩
    rcases hj with hj | hj
    · rcases hmv with h | h | h | h
      · omega
      · omega
      · exact h (xf_zero g hN v (by omega))
      · exact h (xf_zero g hN (v - 1) (by omega))
    · rcases hmu with h | h | h | h
      · omega
      · omega
      · exact h (xf_zero g hN u (by omega))
      · exact h (xf_zero g hN (u - 1) (by omega))
  unfold eT
  rw [if_pos hx, if_neg hH]

theorem supp_vT (g : G) : ∃ N, SuppNat (vT g) N := by
  obtain ⟨N, hN⟩ := g.fin
  refine ⟨N + g.k.natAbs + 2, fun v hv => ?_⟩
  unfold vT cc mkr
  rw [hN v (by omega), hN (v - 1) (by omega), if_neg (show ¬ v = 0 by omega),
    if_neg (show ¬ v = g.k by omega)]
  rfl

/-! ## Part 3. Local effect of a generator (Lemma `lem:local`) -/

theorem xf_actA (g : G) (j : Int) :
    xf (actA g) j = xf g j + (if j = g.k then sg g.s else 0) := by
  show 2 * (g.φ j + (if j = g.k then (bif g.s then 1 else 0) else 0)) - tau (g.k + 1) j
    = 2 * g.φ j - tau g.k j + (if j = g.k then sg g.s else 0)
  unfold tau sg
  cases g.s <;> simp only [cond_true, cond_false] <;> (repeat' split) <;> omega

theorem xf_actAi (g : G) (j : Int) :
    xf (actAi g) j = xf g j - (if j = g.k - 1 then sg g.s else 0) := by
  show 2 * (g.φ j - (if j = g.k - 1 then (bif g.s then 1 else 0) else 0)) - tau (g.k - 1) j
    = 2 * g.φ j - tau g.k j - (if j = g.k - 1 then sg g.s else 0)
  unfold tau sg
  cases g.s <;> simp only [cond_true, cond_false] <;> (repeat' split) <;> omega

theorem Mk_iff {g h : G} {e v : Int} (hx : ∀ j, j ≠ e → xf g j = xf h j)
    (hg : e ≤ g.k ∧ g.k ≤ e + 1) (hh : e ≤ h.k ∧ h.k ≤ e + 1) (hv : v + 1 ≤ e ∨ e + 2 ≤ v) :
    Mk g v ↔ Mk h v := by
  unfold Mk
  rw [hx v (by omega), hx (v - 1) (by omega)]
  constructor
  · rintro (h1 | h1 | h1 | h1)
    · exact Or.inl h1
    · omega
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inr (Or.inr h1))
  · rintro (h1 | h1 | h1 | h1)
    · exact Or.inl h1
    · omega
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inr (Or.inr h1))

/-- Hulls agree off the edge `e` that was crossed. -/
theorem hull_iff {g h : G} {e j : Int} (hx : ∀ j, j ≠ e → xf g j = xf h j)
    (hg : e ≤ g.k ∧ g.k ≤ e + 1) (hh : e ≤ h.k ∧ h.k ≤ e + 1) (hj : j ≠ e) :
    InHull g j ↔ InHull h j := by
  unfold InHull
  by_cases hje : j < e
  · have L : (∃ u, u ≤ j ∧ Mk g u) ↔ (∃ u, u ≤ j ∧ Mk h u) :=
      ⟨fun ⟨u, hu, hm⟩ => ⟨u, hu, (Mk_iff hx hg hh (by omega)).1 hm⟩,
       fun ⟨u, hu, hm⟩ => ⟨u, hu, (Mk_iff hx hg hh (by omega)).2 hm⟩⟩
    have Rg : ∃ v, j + 1 ≤ v ∧ Mk g v := ⟨g.k, by omega, Or.inr (Or.inl rfl)⟩
    have Rh : ∃ v, j + 1 ≤ v ∧ Mk h v := ⟨h.k, by omega, Or.inr (Or.inl rfl)⟩
    rw [L]
    exact ⟨fun ⟨a, _⟩ => ⟨a, Rh⟩, fun ⟨a, _⟩ => ⟨a, Rg⟩⟩
  · have R : (∃ v, j + 1 ≤ v ∧ Mk g v) ↔ (∃ v, j + 1 ≤ v ∧ Mk h v) :=
      ⟨fun ⟨v, hv, hm⟩ => ⟨v, hv, (Mk_iff hx hg hh (by omega)).1 hm⟩,
       fun ⟨v, hv, hm⟩ => ⟨v, hv, (Mk_iff hx hg hh (by omega)).2 hm⟩⟩
    have Lg : ∃ u, u ≤ j ∧ Mk g u := ⟨g.k, by omega, Or.inr (Or.inl rfl)⟩
    have Lh : ∃ u, u ≤ j ∧ Mk h u := ⟨h.k, by omega, Or.inr (Or.inl rfl)⟩
    rw [R]
    exact ⟨fun ⟨_, b⟩ => ⟨Lh, b⟩, fun ⟨_, b⟩ => ⟨Lg, b⟩⟩

theorem eT_congr {g h : G} {e : Int} (hx : ∀ j, j ≠ e → xf g j = xf h j)
    (hg : e ≤ g.k ∧ g.k ≤ e + 1) (hh : e ≤ h.k ∧ h.k ≤ e + 1) (j : Int) (hj : j ≠ e) :
    eT g j = eT h j := by
  have hH := hull_iff hx hg hh hj
  unfold eT
  rw [hx j hj]
  by_cases h1 : InHull g j
  · rw [if_pos h1, if_pos (hH.1 h1)]
  · rw [if_neg h1, if_neg (fun h2 => h1 (hH.2 h2))]

theorem vT_actA (g : G) (v : Int) : vT (actA g) v = vT g v := by
  show ((g.φ v + (if v = g.k then (bif g.s then 1 else 0) else 0))
      - (g.φ (v - 1) + (if v - 1 = g.k then (bif g.s then 1 else 0) else 0))
      - (if v = 0 then 1 else 0) + (if v = g.k + 1 then (bif g.s then 1 else 0) else 0)).natAbs
    = (g.φ v - g.φ (v - 1) - (if v = 0 then 1 else 0)
      + (if v = g.k then (bif g.s then 1 else 0) else 0)).natAbs
  cases g.s <;> simp only [cond_true, cond_false] <;> (repeat' split) <;> omega

theorem vT_actAi (g : G) (v : Int) : vT (actAi g) v = vT g v := by
  show ((g.φ v - (if v = g.k - 1 then (bif g.s then 1 else 0) else 0))
      - (g.φ (v - 1) - (if v - 1 = g.k - 1 then (bif g.s then 1 else 0) else 0))
      - (if v = 0 then 1 else 0) + (if v = g.k - 1 then (bif g.s then 1 else 0) else 0)).natAbs
    = (g.φ v - g.φ (v - 1) - (if v = 0 then 1 else 0)
      + (if v = g.k then (bif g.s then 1 else 0) else 0)).natAbs
  cases g.s <;> simp only [cond_true, cond_false] <;> (repeat' split) <;> omega

theorem stepA (g : G) : ell (actA g) + eT g g.k = ell g + eT (actA g) g.k := by
  have hV : vT (actA g) = vT g := funext (vT_actA g)
  obtain ⟨N1, h1⟩ := supp_eT g
  obtain ⟨N2, h2⟩ := supp_eT (actA g)
  have hx : ∀ j, j ≠ g.k → xf g j = xf (actA g) j := fun j hj => by
    rw [xf_actA, if_neg hj]; omega
  have := fsum_point h1 h2 g.k (fun j hj =>
    eT_congr hx ⟨Int.le_refl _, by omega⟩
      (show g.k ≤ g.k + 1 ∧ g.k + 1 ≤ g.k + 1 from ⟨by omega, by omega⟩) j hj)
  unfold ell
  rw [hV]
  omega

theorem stepAi (g : G) :
    ell (actAi g) + eT g (g.k - 1) = ell g + eT (actAi g) (g.k - 1) := by
  have hV : vT (actAi g) = vT g := funext (vT_actAi g)
  obtain ⟨N1, h1⟩ := supp_eT g
  obtain ⟨N2, h2⟩ := supp_eT (actAi g)
  have hx : ∀ j, j ≠ g.k - 1 → xf g j = xf (actAi g) j := fun j hj => by
    rw [xf_actAi, if_neg hj]; omega
  have := fsum_point h1 h2 (g.k - 1) (fun j hj =>
    eT_congr hx (show g.k - 1 ≤ g.k ∧ g.k ≤ g.k - 1 + 1 from ⟨by omega, by omega⟩)
      (show g.k - 1 ≤ g.k - 1 ∧ g.k - 1 ≤ g.k - 1 + 1 from ⟨by omega, by omega⟩) j hj)
  unfold ell
  rw [hV]
  omega

theorem stepNu (g : G) : ell (actNu g) + vT g g.k = ell g + vT (actNu g) g.k := by
  have hE : eT (actNu g) = eT g := rfl
  obtain ⟨N1, h1⟩ := supp_vT g
  obtain ⟨N2, h2⟩ := supp_vT (actNu g)
  have := fsum_point h1 h2 g.k (fun j hj => by
    show (cc g j + (if j = g.k then (bif g.s then 1 else 0) else 0)).natAbs
      = (cc g j + (if j = g.k then (bif !g.s then 1 else 0) else 0)).natAbs
    rw [if_neg hj, if_neg hj])
  unfold ell
  rw [hE]
  omega

theorem eT_ne {g : G} {j : Int} (h : xf g j ≠ 0) : eT g j = (xf g j).natAbs := by
  unfold eT; rw [if_neg h]

theorem eT_in {g : G} {j : Int} (h : xf g j = 0) (hH : InHull g j) : eT g j = 2 := by
  unfold eT; rw [if_pos h, if_pos hH]

theorem eT_out {g : G} {j : Int} (h : xf g j = 0) (hH : ¬ InHull g j) : eT g j = 0 := by
  unfold eT; rw [if_pos h, if_neg hH]

theorem eT_zero_cases {g : G} {j : Int} (h : xf g j = 0) : eT g j = 0 ∨ eT g j = 2 := by
  by_cases hH : InHull g j
  · exact Or.inr (eT_in h hH)
  · exact Or.inl (eT_out h hH)

theorem eT_step {g h : G} {j : Int} (hd : xf h j = xf g j + 1 ∨ xf h j = xf g j - 1) :
    eT h j ≤ eT g j + 1 := by
  by_cases h1 : xf g j = 0
  · have h2 : xf h j ≠ 0 := by omega
    rw [eT_ne h2]
    rcases eT_zero_cases h1 with e | e <;> rw [e] <;> omega
  · by_cases h2 : xf h j = 0
    · rw [eT_ne h1]
      rcases eT_zero_cases h2 with e | e <;> rw [e] <;> omega
    · rw [eT_ne h1, eT_ne h2]; omega

theorem vT_nu_le (g : G) : vT (actNu g) g.k ≤ vT g g.k + 1 := by
  show (cc g g.k + (if g.k = g.k then (bif !g.s then 1 else 0) else 0)).natAbs
    ≤ (cc g g.k + (if g.k = g.k then (bif g.s then 1 else 0) else 0)).natAbs + 1
  rw [if_pos rfl, if_pos rfl]
  cases g.s <;> simp only [cond_true, cond_false, Bool.not_true, Bool.not_false] <;> omega

/-- `ℓ` is 1-Lipschitz along generator steps. -/
theorem ell_act_le (g : G) (γ : Gen) : ell (act g γ) ≤ ell g + 1 := by
  cases γ
  · have h := stepA g
    have hs := eT_step (g := g) (h := actA g) (j := g.k) (by
      rw [xf_actA, if_pos rfl]; rcases sg_cases g.s with e | e <;> rw [e] <;> omega)
    show ell (actA g) ≤ ell g + 1
    omega
  · have h := stepAi g
    have hs := eT_step (g := g) (h := actAi g) (j := g.k - 1) (by
      rw [xf_actAi, if_pos rfl]; rcases sg_cases g.s with e | e <;> rw [e] <;> omega)
    show ell (actAi g) ≤ ell g + 1
    omega
  · have h := stepNu g
    have hs := vT_nu_le g
    show ell (actNu g) ≤ ell g + 1
    omega

theorem xf_one (j : Int) : xf one j = 0 := by
  show 2 * 0 - tau 0 j = 0
  unfold tau
  (repeat' split) <;> omega

theorem Mk_one {u : Int} (h : Mk one u) : u = 0 := by
  rcases h with h | h | h | h
  · exact h
  · exact h
  · exact absurd (xf_one u) h
  · exact absurd (xf_one _) h

theorem ell_one : ell one = 0 := by
  have hE : ∀ j, eT one j = 0 := by
    intro j
    have hH : ¬ InHull one j := by
      rintro ⟨⟨u, hu, hmu⟩, ⟨v, hv, hmv⟩⟩
      have := Mk_one hmu
      have := Mk_one hmv
      omega
    exact eT_out (xf_one j) hH
  have hV : ∀ v, vT one v = 0 := by
    intro v
    show ((0 : Int) - 0 - (if v = 0 then 1 else 0)
      + (if v = 0 then (bif true then 1 else 0) else 0)).natAbs = 0
    by_cases hv : v = 0
    · rw [if_pos hv, if_pos hv]; rfl
    · rw [if_neg hv, if_neg hv]; rfl
  unfold ell
  rw [fsum_zero hE, fsum_zero hV]

/-! ## Part 4. Lower bound, descent (Lemma `lem:descent`), and the theorem -/

theorem ell_foldl (w : List Gen) : ∀ g : G, ell (w.foldl act g) ≤ ell g + w.length := by
  induction w with
  | nil => intro g; simp
  | cons γ w ih =>
    intro g
    have h1 := ih (act g γ)
    have h2 := ell_act_le g γ
    simp only [List.foldl, List.length_cons]
    omega

/-- Lower bound `ℓ(g) ≤ |g|`: every word for `g` has length at least `ℓ(g)`. -/
theorem ell_le_length (w : List Gen) : ell (eval w) ≤ w.length := by
  have := ell_foldl w one
  rw [ell_one] at this
  unfold eval
  omega

theorem xk_eq (g : G) :
    (g.k < 0 ∧ xf g g.k = 2 * g.φ g.k + 1) ∨ (0 ≤ g.k ∧ xf g g.k = 2 * g.φ g.k) := by
  unfold xf tau
  by_cases h : g.k < 0
  · left; refine ⟨h, ?_⟩; (repeat' split) <;> omega
  · right; refine ⟨by omega, ?_⟩; (repeat' split) <;> omega

theorem xkm1_eq (g : G) :
    (0 < g.k ∧ xf g (g.k - 1) = 2 * g.φ (g.k - 1) - 1) ∨
    (g.k ≤ 0 ∧ xf g (g.k - 1) = 2 * g.φ (g.k - 1)) := by
  unfold xf tau
  by_cases h : 0 < g.k
  · left; refine ⟨h, ?_⟩; (repeat' split) <;> omega
  · right; refine ⟨by omega, ?_⟩; (repeat' split) <;> omega

theorem cc_eq (g : G) :
    (g.k = 0 ∧ cc g g.k = g.φ g.k - g.φ (g.k - 1) - 1) ∨
    (g.k ≠ 0 ∧ cc g g.k = g.φ g.k - g.φ (g.k - 1)) := by
  unfold cc
  by_cases h : g.k = 0
  · left; refine ⟨h, ?_⟩; rw [if_pos h]
  · right; refine ⟨h, ?_⟩; rw [if_neg h]; omega

theorem dNu_pos (g : G) (hs : g.s = true) (hc : 0 ≤ cc g g.k) : ell (actNu g) + 1 = ell g := by
  have h := stepNu g
  have e1 : vT g g.k = (cc g g.k + 1).natAbs := by
    show (cc g g.k + (if g.k = g.k then (bif g.s then 1 else 0) else 0)).natAbs = _
    rw [if_pos rfl, hs]; rfl
  have e2 : vT (actNu g) g.k = (cc g g.k).natAbs := by
    show (cc g g.k + (if g.k = g.k then (bif !g.s then 1 else 0) else 0)).natAbs = _
    rw [if_pos rfl, hs]; simp
  rw [e1, e2] at h
  omega

theorem dNu_neg (g : G) (hs : g.s = false) (hc : cc g g.k ≤ -1) : ell (actNu g) + 1 = ell g := by
  have h := stepNu g
  have e1 : vT g g.k = (cc g g.k).natAbs := by
    show (cc g g.k + (if g.k = g.k then (bif g.s then 1 else 0) else 0)).natAbs = _
    rw [if_pos rfl, hs]; simp
  have e2 : vT (actNu g) g.k = (cc g g.k + 1).natAbs := by
    show (cc g g.k + (if g.k = g.k then (bif !g.s then 1 else 0) else 0)).natAbs = _
    rw [if_pos rfl, hs]; rfl
  rw [e1, e2] at h
  omega

theorem dA_alpha (g : G) (h1 : xf g g.k ≠ 0) (h2 : xf g g.k + sg g.s ≠ 0)
    (h3 : (xf g g.k + sg g.s).natAbs + 1 = (xf g g.k).natAbs) : ell (actA g) + 1 = ell g := by
  have hs := stepA g
  have hx' : xf (actA g) g.k = xf g g.k + sg g.s := by rw [xf_actA, if_pos rfl]
  rw [eT_ne h1, eT_ne (g := actA g) (j := g.k) (by rw [hx']; exact h2), hx'] at hs
  omega

theorem dA_beta (g : G) (h1 : xf g g.k = 0) (hH : InHull g g.k) : ell (actA g) + 1 = ell g := by
  have hs := stepA g
  have hx' : xf (actA g) g.k = xf g g.k + sg g.s := by rw [xf_actA, if_pos rfl]
  have hsg := sg_cases g.s
  rw [eT_in h1 hH, eT_ne (g := actA g) (j := g.k) (by rw [hx']; omega), hx'] at hs
  omega

theorem dA_gamma (g : G) (h1 : xf g g.k + sg g.s = 0) (hH : ¬ InHull (actA g) g.k) :
    ell (actA g) + 1 = ell g := by
  have hs := stepA g
  have hx' : xf (actA g) g.k = xf g g.k + sg g.s := by rw [xf_actA, if_pos rfl]
  have hsg := sg_cases g.s
  rw [eT_ne (g := g) (j := g.k) (by omega), eT_out (by rw [hx']; exact h1) hH] at hs
  omega

theorem dAi_alpha (g : G) (h1 : xf g (g.k - 1) ≠ 0) (h2 : xf g (g.k - 1) - sg g.s ≠ 0)
    (h3 : (xf g (g.k - 1) - sg g.s).natAbs + 1 = (xf g (g.k - 1)).natAbs) :
    ell (actAi g) + 1 = ell g := by
  have hs := stepAi g
  have hx' : xf (actAi g) (g.k - 1) = xf g (g.k - 1) - sg g.s := by rw [xf_actAi, if_pos rfl]
  rw [eT_ne h1, eT_ne (g := actAi g) (j := g.k - 1) (by rw [hx']; exact h2), hx'] at hs
  omega

theorem dAi_beta (g : G) (h1 : xf g (g.k - 1) = 0) (hH : InHull g (g.k - 1)) :
    ell (actAi g) + 1 = ell g := by
  have hs := stepAi g
  have hx' : xf (actAi g) (g.k - 1) = xf g (g.k - 1) - sg g.s := by rw [xf_actAi, if_pos rfl]
  have hsg := sg_cases g.s
  rw [eT_in h1 hH, eT_ne (g := actAi g) (j := g.k - 1) (by rw [hx']; omega), hx'] at hs
  omega

theorem dAi_gamma (g : G) (h1 : xf g (g.k - 1) - sg g.s = 0)
    (hH : ¬ InHull (actAi g) (g.k - 1)) : ell (actAi g) + 1 = ell g := by
  have hs := stepAi g
  have hx' : xf (actAi g) (g.k - 1) = xf g (g.k - 1) - sg g.s := by rw [xf_actAi, if_pos rfl]
  have hsg := sg_cases g.s
  rw [eT_ne (g := g) (j := g.k - 1) (by omega), eT_out (by rw [hx']; exact h1) hH] at hs
  omega

/-- case (γ) for a right move with `k < 0` -/
theorem hullR (g : G) (hk : g.k ≤ -1) (hH : ¬ InHull g (g.k - 1))
    (hx : xf g g.k + sg g.s = 0) : ¬ InHull (actA g) g.k := by
  rintro ⟨⟨u, hu, hmu⟩, _⟩
  apply hH
  refine ⟨?_, ⟨g.k, by omega, Or.inr (Or.inl rfl)⟩⟩
  have hk' : (actA g).k = g.k + 1 := rfl
  rcases hmu with h | h | h | h
  · omega
  · rw [hk'] at h; omega
  · rw [xf_actA] at h
    by_cases hu' : u = g.k
    · subst hu'; rw [if_pos rfl] at h; exact absurd hx h
    · rw [if_neg hu'] at h
      exact ⟨u, by omega, Or.inr (Or.inr (Or.inl (by omega)))⟩
  · rw [xf_actA] at h
    rw [if_neg (show ¬ u - 1 = g.k by omega)] at h
    exact ⟨u - 1, by omega, Or.inr (Or.inr (Or.inl (by omega)))⟩

/-- case (γ) for a left move with `k > 0` -/
theorem hullL (g : G) (hk : 1 ≤ g.k) (hH : ¬ InHull g g.k)
    (hx : xf g (g.k - 1) - sg g.s = 0) : ¬ InHull (actAi g) (g.k - 1) := by
  rintro ⟨_, ⟨v, hv, hmv⟩⟩
  apply hH
  refine ⟨⟨g.k, Int.le_refl _, Or.inr (Or.inl rfl)⟩, ?_⟩
  have hk' : (actAi g).k = g.k - 1 := rfl
  rcases hmv with h | h | h | h
  · omega
  · rw [hk'] at h; omega
  · rw [xf_actAi, if_neg (show ¬ v = g.k - 1 by omega)] at h
    refine ⟨v + 1, by omega, Or.inr (Or.inr (Or.inr ?_))⟩
    rw [show v + 1 - 1 = v by omega]
    omega
  · rw [xf_actAi] at h
    by_cases hv' : v - 1 = g.k - 1
    · rw [if_pos hv', hv'] at h; exact absurd hx h
    · rw [if_neg hv'] at h
      exact ⟨v, by omega, Or.inr (Or.inr (Or.inr (by omega)))⟩

theorem isOne (g : G) (hs : g.s = true) (hk : g.k = 0) (h0 : ¬ InHull g g.k)
    (h1 : ¬ InHull g (g.k - 1)) : g = one := by
  have hx : ∀ j, xf g j = 0 := by
    intro j
    by_cases hj : xf g j = 0
    · exact hj
    · exfalso
      by_cases hj0 : 0 ≤ j
      · apply h0
        exact ⟨⟨g.k, Int.le_refl _, Or.inr (Or.inl rfl)⟩,
          ⟨j + 1, by omega,
            Or.inr (Or.inr (Or.inr (by rw [show j + 1 - 1 = j by omega]; exact hj)))⟩⟩
      · apply h1
        exact ⟨⟨j, by omega, Or.inr (Or.inr (Or.inl hj))⟩, ⟨g.k, by omega, Or.inr (Or.inl rfl)⟩⟩
  apply G.ext' hs hk
  intro j
  have h := hx j
  have ht : tau 0 j = 0 := by unfold tau; (repeat' split) <;> omega
  unfold xf at h
  rw [hk, ht] at h
  show g.φ j = 0
  omega

/-- Lemma `lem:descent`: every `g ≠ 1` has a neighbour with `ℓ` one smaller. -/
theorem descent (g : G) (hg : g ≠ one) : ∃ γ : Gen, ell (act g γ) + 1 = ell g := by
  have hX := xk_eq g
  have hY := xkm1_eq g
  have hc := cc_eq g
  cases hs : g.s
  · -- mode -1
    have hsg : sg g.s = -1 := by rw [hs]; rfl
    by_cases hc0 : cc g g.k ≤ -1
    · exact ⟨Gen.nu, dNu_neg g hs hc0⟩
    rcases Int.lt_trichotomy g.k 0 with hk | hk | hk
    · -- k < 0
      by_cases h1 : 1 ≤ g.φ g.k
      · exact ⟨Gen.a, dA_alpha g (by omega) (by omega) (by omega)⟩
      by_cases h2 : g.φ (g.k - 1) ≤ -1
      · exact ⟨Gen.ai, dAi_alpha g (by omega) (by omega) (by omega)⟩
      by_cases hH : InHull g (g.k - 1)
      · exact ⟨Gen.ai, dAi_beta g (by omega) hH⟩
      · exact ⟨Gen.a, dA_gamma g (by omega) (hullR g (by omega) hH (by omega))⟩
    · -- k = 0
      by_cases h1 : 1 ≤ g.φ g.k
      · exact ⟨Gen.a, dA_alpha g (by omega) (by omega) (by omega)⟩
      · exact ⟨Gen.ai, dAi_alpha g (by omega) (by omega) (by omega)⟩
    · -- k > 0
      by_cases h1 : 1 ≤ g.φ g.k
      · exact ⟨Gen.a, dA_alpha g (by omega) (by omega) (by omega)⟩
      by_cases h2 : g.φ (g.k - 1) ≤ -1
      · exact ⟨Gen.ai, dAi_alpha g (by omega) (by omega) (by omega)⟩
      by_cases hH : InHull g g.k
      · exact ⟨Gen.a, dA_beta g (by omega) hH⟩
      · exact ⟨Gen.ai, dAi_gamma g (by omega) (hullL g (by omega) hH (by omega))⟩
  · -- mode +1
    have hsg : sg g.s = 1 := by rw [hs]; rfl
    by_cases hc0 : 0 ≤ cc g g.k
    · exact ⟨Gen.nu, dNu_pos g hs hc0⟩
    rcases Int.lt_trichotomy g.k 0 with hk | hk | hk
    · -- k < 0
      by_cases h1 : 1 ≤ g.φ (g.k - 1)
      · exact ⟨Gen.ai, dAi_alpha g (by omega) (by omega) (by omega)⟩
      by_cases h2 : g.φ g.k ≤ -2
      · exact ⟨Gen.a, dA_alpha g (by omega) (by omega) (by omega)⟩
      by_cases hH : InHull g (g.k - 1)
      · exact ⟨Gen.ai, dAi_beta g (by omega) hH⟩
      · exact ⟨Gen.a, dA_gamma g (by omega) (hullR g (by omega) hH (by omega))⟩
    · -- k = 0
      by_cases h1 : g.φ g.k ≤ -1
      · exact ⟨Gen.a, dA_alpha g (by omega) (by omega) (by omega)⟩
      by_cases h2 : 1 ≤ g.φ (g.k - 1)
      · exact ⟨Gen.ai, dAi_alpha g (by omega) (by omega) (by omega)⟩
      by_cases hH : InHull g g.k
      · exact ⟨Gen.a, dA_beta g (by omega) hH⟩
      by_cases hH' : InHull g (g.k - 1)
      · exact ⟨Gen.ai, dAi_beta g (by omega) hH'⟩
      exact absurd (isOne g hs hk hH hH') hg
    · -- k > 0
      by_cases h1 : g.φ g.k ≤ -1
      · exact ⟨Gen.a, dA_alpha g (by omega) (by omega) (by omega)⟩
      by_cases h2 : 2 ≤ g.φ (g.k - 1)
      · exact ⟨Gen.ai, dAi_alpha g (by omega) (by omega) (by omega)⟩
      by_cases hH : InHull g g.k
      · exact ⟨Gen.a, dA_beta g (by omega) hH⟩
      · exact ⟨Gen.ai, dAi_gamma g (by omega) (hullL g (by omega) hH (by omega))⟩

/-- Upper bound: every triple is reached by a word of length exactly `ℓ(g)`. -/
theorem upper : ∀ n : Nat, ∀ g : G, ell g = n → Reach g n := by
  intro n
  induction n with
  | zero =>
    intro g hg
    by_cases h1 : g = one
    · exact ⟨[], by rw [h1]; rfl, rfl⟩
    · obtain ⟨γ, hγ⟩ := descent g h1
      omega
  | succ n ih =>
    intro g hg
    by_cases h1 : g = one
    · rw [h1, ell_one] at hg; omega
    · obtain ⟨γ, hγ⟩ := descent g h1
      obtain ⟨w, hw, hl⟩ := ih (act g γ) (by omega)
      refine ⟨w ++ [γ.inv], ?_, ?_⟩
      · rw [eval_append, hw, act_inv]
      · simp [hl]

theorem exists_word (g : G) : ∃ w : List Gen, eval w = g ∧ w.length = ell g :=
  upper (ell g) g rfl

/-- **Theorem `thm:metric`.** The word length of every element equals `ℓ`. -/
theorem wordLength_eq_ell (g : G) : wordLength g = ell g := by
  have hR : Reach g (ell g) := exists_word g
  obtain ⟨hW, hmin⟩ := wordLength_spec hR
  obtain ⟨w, hw, hl⟩ := hW
  have h1 : ell g ≤ wordLength g := by
    rw [← hl, ← hw]; exact ell_le_length w
  have h2 : wordLength g ≤ ell g := by
    by_cases h : wordLength g ≤ ell g
    · exact h
    · exact absurd hR (hmin _ (by omega))
  omega

/-- `thm:metric`, unpacked: a word of length `ℓ(g)` exists, no shorter word exists,
and `wordLength` is that minimum. -/
theorem metric (g : G) :
    wordLength g = ell g ∧ (∃ w : List Gen, eval w = g ∧ w.length = ell g) ∧
    ∀ w : List Gen, eval w = g → ell g ≤ w.length :=
  ⟨wordLength_eq_ell g, exists_word g, fun w hw => hw ▸ ell_le_length w⟩

/-! ## Part 5. Agreement with composition of affine maps over `Z[t, t⁻¹]` -/

/-- the affine map `z ↦ (±1) t^k z + P(t)`; Laurent polynomials as coefficient functions -/
structure Aff where
  s : Bool
  k : Int
  P : Int → Int

/-- action on a Laurent polynomial `z` (coefficient of `t^m`) -/
def Aff.apply (A : Aff) (z : Int → Int) : Int → Int := fun m => sg A.s * z (m - A.k) + A.P m

def Aff.comp (A B : Aff) : Aff := ⟨A.s == B.s, A.k + B.k, fun m => sg A.s * B.P (m - A.k) + A.P m⟩

def Aff.id : Aff := ⟨true, 0, fun _ => 0⟩

theorem Aff.ext' {A B : Aff} (hs : A.s = B.s) (hk : A.k = B.k) (hP : ∀ m, A.P m = B.P m) :
    A = B := by
  cases A; cases B
  simp only [Aff.mk.injEq]
  exact ⟨hs, hk, funext hP⟩

/-- `Aff.comp` is composition of maps. -/
theorem Aff.apply_comp (A B : Aff) (z : Int → Int) :
    (A.comp B).apply z = A.apply (B.apply z) := by
  funext m
  show sg (A.s == B.s) * z (m - (A.k + B.k)) + (sg A.s * B.P (m - A.k) + A.P m)
    = sg A.s * (sg B.s * z (m - A.k - B.k) + B.P (m - A.k)) + A.P m
  rw [Int.sub_sub]
  cases A.s <;> cases B.s <;> simp [sg] <;> omega

/-- `a : z ↦ t z + 1 - t`, `a⁻¹ : z ↦ t⁻¹ z + 1 - t⁻¹`, `ν : z ↦ -z` -/
def affGen : Gen → Aff
  | .a => ⟨true, 1, fun m => if m = 0 then 1 else if m = 1 then -1 else 0⟩
  | .ai => ⟨true, -1, fun m => if m = 0 then 1 else if m = -1 then -1 else 0⟩
  | .nu => ⟨false, 0, fun _ => 0⟩

def evalAff (w : List Gen) : Aff := w.foldl (fun A γ => A.comp (affGen γ)) Aff.id

/-- `(s,k,φ) ↦ (z ↦ s t^k z + Σ x_j (t^j - t^{j+1}))` -/
def Phi (g : G) : Aff := ⟨g.s, g.k, fun m => xf g m - xf g (m - 1)⟩

theorem Phi_act (g : G) (γ : Gen) : Phi (act g γ) = (Phi g).comp (affGen γ) := by
  cases γ
  · apply Aff.ext'
    · show g.s = (g.s == true); cases g.s <;> rfl
    · rfl
    · intro m
      show xf (actA g) m - xf (actA g) (m - 1)
        = sg g.s * (if m - g.k = 0 then 1 else if m - g.k = 1 then -1 else 0)
          + (xf g m - xf g (m - 1))
      rw [xf_actA, xf_actA]
      rcases sg_cases g.s with h | h <;> rw [h] <;> (repeat' split) <;> omega
  · apply Aff.ext'
    · show g.s = (g.s == true); cases g.s <;> rfl
    · show g.k - 1 = g.k + -1; omega
    · intro m
      show xf (actAi g) m - xf (actAi g) (m - 1)
        = sg g.s * (if m - g.k = 0 then 1 else if m - g.k = -1 then -1 else 0)
          + (xf g m - xf g (m - 1))
      rw [xf_actAi, xf_actAi]
      rcases sg_cases g.s with h | h <;> rw [h] <;> (repeat' split) <;> omega
  · apply Aff.ext'
    · show (!g.s) = (g.s == false); cases g.s <;> rfl
    · show g.k = g.k + 0; omega
    · intro m
      show xf g m - xf g (m - 1) = sg g.s * 0 + (xf g m - xf g (m - 1))
      omega

theorem Phi_one : Phi one = Aff.id := by
  refine Aff.ext' ?_ ?_ ?_
  · rfl
  · rfl
  intro m
  show xf one m - xf one (m - 1) = 0
  rw [xf_one, xf_one]; rfl

theorem Phi_foldl (w : List Gen) : ∀ (g : G) (A : Aff), Phi g = A →
    Phi (w.foldl act g) = w.foldl (fun A γ => A.comp (affGen γ)) A := by
  induction w with
  | nil => intro g A h; exact h
  | cons γ w ih =>
    intro g A h
    exact ih (act g γ) (A.comp (affGen γ)) (by rw [Phi_act, h])

theorem Phi_eval (w : List Gen) : Phi (eval w) = evalAff w :=
  Phi_foldl w one Aff.id Phi_one

theorem Phi_injective {g h : G} (e : Phi g = Phi h) : g = h := by
  have hs : g.s = h.s := congrArg Aff.s e
  have hk : g.k = h.k := congrArg Aff.k e
  have hP : ∀ m, xf g m - xf g (m - 1) = xf h m - xf h (m - 1) :=
    fun m => congrFun (congrArg Aff.P e) m
  obtain ⟨N1, h1⟩ := g.fin
  obtain ⟨N2, h2⟩ := h.fin
  have step : ∀ m : Int, ∀ n : Nat, xf g m - xf h m = xf g (m + n) - xf h (m + n) := by
    intro m n
    induction n with
    | zero => rw [show m + ((0 : Nat) : Int) = m by omega]
    | succ n ih =>
      have := hP (m + ((n + 1 : Nat) : Int))
      rw [show m + ((n + 1 : Nat) : Int) - 1 = m + (n : Int) by omega] at this
      omega
  have hx : ∀ m, xf g m = xf h m := by
    intro m
    obtain ⟨K, hK⟩ : ∃ K : Nat, K = N1 + N2 + g.k.natAbs + h.k.natAbs + m.natAbs + 1 := ⟨_, rfl⟩
    have := step m K
    rw [xf_zero g h1 (m + (K : Int)) (by omega), xf_zero h h2 (m + (K : Int)) (by omega)] at this
    omega
  apply G.ext' hs hk
  intro j
  have := hx j
  unfold xf at this
  rw [hk] at this
  omega

theorem eval_eq_iff (w : List Gen) (g : G) : eval w = g ↔ evalAff w = Phi g :=
  ⟨fun h => by rw [← h, Phi_eval], fun h => Phi_injective (by rw [Phi_eval, h])⟩

/-- `thm:metric` read in the affine group: `ℓ(g)` is the least length of a word in
`a, a⁻¹, ν` whose composite affine map is `Phi g`. -/
theorem metric_affine (g : G) :
    (∃ w : List Gen, evalAff w = Phi g ∧ w.length = ell g) ∧
    ∀ w : List Gen, evalAff w = Phi g → ell g ≤ w.length := by
  refine ⟨?_, fun w hw => ?_⟩
  · obtain ⟨w, hw, hl⟩ := exists_word g
    exact ⟨w, (eval_eq_iff w g).1 hw, hl⟩
  · exact (eval_eq_iff w g).2 hw ▸ ell_le_length w

end HTGM1

#print axioms HTGM1.wordLength_eq_ell
#print axioms HTGM1.metric
#print axioms HTGM1.metric_affine
#print axioms HTGM1.Aff.apply_comp
