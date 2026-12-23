import HTGM6
import Mathlib.Algebra.BigOperators.Finprod

/-!
# HTGM8: half sequences and the word length of `P_F` as "left weight + junction + right weight"

`Hs F`: finitely supported `u : ℕ → ℤ × F` (trivial value `(0, 1)`).  An element of `P_F` with marker `k ≥ 0` is
`build θ k l u`: mode `θ`, right half `u_i = (φ_i, h_i)`, left half `l_i = (φ_{-1-i}, h_{-1-i})`.

* `ellL_build`: `ellL (build θ k l u) = B l + |u_0 - l_0 - 1 + [k=0] θ| + R θ k u`.
* `Bcons_ne`, `Bcons_triv`, `R_zero`, `R_succ`: the one-edge recursions of the weights `B` and `R`.
* `build_inj`, `build_surj`: `build` is injective, with image the elements with `k ≥ 0`.
-/

namespace HTGM8

open HTGM1 HTGM4 HTGM6 Classical

/-! ### Two-sided sums -/

theorem sumWin_two (f g : ℤ → ℕ) : ∀ K : ℕ, sumWin f K + sumWin g K + g K =
    g 0 + ∑ i ∈ Finset.range K, (f i + g ((i : ℤ) + 1)) +
      ∑ i ∈ Finset.range K, (f (-1 - (i : ℤ)) + g (-1 - (i : ℤ))) := by
  intro K
  induction K with
  | zero => simp [sumWin]
  | succ K ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have e1 : ((K + 1 : ℕ) : ℤ) = (K : ℤ) + 1 := by omega
    have e2 : -(K : ℤ) - 1 = -1 - (K : ℤ) := by omega
    simp only [sumWin]
    rw [e1, e2]
    omega

theorem two_sided {f g : ℤ → ℕ} {N M : ℕ} (hf : SuppNat f N) (hg : SuppNat g M) :
    fsum f + fsum g = g 0 + ∑ᶠ i : ℕ, (f i + g ((i : ℤ) + 1)) +
      ∑ᶠ i : ℕ, (f (-1 - (i : ℤ)) + g (-1 - (i : ℤ))) := by
  have s1 : (Function.support fun i : ℕ => f i + g ((i : ℤ) + 1)) ⊆ ↑(Finset.range (N + M + 1)) := by
    intro i hi
    rw [Function.mem_support] at hi
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hcon
    apply hi
    show f i + g ((i : ℤ) + 1) = 0
    rw [hf (i : ℤ) (by omega), hg ((i : ℤ) + 1) (by omega)]
  have s2 : (Function.support fun i : ℕ => f (-1 - (i : ℤ)) + g (-1 - (i : ℤ))) ⊆
      ↑(Finset.range (N + M + 1)) := by
    intro i hi
    rw [Function.mem_support] at hi
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hcon
    apply hi
    show f (-1 - (i : ℤ)) + g (-1 - (i : ℤ)) = 0
    rw [hf (-1 - (i : ℤ)) (by omega), hg (-1 - (i : ℤ)) (by omega)]
  rw [finsum_eq_sum_of_support_subset _ s1, finsum_eq_sum_of_support_subset _ s2,
    fsum_eq (hf.mono (show N ≤ N + M + 1 by omega)), fsum_eq (hg.mono (show M ≤ N + M + 1 by omega))]
  have h := sumWin_two f g (N + M + 1)
  rw [hg ((N + M + 1 : ℕ) : ℤ) (by omega)] at h
  omega

theorem nsum_succ {f : ℕ → ℕ} {N : ℕ} (h : ∀ i, N ≤ i → f i = 0) :
    ∑ᶠ i, f i = f 0 + ∑ᶠ i, f (i + 1) := by
  have s1 : Function.support f ⊆ ↑(Finset.range (N + 1)) := by
    intro i hi
    rw [Function.mem_support] at hi
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hcon
    exact hi (h i (by omega))
  have s2 : (Function.support fun i => f (i + 1)) ⊆ ↑(Finset.range N) := by
    intro i hi
    rw [Function.mem_support] at hi
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hcon
    exact hi (h (i + 1) (by omega))
  rw [finsum_eq_sum_of_support_subset _ s1, finsum_eq_sum_of_support_subset _ s2,
    Finset.sum_range_succ', add_comm]

/-! ### Half sequences -/

variable {F : Type} [Group F]

/-- finitely supported half sequences -/
abbrev Hs (F : Type) [Group F] : Type := {u : ℕ → ℤ × F // ∃ N : ℕ, ∀ i, N ≤ i → u i = (0, 1)}

def trivH : Hs F := ⟨fun _ => (0, 1), ⟨0, fun _ _ => rfl⟩⟩

def hd (u : Hs F) : ℤ := (u.1 0).1

def cons (x : ℤ × F) (u : Hs F) : Hs F := ⟨fun i => match i with | 0 => x | i + 1 => u.1 i, by
  obtain ⟨N, hN⟩ := u.2
  refine ⟨N + 1, fun i hi => ?_⟩
  cases i with
  | zero => omega
  | succ i => exact hN i (by omega)⟩

def tail (u : Hs F) : Hs F := ⟨fun i => u.1 (i + 1), by
  obtain ⟨N, hN⟩ := u.2
  exact ⟨N, fun i hi => hN (i + 1) (by omega)⟩⟩

theorem cons_tail (u : Hs F) : cons (u.1 0) (tail u) = u :=
  Subtype.ext (funext fun i => by cases i <;> rfl)

def consEquiv : (ℤ × F) × Hs F ≃ Hs F where
  toFun p := cons p.1 p.2
  invFun u := (u.1 0, tail u)
  left_inv _ := rfl
  right_inv u := cons_tail u

theorem cons_triv : cons ((0 : ℤ), (1 : F)) trivH = trivH :=
  Subtype.ext (funext fun i => by cases i <;> rfl)

/-- some entry at or after `i` is nontrivial -/
def live (u : ℕ → ℤ × F) (i : ℕ) : Prop := ∃ j, i ≤ j ∧ u j ≠ (0, 1)

/-- `w(2a)`: `2` for `a = 0`, else `2|a|` -/
def dB (a : ℤ) : ℕ := if a = 0 then 2 else 2 * a.natAbs

def b2i (θ : Bool) : ℤ := bif θ then 1 else 0

noncomputable def bt (u : ℕ → ℤ × F) (i : ℕ) : ℕ :=
  (if live u i then dB (u i).1 else 0) + ((u (i + 1)).1 - (u i).1).natAbs

noncomputable def rt (θ : Bool) (k : ℕ) (u : ℕ → ℤ × F) (i : ℕ) : ℕ :=
  (if i < k then (2 * (u i).1 - 1).natAbs else if live u i then dB (u i).1 else 0) +
    ((u (i + 1)).1 - (u i).1 + (if i + 1 = k then b2i θ else 0)).natAbs

/-- weight of a half without travel -/
noncomputable def B (u : Hs F) : ℕ := ∑ᶠ i, bt u.1 i

/-- weight of the right half with travel over `[0, k)` and mode `θ` -/
noncomputable def R (θ : Bool) (k : ℕ) (u : Hs F) : ℕ := ∑ᶠ i, rt θ k u.1 i

theorem live_triv {u : ℕ → ℤ × F} {N i : ℕ} (hN : ∀ i, N ≤ i → u i = (0, 1)) (hi : N ≤ i) :
    ¬ live u i := fun ⟨j, hj, h⟩ => h (hN j (by omega))

theorem bt_zero {u : ℕ → ℤ × F} {N i : ℕ} (hN : ∀ i, N ≤ i → u i = (0, 1)) (hi : N ≤ i) :
    bt u i = 0 := by
  unfold bt
  rw [if_neg (live_triv hN hi), hN i hi, hN (i + 1) (by omega)]
  simp

theorem rt_zero {θ : Bool} {k : ℕ} {u : ℕ → ℤ × F} {N i : ℕ} (hN : ∀ i, N ≤ i → u i = (0, 1))
    (hi : N ≤ i) (hk : k ≤ i) : rt θ k u i = 0 := by
  unfold rt
  rw [if_neg (show ¬ i < k by omega), if_neg (live_triv hN hi), if_neg (show ¬ i + 1 = k by omega),
    hN i hi, hN (i + 1) (by omega)]
  simp

theorem B_triv : B (trivH : Hs F) = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun i => bt_zero (N := 0) (fun _ _ => rfl) (Nat.zero_le i)

theorem live_cons_succ (x : ℤ × F) (u : Hs F) (i : ℕ) : live (cons x u).1 (i + 1) ↔ live u.1 i := by
  constructor
  · rintro ⟨j, hj, h⟩
    cases j with
    | zero => omega
    | succ j => exact ⟨j, by omega, h⟩
  · rintro ⟨j, hj, h⟩
    exact ⟨j + 1, by omega, h⟩

theorem live_cons_zero (x : ℤ × F) (u : Hs F) : live (cons x u).1 0 ↔ ¬ (x = (0, 1) ∧ u = trivH) := by
  constructor
  · rintro ⟨j, _, h⟩ ⟨hx, hu⟩
    subst hu
    cases j with
    | zero => exact h hx
    | succ j => exact h rfl
  · intro hne
    by_contra hnl
    apply hne
    constructor
    · by_contra hx
      exact hnl ⟨0, le_refl 0, hx⟩
    · exact Subtype.ext (funext fun j => by
        by_contra hj
        exact hnl ⟨j + 1, by omega, hj⟩)

theorem bt_cons_succ (x : ℤ × F) (u : Hs F) (i : ℕ) : bt (cons x u).1 (i + 1) = bt u.1 i := by
  show (if live (cons x u).1 (i + 1) then dB (u.1 i).1 else 0) + ((u.1 (i + 1)).1 - (u.1 i).1).natAbs =
    (if live u.1 i then dB (u.1 i).1 else 0) + ((u.1 (i + 1)).1 - (u.1 i).1).natAbs
  rw [if_congr (live_cons_succ x u i) rfl rfl]

theorem Bcons_ne {x : ℤ × F} {u : Hs F} (h : ¬ (x = (0, 1) ∧ u = trivH)) :
    B (cons x u) = dB x.1 + (hd u - x.1).natAbs + B u := by
  obtain ⟨N, hN⟩ := (cons x u).2
  have h1 := nsum_succ (f := bt (cons x u).1) (N := N) (fun i hi => bt_zero hN hi)
  have e : (fun i => bt (cons x u).1 (i + 1)) = bt u.1 := funext (bt_cons_succ x u)
  have e0 : bt (cons x u).1 0 = dB x.1 + (hd u - x.1).natAbs := by
    show (if live (cons x u).1 0 then dB x.1 else 0) + ((u.1 0).1 - x.1).natAbs = _
    rw [if_pos ((live_cons_zero x u).2 h)]
    rfl
  show ∑ᶠ i, bt (cons x u).1 i = dB x.1 + (hd u - x.1).natAbs + ∑ᶠ i, bt u.1 i
  rw [h1, e, e0]

theorem Bcons_triv : B (cons ((0 : ℤ), (1 : F)) trivH) = 0 := by rw [cons_triv, B_triv]

theorem R_zero (θ : Bool) (u : Hs F) : R θ 0 u = B u :=
  congrArg finsum (funext fun i => by
    show (if i < 0 then (2 * (u.1 i).1 - 1).natAbs else if live u.1 i then dB (u.1 i).1 else 0) +
      ((u.1 (i + 1)).1 - (u.1 i).1 + (if i + 1 = 0 then b2i θ else 0)).natAbs = bt u.1 i
    rw [if_neg (Nat.not_lt_zero i), if_neg (Nat.succ_ne_zero i), Int.add_zero]
    rfl)

theorem rt_cons_succ (θ : Bool) (k : ℕ) (x : ℤ × F) (u : Hs F) (i : ℕ) :
    rt θ (k + 1) (cons x u).1 (i + 1) = rt θ k u.1 i := by
  show (if i + 1 < k + 1 then (2 * (u.1 i).1 - 1).natAbs
      else if live (cons x u).1 (i + 1) then dB (u.1 i).1 else 0) +
      ((u.1 (i + 1)).1 - (u.1 i).1 + (if i + 1 + 1 = k + 1 then b2i θ else 0)).natAbs =
    (if i < k then (2 * (u.1 i).1 - 1).natAbs else if live u.1 i then dB (u.1 i).1 else 0) +
      ((u.1 (i + 1)).1 - (u.1 i).1 + (if i + 1 = k then b2i θ else 0)).natAbs
  rw [if_congr (show i + 1 < k + 1 ↔ i < k by omega) rfl (if_congr (live_cons_succ x u i) rfl rfl),
    if_congr (show i + 1 + 1 = k + 1 ↔ i + 1 = k by omega) rfl rfl]

theorem R_succ (θ : Bool) (k : ℕ) (x : ℤ × F) (u : Hs F) : R θ (k + 1) (cons x u) =
    (2 * x.1 - 1).natAbs + (hd u - x.1 + (if k = 0 then b2i θ else 0)).natAbs + R θ k u := by
  obtain ⟨N, hN⟩ := (cons x u).2
  have h1 := nsum_succ (f := rt θ (k + 1) (cons x u).1) (N := N + k + 1)
    (fun i hi => rt_zero hN (by omega) (by omega))
  have e : (fun i => rt θ (k + 1) (cons x u).1 (i + 1)) = rt θ k u.1 := funext (rt_cons_succ θ k x u)
  have e0 : rt θ (k + 1) (cons x u).1 0 =
      (2 * x.1 - 1).natAbs + (hd u - x.1 + (if k = 0 then b2i θ else 0)).natAbs := by
    show (if 0 < k + 1 then (2 * x.1 - 1).natAbs else if live (cons x u).1 0 then dB x.1 else 0) +
      ((u.1 0).1 - x.1 + (if 0 + 1 = k + 1 then b2i θ else 0)).natAbs = _
    rw [if_pos (Nat.succ_pos k), if_congr (show 0 + 1 = k + 1 ↔ k = 0 by omega) rfl rfl]
    rfl
  show ∑ᶠ i, rt θ (k + 1) (cons x u).1 i = _ + ∑ᶠ i, rt θ k u.1 i
  rw [h1, e, e0]

/-! ### Elements with `k ≥ 0` -/

/-- the element with mode `θ`, marker `k ≥ 0`, left half `l` and right half `u` -/
def build (θ : Bool) (k : ℕ) (l u : Hs F) : PL F where
  g := ⟨θ, (k : ℤ), fun j => if 0 ≤ j then (u.1 j.toNat).1 else (l.1 (-1 - j).toNat).1, by
    obtain ⟨N, hN⟩ := u.2
    obtain ⟨M, hM⟩ := l.2
    refine ⟨N + M + 1, fun j hj => ?_⟩
    show (if 0 ≤ j then (u.1 j.toNat).1 else (l.1 (-1 - j).toNat).1) = 0
    by_cases h : 0 ≤ j
    · rw [if_pos h, hN j.toNat (by omega)]
    · rw [if_neg h, hM (-1 - j).toNat (by omega)]⟩
  h := fun j => if 0 ≤ j then (u.1 j.toNat).2 else (l.1 (-1 - j).toNat).2
  fin := by
    obtain ⟨N, hN⟩ := u.2
    obtain ⟨M, hM⟩ := l.2
    refine ⟨N + M + 1, fun j hj => ?_⟩
    show (if 0 ≤ j then (u.1 j.toNat).2 else (l.1 (-1 - j).toNat).2) = 1
    by_cases h : 0 ≤ j
    · rw [if_pos h, hN j.toNat (by omega)]
    · rw [if_neg h, hM (-1 - j).toNat (by omega)]

variable (θ : Bool) (k : ℕ) (l u : Hs F)

theorem build_φ_nat (m : ℕ) (j : ℤ) (hj : j = m) : (build θ k l u).g.φ j = (u.1 m).1 := by
  subst hj
  show (if 0 ≤ (m : ℤ) then (u.1 (m : ℤ).toNat).1 else (l.1 (-1 - (m : ℤ)).toNat).1) = _
  rw [if_pos (by omega), show ((m : ℤ)).toNat = m by omega]

theorem build_φ_neg (m : ℕ) (j : ℤ) (hj : j = -1 - m) : (build θ k l u).g.φ j = (l.1 m).1 := by
  subst hj
  show (if 0 ≤ -1 - (m : ℤ) then _ else (l.1 (-1 - (-1 - (m : ℤ))).toNat).1) = _
  rw [if_neg (by omega), show (-1 - (-1 - (m : ℤ))).toNat = m by omega]

theorem build_h_nat (m : ℕ) (j : ℤ) (hj : j = m) : (build θ k l u).h j = (u.1 m).2 := by
  subst hj
  show (if 0 ≤ (m : ℤ) then (u.1 (m : ℤ).toNat).2 else (l.1 (-1 - (m : ℤ)).toNat).2) = _
  rw [if_pos (by omega), show ((m : ℤ)).toNat = m by omega]

theorem build_h_neg (m : ℕ) (j : ℤ) (hj : j = -1 - m) : (build θ k l u).h j = (l.1 m).2 := by
  subst hj
  show (if 0 ≤ -1 - (m : ℤ) then _ else (l.1 (-1 - (-1 - (m : ℤ))).toNat).2) = _
  rw [if_neg (by omega), show (-1 - (-1 - (m : ℤ))).toNat = m by omega]

theorem build_inj {θ θ' : Bool} {k k' : ℕ} {l l' u u' : Hs F}
    (h : build θ k l u = build θ' k' l' u') : θ = θ' ∧ k = k' ∧ l = l' ∧ u = u' := by
  have hg := congrArg PL.g h
  have hs : θ = θ' := congrArg G.s hg
  have hk : (k : ℤ) = k' := congrArg G.k hg
  have hφ : ∀ j, (build θ k l u).g.φ j = (build θ' k' l' u').g.φ j := fun j => by rw [h]
  have hh : ∀ j, (build θ k l u).h j = (build θ' k' l' u').h j := fun j => by rw [h]
  refine ⟨hs, by omega, Subtype.ext (funext fun m => Prod.ext ?_ ?_),
    Subtype.ext (funext fun m => Prod.ext ?_ ?_)⟩
  · have := hφ (-1 - m)
    rwa [build_φ_neg θ k l u m _ rfl, build_φ_neg θ' k' l' u' m _ rfl] at this
  · have := hh (-1 - m)
    rwa [build_h_neg θ k l u m _ rfl, build_h_neg θ' k' l' u' m _ rfl] at this
  · have := hφ m
    rwa [build_φ_nat θ k l u m _ rfl, build_φ_nat θ' k' l' u' m _ rfl] at this
  · have := hh m
    rwa [build_h_nat θ k l u m _ rfl, build_h_nat θ' k' l' u' m _ rfl] at this

/-- right half of an element -/
def rgt (p : PL F) : Hs F := ⟨fun i => (p.g.φ i, p.h i), by
  obtain ⟨N, hN⟩ := p.g.fin
  obtain ⟨M, hM⟩ := p.fin
  exact ⟨N + M, fun i hi => Prod.ext (hN (i : ℤ) (by omega)) (hM (i : ℤ) (by omega))⟩⟩

/-- left half of an element -/
def lft (p : PL F) : Hs F := ⟨fun i => (p.g.φ (-1 - i), p.h (-1 - i)), by
  obtain ⟨N, hN⟩ := p.g.fin
  obtain ⟨M, hM⟩ := p.fin
  exact ⟨N + M, fun i hi => Prod.ext (hN (-1 - (i : ℤ)) (by omega)) (hM (-1 - (i : ℤ)) (by omega))⟩⟩

theorem build_surj (p : PL F) (hk : 0 ≤ p.g.k) : build p.g.s p.g.k.toNat (lft p) (rgt p) = p := by
  refine PL.ext' (G.ext' rfl ?_ (fun j => ?_)) (fun j => ?_)
  · show ((p.g.k.toNat : ℕ) : ℤ) = p.g.k
    omega
  · show (if 0 ≤ j then p.g.φ ((j.toNat : ℕ) : ℤ) else p.g.φ (-1 - (((-1 - j).toNat : ℕ) : ℤ))) = p.g.φ j
    by_cases h : 0 ≤ j
    · rw [if_pos h, show ((j.toNat : ℕ) : ℤ) = j by omega]
    · rw [if_neg h, show -1 - (((-1 - j).toNat : ℕ) : ℤ) = j by omega]
  · show (if 0 ≤ j then p.h ((j.toNat : ℕ) : ℤ) else p.h (-1 - (((-1 - j).toNat : ℕ) : ℤ))) = p.h j
    by_cases h : 0 ≤ j
    · rw [if_pos h, show ((j.toNat : ℕ) : ℤ) = j by omega]
    · rw [if_neg h, show -1 - (((-1 - j).toNat : ℕ) : ℤ) = j by omega]

end HTGM8
