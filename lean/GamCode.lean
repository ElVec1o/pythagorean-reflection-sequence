/-
GamCode.lean  --  core Lean 4 (v4.13.0); imports `GamLengthH`, `GamEnum`.

gamma.tex, Proposition `prop:rational`, step "Counting", the bijection behind the sum: an element
g = (+1, k, x) of Γ⁺ is the same thing as a valid code (A, B) of `GamEnum` (A = the lamps of the
hull edges 0, 1, 2, … to the right of the vertex 0, B = those of the edges -1, -2, … to the left),
and under this identification E(g) = cost A + cost B.

  `decode p` : the triple with s = +1, k = (number of leading odd lamps of A) − (same for B),
               lamps x_j = A[j] (j ≥ 0), x_{-1-i} = B[i], zero elsewhere;
  `xf_decode`     : the lamp values of `decode p` are those of the code (parity x_j ≡ τ_j holds);
  `inHull_decode` : the hull of `decode p` is exactly the edges −|B| ≤ j < |A|;
  `E_decode`      : E(decode p) = cost A + cost B;
  `decode_inj`    : decode is injective on valid codes;
  `encode`        : every g with s = +1 is `decode p` for a valid code p.
No `sorry`, no `native_decide`, no new axioms.
-/
import GamLengthH
import GamEnum

namespace GamCode

open GammaMetric GamModel GamLengthH GamEnum
open GamSeries (pc pc_deg)

/-! ## list facts -/

/-- number of leading odd entries -/
def opl : List Int → Nat
  | [] => 0
  | y :: l => if y % 2 = 1 then opl l + 1 else 0

theorem tail_even : ∀ (l : List Int), isTail l → ∀ i, pc l i % 2 = 0
  | [], _, i => rfl
  | y :: l, h, i => by
    rcases h with h | h
    · exact List.noConfusion h
    rcases h with ⟨hy, _, hl⟩ | ⟨hy, hl⟩
    · cases i with
      | zero => exact hy
      | succ i =>
        rcases hl with hl | hl
        · subst hl; rfl
        · exact tail_even l (Or.inr hl) i
    · cases i with
      | zero => subst hy; rfl
      | succ i => exact tail_even l (Or.inr hl) i

theorem tail_opl {l : List Int} (h : isTail l) : opl l = 0 := by
  cases l with
  | nil => rfl
  | cons y r =>
    have := tail_even _ h 0
    show (if y % 2 = 1 then opl r + 1 else 0) = 0
    rw [if_neg (by show ¬ pc (y :: r) 0 % 2 = 1; omega)]

theorem side_par : ∀ (l : List Int), isSide l → ∀ i, (pc l i % 2 = 1 ↔ i < opl l)
  | [], _, i => by simp [pc, opl]
  | y :: l, h, i => by
    rcases h with h | h
    · rw [tail_opl h]; have := tail_even _ h i; omega
    · obtain ⟨hy, hl⟩ := h
      have e : opl (y :: l) = opl l + 1 := by show (if y % 2 = 1 then _ else _) = _; rw [if_pos hy]
      rw [e]
      cases i with
      | zero => show y % 2 = 1 ↔ _; omega
      | succ i =>
        have := side_par l hl i
        show pc l i % 2 = 1 ↔ _; omega

theorem side_opl_le : ∀ (l : List Int), isSide l → opl l ≤ l.length
  | [], _ => Nat.le_refl _
  | y :: l, h => by
    rcases h with h | h
    · rw [tail_opl h]; exact Nat.zero_le _
    · obtain ⟨hy, hl⟩ := h
      have e : opl (y :: l) = opl l + 1 := by show (if y % 2 = 1 then _ else _) = _; rw [if_pos hy]
      rw [e, List.length_cons]
      have := side_opl_le l hl
      omega

theorem nt_last : ∀ (l : List Int), isNT l → pc l (l.length - 1) ≠ 0
  | [], h => h.elim
  | [y], h => by
    rcases h with ⟨_, hy, _⟩ | ⟨_, h⟩
    · exact hy
    · exact h.elim
  | y :: z :: l, h => by
    have hl : isNT (z :: l) := by
      rcases h with ⟨_, _, h | h⟩ | ⟨_, h⟩
      · exact List.noConfusion h
      · exact h
      · exact h
    have := nt_last (z :: l) hl
    show pc (z :: l) ((z :: l).length - 1) ≠ 0
    exact this

theorem side_last : ∀ (l : List Int), isSide l → l ≠ [] → pc l (l.length - 1) ≠ 0
  | [], _, h => absurd rfl h
  | y :: l, h, _ => by
    rcases h with h | h
    · rcases h with h | h
      · exact List.noConfusion h
      · exact nt_last _ h
    · obtain ⟨hy, hl⟩ := h
      cases l with
      | nil => show y ≠ 0; omega
      | cons z r =>
        have := side_last (z :: r) hl (fun e => List.noConfusion e)
        exact this

theorem pc_ext : ∀ (l l' : List Int), l.length = l'.length → (∀ i, pc l i = pc l' i) → l = l'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | y :: l, y' :: l', h, H => by
    have e0 := H 0
    have e : l = l' := pc_ext l l' (by simpa using h) (fun i => H (i + 1))
    change y = y' at e0
    rw [e0, e]

theorem side_ext {l l' : List Int} (h : isSide l) (h' : isSide l') (H : ∀ i, pc l i = pc l' i) :
    l = l' := by
  apply pc_ext l l' _ H
  by_cases e : l.length = l'.length
  · exact e
  exfalso
  rcases Nat.lt_or_gt_of_ne e with lt | gt
  · have := side_last l' h' (by intro e'; subst e'; simp at lt)
    rw [← H, pc_deg l _ (by omega)] at this
    exact this rfl
  · have := side_last l h (by intro e'; subst e'; simp at gt)
    rw [H, pc_deg l' _ (by omega)] at this
    exact this rfl

/-- converse: shape from pointwise data -/
theorem side_of : ∀ (l : List Int) (m : Nat), m ≤ l.length →
    (∀ i, i < l.length → (pc l i % 2 = 1 ↔ i < m)) → (l ≠ [] → pc l (l.length - 1) ≠ 0) →
    (m = 0 → isTail l) ∧ (0 < m → isSP l) ∧ opl l = m
  | [], m, hm, _, _ => by
    simp at hm; subst hm
    exact ⟨fun _ => Or.inl rfl, fun h => absurd h (Nat.lt_irrefl 0), rfl⟩
  | y :: r, m, hm, hp, hl => by
    have hy := hp 0 (by simp)
    change y % 2 = 1 ↔ 0 < m at hy
    by_cases m0 : m = 0
    · subst m0
      have hr := side_of r 0 (Nat.zero_le _)
        (fun i hi => by
          have := hp (i + 1) (by simp; omega)
          change pc r i % 2 = 1 ↔ i + 1 < 0 at this; omega)
        (fun hne => by
          have := hl (fun e => List.noConfusion e)
          cases r with
          | nil => exact absurd rfl hne
          | cons z r' => exact this)
      have hev : y % 2 = 0 := by omega
      refine ⟨fun _ => Or.inr ?_, fun h => absurd h (Nat.lt_irrefl 0), ?_⟩
      · cases r with
        | nil =>
          have := hl (fun e => List.noConfusion e)
          exact Or.inl ⟨hev, this, Or.inl rfl⟩
        | cons z r' =>
          have hnt : isNT (z :: r') := by
            rcases hr.1 rfl with h | h
            · exact List.noConfusion h
            · exact h
          by_cases y0 : y = 0
          · exact Or.inr ⟨y0, hnt⟩
          · exact Or.inl ⟨hev, y0, Or.inr hnt⟩
      · show (if y % 2 = 1 then opl r + 1 else 0) = 0
        rw [if_neg (by omega)]
    · have hodd : y % 2 = 1 := hy.2 (by omega)
      have hr := side_of r (m - 1) (by simp at hm; omega)
        (fun i hi => by have := hp (i + 1) (by simp; omega); change pc r i % 2 = 1 ↔ _ at this; omega)
        (fun hne => by
          have := hl (fun e => List.noConfusion e)
          cases r with
          | nil => exact absurd rfl hne
          | cons z r' => exact this)
      refine ⟨fun h => absurd h m0, fun _ => ⟨hodd, ?_⟩, ?_⟩
      · by_cases m1 : m - 1 = 0
        · exact Or.inl (hr.1 m1)
        · exact Or.inr (hr.2.1 (by omega))
      · show (if y % 2 = 1 then opl r + 1 else 0) = m
        rw [if_pos hodd, hr.2.2]; omega

/-! ## decoding -/

def xOf (p : List Int × List Int) (j : Int) : Int :=
  if 0 ≤ j then pc p.1 j.toNat else pc p.2 (-j - 1).toNat

def kOf (p : List Int × List Int) : Int := (opl p.1 : Int) - (opl p.2 : Int)

def decode (p : List Int × List Int) : G where
  s := true
  k := kOf p
  φ := fun j => (xOf p j + tau (kOf p) j) / 2
  fin := by
    refine ⟨p.1.length + p.2.length + (kOf p).natAbs + 1, fun j hj => ?_⟩
    show (xOf p j + tau (kOf p) j) / 2 = 0
    have h1 : xOf p j = 0 := by
      unfold xOf; split
      · exact pc_deg _ _ (by omega)
      · exact pc_deg _ _ (by omega)
    have h2 : tau (kOf p) j = 0 := by unfold tau; (repeat' split) <;> omega
    rw [h1, h2]; rfl

theorem valid_sides {p : List Int × List Int} (hv : validCode p) : isSide p.1 ∧ isSide p.2 := by
  rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h1, Or.inl h2⟩
  · exact ⟨Or.inl h1, Or.inr h2⟩

theorem valid_opl {p : List Int × List Int} (hv : validCode p) : opl p.1 = 0 ∨ opl p.2 = 0 := by
  rcases hv with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact Or.inr (tail_opl h2)
  · exact Or.inl (tail_opl h1)

theorem xf_decode {p : List Int × List Int} (hv : validCode p) (j : Int) :
    xf (decode p) j = xOf p j := by
  obtain ⟨hA, hB⟩ := valid_sides hv
  have ho := valid_opl hv
  have hpar : (xOf p j + tau (kOf p) j) % 2 = 0 := by
    unfold xOf kOf tau
    by_cases hj : 0 ≤ j
    · rw [if_pos hj]
      have := side_par _ hA j.toNat
      (repeat' split) <;> omega
    · rw [if_neg hj]
      have := side_par _ hB (-j - 1).toNat
      (repeat' split) <;> omega
  show 2 * ((xOf p j + tau (kOf p) j) / 2) - tau (kOf p) j = xOf p j
  omega

theorem xOf_ne {p : List Int × List Int} {j : Int} (h : xOf p j ≠ 0) :
    -(p.2.length : Int) ≤ j ∧ j < p.1.length := by
  unfold xOf at h
  split at h
  · refine ⟨by omega, ?_⟩
    by_cases e : (p.1.length : Int) ≤ j
    · exact absurd (pc_deg _ _ (by omega)) h
    · omega
  · refine ⟨?_, by omega⟩
    by_cases e : j < -(p.2.length : Int)
    · exact absurd (pc_deg _ _ (by omega)) h
    · omega

theorem inHull_decode {p : List Int × List Int} (hv : validCode p) (j : Int) :
    InHull (decode p) j ↔ -(p.2.length : Int) ≤ j ∧ j < p.1.length := by
  obtain ⟨hA, hB⟩ := valid_sides hv
  have lA := side_opl_le _ hA
  have lB := side_opl_le _ hB
  have hk : (decode p).k = kOf p := rfl
  have mk : ∀ v, Mk (decode p) v → -(p.2.length : Int) ≤ v ∧ v ≤ p.1.length := by
    intro v h
    rcases h with h | h | h | h
    · omega
    · rw [hk] at h; unfold kOf at h; omega
    · rw [xf_decode hv] at h; have := xOf_ne h; omega
    · rw [xf_decode hv] at h; have := xOf_ne h; omega
  constructor
  · rintro ⟨⟨u, hu, hmu⟩, ⟨v, hv', hmv⟩⟩
    have := mk u hmu; have := mk v hmv; omega
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · by_cases hj : 0 ≤ j
      · exact ⟨0, hj, Or.inl rfl⟩
      · refine ⟨-(p.2.length : Int), h1, Or.inr (Or.inr (Or.inl ?_))⟩
        rw [xf_decode hv]
        unfold xOf
        rw [if_neg (by omega), show (-(-(p.2.length : Int)) - 1).toNat = p.2.length - 1 by omega]
        exact side_last _ hB (by intro e; rw [e] at h1; simp at h1; omega)
    · by_cases hj : j < 0
      · exact ⟨0, by omega, Or.inl rfl⟩
      · refine ⟨(p.1.length : Int), by omega, Or.inr (Or.inr (Or.inr ?_))⟩
        rw [xf_decode hv]
        unfold xOf
        rw [if_pos (by omega), show ((p.1.length : Int) - 1).toNat = p.1.length - 1 by omega]
        exact side_last _ hA (by intro e; rw [e] at h2; simp at h2; omega)

/-! ## the length of a decoded element -/

def sN (h : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sN h n + h n

theorem sN_congr {h h' : Nat → Nat} : ∀ {n}, (∀ i, i < n → h i = h' i) → sN h n = sN h' n
  | 0, _ => rfl
  | n + 1, H => by simp only [sN]; rw [sN_congr (fun i hi => H i (by omega)), H n (by omega)]

theorem sN_succ_left (h : Nat → Nat) : ∀ n, sN h (n + 1) = h 0 + sN (fun i => h (i + 1)) n
  | 0 => by simp [sN]
  | n + 1 => by
    show sN h (n + 1) + h (n + 1) = _
    rw [sN_succ_left h n]; simp only [sN]; omega

theorem sN_zero : ∀ n, sN (fun _ => 0) n = 0
  | 0 => rfl
  | n + 1 => by simp only [sN]; rw [sN_zero n]

theorem sumWin_split (f : Int → Nat) : ∀ n,
    sumWin f n = sN (fun i => f (i : Int)) n + sN (fun i => f (-(i : Int) - 1)) n
  | 0 => rfl
  | n + 1 => by
    show sumWin f n + f (n : Int) + f (-(n : Int) - 1) = _
    rw [sumWin_split f n]; simp only [sN]; omega

theorem cost_sN : ∀ (l : List Int) (N : Nat), l.length ≤ N →
    cost l = sN (fun i => if i < l.length then wt (pc l i) else 0) N
  | [], N, _ => by
    rw [sN_congr (h' := fun _ => 0) (fun i _ => by simp), sN_zero]; rfl
  | y :: l, N, hN => by
    cases N with
    | zero => simp at hN
    | succ N =>
      rw [sN_succ_left]
      simp only [cost, List.length_cons]
      rw [if_pos (by omega), cost_sN l N (by simp at hN; omega)]
      congr 1
      apply sN_congr
      intro i _
      by_cases h : i < l.length
      · rw [if_pos h, if_pos (by omega)]; rfl
      · rw [if_neg h, if_neg (by omega)]

theorem eT_decode {p : List Int × List Int} (hv : validCode p) (j : Int) :
    eT (decode p) j = if -(p.2.length : Int) ≤ j ∧ j < p.1.length then wt (xOf p j) else 0 := by
  have hH := inHull_decode hv j
  unfold eT wt
  rw [xf_decode hv]
  by_cases hin : -(p.2.length : Int) ≤ j ∧ j < p.1.length
  · rw [if_pos hin, if_pos (hH.2 hin)]
  · rw [if_neg hin, if_neg (fun h => hin (hH.1 h))]
    by_cases hx : xOf p j = 0
    · rw [if_pos hx]
    · exact absurd (xOf_ne hx) hin

theorem E_decode {p : List Int × List Int} (hv : validCode p) :
    E (decode p) = cost p.1 + cost p.2 := by
  have hsupp : SuppNat (eT (decode p)) (p.1.length + p.2.length) := by
    intro j hj
    rw [eT_decode hv, if_neg (by omega)]
  unfold E
  rw [fsum_eq hsupp, sumWin_split, cost_sN p.1 (p.1.length + p.2.length) (by omega),
    cost_sN p.2 (p.1.length + p.2.length) (by omega)]
  congr 1
  · apply sN_congr
    intro i _
    rw [eT_decode hv]
    by_cases h : i < p.1.length
    · rw [if_pos (by omega), if_pos h]
      unfold xOf; rw [if_pos (by omega)]; rfl
    · rw [if_neg (by omega), if_neg h]
  · apply sN_congr
    intro i _
    rw [eT_decode hv]
    by_cases h : i < p.2.length
    · rw [if_pos (by omega), if_pos h]
      unfold xOf; rw [if_neg (by omega), show (-(-(i : Int) - 1) - 1).toNat = i by omega]
    · rw [if_neg (by omega), if_neg h]

theorem decode_s (p : List Int × List Int) : (decode p).s = true := rfl

/-! ## injectivity -/

theorem decode_inj {p p' : List Int × List Int} (hv : validCode p) (hv' : validCode p')
    (e : decode p = decode p') : p = p' := by
  have hx : ∀ j, xOf p j = xOf p' j := fun j => by
    rw [← xf_decode hv, ← xf_decode hv', e]
  obtain ⟨hA, hB⟩ := valid_sides hv
  obtain ⟨hA', hB'⟩ := valid_sides hv'
  have e1 : p.1 = p'.1 := side_ext hA hA' (fun i => by
    have := hx (i : Int)
    unfold xOf at this
    rw [if_pos (by omega), if_pos (by omega), show ((i : Int)).toNat = i by omega] at this
    exact this)
  have e2 : p.2 = p'.2 := side_ext hB hB' (fun i => by
    have := hx (-(i : Int) - 1)
    unfold xOf at this
    rw [if_neg (by omega), if_neg (by omega), show (-(-(i : Int) - 1) - 1).toNat = i by omega]
      at this
    exact this)
  cases p; cases p'
  simp only at e1 e2
  rw [e1, e2]

/-! ## encoding -/

def lnz (f : Nat → Int) : Nat → Nat
  | 0 => 0
  | n + 1 => if f n ≠ 0 then n + 1 else lnz f n

theorem lnz_le (f : Nat → Int) : ∀ n, lnz f n ≤ n
  | 0 => Nat.le_refl _
  | n + 1 => by
    simp only [lnz]; split
    · omega
    · have := lnz_le f n; omega

theorem lnz_zero (f : Nat → Int) : ∀ n i, lnz f n ≤ i → i < n → f i = 0
  | 0, i, _, h => absurd h (Nat.not_lt_zero i)
  | n + 1, i, h1, h2 => by
    simp only [lnz] at h1
    split at h1
    · omega
    · by_cases e : i = n
      · subst e; omega
      · exact lnz_zero f n i h1 (by omega)

theorem lnz_last (f : Nat → Int) : ∀ n, 0 < lnz f n → f (lnz f n - 1) ≠ 0
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | n + 1, h => by
    simp only [lnz] at h ⊢
    split
    · rename_i hn; simpa using hn
    · rename_i hn; rw [if_neg hn] at h; exact lnz_last f n h

def bl (f : Nat → Int) : Nat → Nat → List Int
  | _, 0 => []
  | s, L + 1 => f s :: bl f (s + 1) L

theorem bl_length (f : Nat → Int) : ∀ s L, (bl f s L).length = L
  | _, 0 => rfl
  | s, L + 1 => by simp only [bl, List.length_cons]; rw [bl_length f (s + 1) L]

theorem pc_bl (f : Nat → Int) : ∀ s L i, pc (bl f s L) i = if i < L then f (s + i) else 0
  | _, 0, i => by simp [bl, pc]
  | s, L + 1, 0 => by simp [bl, pc]
  | s, L + 1, i + 1 => by
    show pc (bl f (s + 1) L) i = _
    rw [pc_bl f (s + 1) L i]
    by_cases h : i < L
    · rw [if_pos h, if_pos (by omega), show s + 1 + i = s + (i + 1) by omega]
    · rw [if_neg h, if_neg (by omega)]

/-- the list of values `f 0, …, f (L-1)` with `L` the last non-zero position below `M`;
it reproduces `f` everywhere if `f` vanishes from `M` on -/
theorem trim_spec (f : Nat → Int) (M : Nat) (hM : ∀ i, M ≤ i → f i = 0) :
    let l := bl f 0 (lnz f M)
    (∀ i, pc l i = f i) ∧ (l ≠ [] → pc l (l.length - 1) ≠ 0) ∧
    (∀ i, f i ≠ 0 → i < l.length) := by
  intro l
  have hpc : ∀ i, pc l i = f i := by
    intro i
    show pc (bl f 0 (lnz f M)) i = f i
    rw [pc_bl]
    by_cases h : i < lnz f M
    · rw [if_pos h, Nat.zero_add]
    · rw [if_neg h]
      by_cases h2 : i < M
      · exact (lnz_zero f M i (by omega) h2).symm
      · exact (hM i (by omega)).symm
  refine ⟨hpc, fun hne => ?_, fun i hi => ?_⟩
  · have hlen : l.length = lnz f M := bl_length f 0 _
    rw [hpc, hlen]
    apply lnz_last
    rw [← hlen]
    cases hl : l with
    | nil => exact absurd hl hne
    | cons _ _ => simp
  · have hlen : l.length = lnz f M := bl_length f 0 _
    rw [hlen]
    by_cases h : i < lnz f M
    · exact h
    · exfalso
      by_cases h2 : i < M
      · exact hi (lnz_zero f M i (by omega) h2)
      · exact hi (hM i (by omega))

theorem encode (g : G) (hs : g.s = true) : ∃ p, validCode p ∧ decode p = g := by
  obtain ⟨N, hN⟩ := g.fin
  let M := N + g.k.natAbs + 1
  let fA : Nat → Int := fun i => xf g (i : Int)
  let fB : Nat → Int := fun i => xf g (-(i : Int) - 1)
  have zA : ∀ i, M ≤ i → fA i = 0 := fun i hi => xf_zero g hN _ (by omega)
  have zB : ∀ i, M ≤ i → fB i = 0 := fun i hi => xf_zero g hN _ (by omega)
  obtain ⟨pA, lA, nA⟩ := trim_spec fA M zA
  obtain ⟨pB, lB, nB⟩ := trim_spec fB M zB
  let A := bl fA 0 (lnz fA M)
  let B := bl fB 0 (lnz fB M)
  -- parity of the lamps: x_j ≡ τ_j
  have parA : ∀ i, (fA i % 2 = 1 ↔ (i : Int) < g.k) := by
    intro i
    show (2 * g.φ (i : Int) - tau g.k (i : Int)) % 2 = 1 ↔ _
    unfold tau; (repeat' split) <;> omega
  have parB : ∀ i, (fB i % 2 = 1 ↔ (i : Int) < -g.k) := by
    intro i
    show (2 * g.φ (-(i : Int) - 1) - tau g.k (-(i : Int) - 1)) % 2 = 1 ↔ _
    unfold tau; (repeat' split) <;> omega
  have mA : g.k.toNat ≤ A.length := by
    show g.k.toNat ≤ (bl fA 0 (lnz fA M)).length
    by_cases h : g.k.toNat = 0
    · omega
    · have := nA (g.k.toNat - 1) (by
        intro e; have := (parA (g.k.toNat - 1)).2 (by omega); rw [e] at this; exact absurd this (by decide))
      omega
  have mB : (-g.k).toNat ≤ B.length := by
    show (-g.k).toNat ≤ (bl fB 0 (lnz fB M)).length
    by_cases h : (-g.k).toNat = 0
    · omega
    · have := nB ((-g.k).toNat - 1) (by
        intro e; have := (parB ((-g.k).toNat - 1)).2 (by omega); rw [e] at this; exact absurd this (by decide))
      omega
  have sA := side_of A g.k.toNat mA (fun i _ => by rw [pA, parA]; omega) lA
  have sB := side_of B (-g.k).toNat mB (fun i _ => by rw [pB, parB]; omega) lB
  refine ⟨(A, B), ?_, ?_⟩
  · by_cases hk : 0 ≤ g.k
    · left
      refine ⟨?_, sB.1 (by omega)⟩
      by_cases h0 : g.k.toNat = 0
      · exact Or.inl (sA.1 h0)
      · exact Or.inr (sA.2.1 (by omega))
    · right
      exact ⟨sA.1 (by omega), sB.2.1 (by omega)⟩
  · have hk : kOf (A, B) = g.k := by
      unfold kOf; simp only; rw [sA.2.2, sB.2.2]; omega
    apply G.ext' hs.symm hk
    intro j
    have hx : xOf (A, B) j = xf g j := by
      unfold xOf
      by_cases hj : 0 ≤ j
      · rw [if_pos hj]; simp only; rw [pA]; show xf g ((j.toNat : Nat) : Int) = _
        rw [show ((j.toNat : Nat) : Int) = j by omega]
      · rw [if_neg hj]; simp only; rw [pB]; show xf g (-(((-j - 1).toNat : Nat) : Int) - 1) = _
        rw [show -(((-j - 1).toNat : Nat) : Int) - 1 = j by omega]
    show (xOf (A, B) j + tau (kOf (A, B)) j) / 2 = g.φ j
    rw [hx, hk]
    unfold xf
    omega

end GamCode

#print axioms GamCode.xf_decode
#print axioms GamCode.inHull_decode
#print axioms GamCode.E_decode
#print axioms GamCode.decode_inj
#print axioms GamCode.encode
