/-
M3Kinds.lean  --  Mathlib-free (Lean core v4.13.0).  Imports M3GF.

The chain kinds of paper2b app:decomp (E, Z, N_{±,b}) as weighted sets, and the generic
"sum over one chain with a junction factor depending on its kind" (`chain_sum`).

Kind index of a valid list L (`kindOf`):  [] ↦ 0 (E);  head 0 ↦ 1 (Z);  head 2b ↦ 2b;
head -2b ↦ 2b+1  (b ≥ 1).  `kHead i` is the first entry c_1 (0 for E), `kGF P i` the kind's
generating function: 1, gS, P_b/2, P_b/2.
  * `kind_gf`   : IsGF {kind i} ℓ γ (kGF P i)  for every solution P of eq:app-bulk (lem:bulk);
  * `chain_sum` : Σ_{L valid} x^{ℓ(L)+jw(kind L)} y^{γ(L)+jc(kind L)} = Σ_i x^{jw i} y^{jc i} kGF_i;
  * `tsum_regroup` : regrouping a kind-indexed sum into E, Z and Σ_{b≥1} (N_{+,b} + N_{-,b}).
-/
import M3Port.GF

namespace M3

def halfPS (f : PS) : PS := fun n m => f n m / 2

def kindOf : List Int → Nat
  | [] => 0
  | x :: _ => if x = 0 then 1 else if 0 < x then x.natAbs else x.natAbs + 1

def kHead (i : Nat) : Int := if i ≤ 1 then 0 else if i % 2 = 0 then (i : Int) else -((i - 1 : Nat) : Int)

noncomputable def kGF (P : Nat → PS) (i : Nat) : PS :=
  if i = 0 then mono 0 0 1 else if i = 1 then gS P else halfPS (P (i / 2))

def KindP (i : Nat) (L : List Int) : Prop := Valid L ∧ kindOf L = i

theorem kindOf_cons (x : Int) (t : List Int) (he : x % 2 = 0) (i : Nat) :
    kindOf (x :: t) = i ↔ 1 ≤ i ∧ x = kHead i := by
  simp only [kindOf, kHead]
  by_cases h0 : x = 0
  · simp only [h0, if_true]
    constructor
    · intro h; subst h; simp
    · rintro ⟨h1, h2⟩
      by_cases g : i ≤ 1
      · omega
      · rw [if_neg g] at h2; split at h2 <;> omega
  · rw [if_neg h0]
    constructor
    · intro h
      refine ⟨by split at h <;> omega, ?_⟩
      rw [if_neg (by split at h <;> omega)]
      split at h
      · rw [if_pos (by omega)]; omega
      · rw [if_neg (by omega)]; omega
    · rintro ⟨h1, h2⟩
      by_cases g : i ≤ 1
      · rw [if_pos g] at h2; exact absurd h2 h0
      · rw [if_neg g] at h2
        split at h2
        · rw [if_pos (by omega)]; omega
        · rw [if_neg (by omega)]; omega

theorem kind_head (L : List Int) (hv : Valid L) :
    L.headD 0 = kHead (kindOf L) ∧ (L = [] ↔ kindOf L = 0) := by
  cases L with
  | nil => simp [kindOf, kHead]
  | cons x t =>
    have := (kindOf_cons x t (valid_head_even hv) (kindOf (x :: t))).1 rfl
    exact ⟨this.2, by simp; omega⟩

theorem wl_head (x : Int) (t : List Int) : eW x + x.natAbs ≤ wl (x :: t) := by
  cases t with
  | nil => simp [wl]
  | cons y t => simp only [wl]; omega

theorem kind_le (L : List Int) (hv : Valid L) : kindOf L ≤ wl L := by
  cases L with
  | nil => simp [kindOf]
  | cons x t =>
    have := wl_head x t
    have he := eW_ge x
    simp only [kindOf]
    by_cases h0 : x = 0
    · rw [if_pos h0]; omega
    · rw [if_neg h0]
      have : x.natAbs ≥ 1 := by omega
      have : eW x = x.natAbs := by simp [eW, h0]
      split <;> omega

theorem kind_gf (P : Nat → PS) (hP : IsBulkSol P) (i : Nat) : IsGF (KindP i) wl gl (kGF P i) := by
  by_cases i0 : i = 0
  · subst i0
    have h := gf_single (p := KindP 0) (w := wl) (c := gl) [] (fun L => by
      cases L with
      | nil => simp [KindP, kindOf, Valid]
      | cons x t =>
        simp only [KindP, kindOf]
        constructor
        · rintro ⟨_, h⟩; split at h <;> (try split at h) <;> omega
        · intro h; simp at h)
    exact gf_eq h (by simp [kGF, wl, gl])
  intro n m
  by_cases i1 : i = 1
  · subst i1
    refine ⟨cnt 0 n m, card_congr (fun L => ?_) (cnt_spec 0 n m), ?_⟩
    · simp only [Sh, KindP]
      constructor
      · rintro ⟨hv, hh, h1, h2⟩
        cases L with
        | nil => simp at hh
        | cons x t => simp at hh; subst hh; exact ⟨⟨hv, by simp [kindOf]⟩, h1, h2⟩
      · rintro ⟨⟨hv, hk⟩, h1, h2⟩
        cases L with
        | nil => simp [kindOf] at hk
        | cons x t =>
          have := (kindOf_cons x t (valid_head_even hv) 1).1 hk
          simp [kHead] at this; subst this; exact ⟨hv, rfl, h1, h2⟩
    · simp only [kGF, if_true]; exact ((kindZ P hP n m).2).symm
  · have hb : 1 ≤ i / 2 := by omega
    have lb := lem_bulk P hP (i / 2) hb n m
    let h : Int := kHead i
    have hh : h = 2 * ((i / 2 : Nat) : Int) ∨ h = -(2 * ((i / 2 : Nat) : Int)) := by
      simp only [h, kHead]; rw [if_neg (by omega)]; split <;> omega
    have hc : cnt h n m = cnt (2 * ((i / 2 : Nat) : Int)) n m := by
      rcases hh with e | e
      · rw [e]
      · rw [e, cnt_neg]
    refine ⟨cnt h n m, card_congr (fun L => ?_) (cnt_spec h n m), ?_⟩
    · simp only [Sh, KindP]
      constructor
      · rintro ⟨hv, hhd, h1, h2⟩
        cases L with
        | nil => simp at hhd
        | cons x t =>
          simp at hhd; subst hhd
          exact ⟨⟨hv, (kindOf_cons _ t (valid_head_even hv) i).2 ⟨by omega, rfl⟩⟩, h1, h2⟩
      · rintro ⟨⟨hv, hk⟩, h1, h2⟩
        cases L with
        | nil => simp [kindOf] at hk; omega
        | cons x t =>
          have := (kindOf_cons x t (valid_head_even hv) i).1 hk
          exact ⟨hv, by simp [this.2, h], h1, h2⟩
    · simp only [kGF]; rw [if_neg i0, if_neg i1]; simp only [halfPS]; rw [lb.2.2.1, hc]; omega

/-- **one chain with a kind-dependent junction factor** -/
theorem chain_sum (P : Nat → PS) (hP : IsBulkSol P) (jw jc : Nat → Nat) :
    IsGF Valid (fun L => wl L + jw (kindOf L)) (fun L => gl L + jc (kindOf L))
      (tsum (fun i => mulMono (jw i) (jc i) 1 (kGF P i))) := by
  have h := gf_iUnion (p := KindP) (w := fun L => wl L + jw (kindOf L))
    (c := fun L => gl L + jc (kindOf L))
    (fun i j L hij h1 h2 => hij (h1.2.symm.trans h2.2))
    (fun i L h => by have := kind_le L h.1; rw [h.2] at this; show i ≤ wl L + jw (kindOf L); omega)
    (fun i => gf_congr (fun _ => Iff.rfl) (fun L h => by simp only [h.2, and_self])
      (gf_shift (jw i) (jc i) (kind_gf P hP i)))
  exact gf_congr (fun L => ⟨fun ⟨i, h⟩ => h.1, fun h => ⟨kindOf L, h, rfl⟩⟩) (fun _ _ => ⟨rfl, rfl⟩) h

/-! ### regrouping a kind-indexed sum -/

theorem fsum_pair (F : Nat → Int) : ∀ n, fsum F (2 * n) = fsum (fun b => F (2 * b) + F (2 * b + 1)) n
  | 0 => rfl
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, fsum_succ, fsum_succ, fsum_pair F n, fsum_succ]
    omega

theorem tsum_regroup (F : Nat → PS) (hF : ∀ i, OrdGe (F i) i) :
    tsum F = add (add (F 0) (F 1)) (tsum (fun b => if b = 0 then zeroPS else add (F (2 * b)) (F (2 * b + 1)))) := by
  funext n m
  simp only [tsum, add]
  rw [show fsum (fun k => F k n m) (n + 1) = fsum (fun k => F k n m) (2 * (n + 1)) from
    (fsum_base (by omega) (fun i h => hF i n m (by omega))).symm, fsum_pair, fsum_shift1, fsum_shift1]
  simp only [if_true, zeroPS, Int.zero_add, Nat.add_one_ne_zero, if_false, add, Nat.mul_zero, Nat.zero_add]

/-! ### small algebra of monomial shifts -/

theorem mulMono_add (a c : Nat) (k : Int) (f g : PS) :
    mulMono a c k (add f g) = add (mulMono a c k f) (mulMono a c k g) := by
  funext n m; simp only [mulMono, add]; split <;> simp [Int.mul_add]

theorem mulMono_one_mono (a c a' c' : Nat) :
    mulMono a c 1 (mono a' c' 1) = mono (a + a') (c + c') 1 := by
  funext n m; simp only [mulMono, mono]
  by_cases g : a ≤ n ∧ c ≤ m
  · rw [if_pos g]
    by_cases h : n - a = a' ∧ m - c = c'
    · rw [if_pos h, if_pos (by omega)]; rfl
    · rw [if_neg h, if_neg (by omega)]; rfl
  · rw [if_neg g, if_neg (by omega)]

theorem mulMono_comp (a c a' c' : Nat) (f : PS) :
    mulMono a c 1 (mulMono a' c' 1 f) = mulMono (a + a') (c + c') 1 f := by
  funext n m; simp only [mulMono]
  by_cases g : a ≤ n ∧ c ≤ m
  · rw [if_pos g]
    by_cases h : a' ≤ n - a ∧ c' ≤ m - c
    · rw [if_pos h, if_pos (by omega), Int.one_mul]
      rw [show n - a - a' = n - (a + a') by omega, show m - c - c' = m - (c + c') by omega]
    · rw [if_neg h, if_neg (by omega)]; rfl
  · rw [if_neg g, if_neg (by omega)]

theorem mulMono_two (a c : Nat) (f : PS) : mulMono a c 2 f = add (mulMono a c 1 f) (mulMono a c 1 f) := by
  funext n m; simp only [mulMono, add]; split <;> omega

theorem ordGe_mulMono {a c : Nat} {k : Int} {f : PS} {N : Nat} (h : N ≤ a) : OrdGe (mulMono a c k f) N := by
  intro n m hn; simp only [mulMono]; rw [if_neg (by omega)]

end M3
