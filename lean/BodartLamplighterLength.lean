/-
BodartLamplighterLength.lean  --  Mathlib-free (Lean core v4.13.0).  Imports BodartQ35.

lamplighter_q35.tex, equation (eq:ell): the word length of (A,p) in the lamplighter group
C_2 ≀ Z with respect to {a, t, t⁻¹} is
    l(A,p) = |A| + 2(R' - L') - |p|,   L' = min(A ∪ {0,p}),  R' = max(A ∪ {0,p}).

Model.  C_2 ≀ Z = (⊕_Z C_2) ⋊ Z, an element being (A,p) with A ⊂ Z finite (a strictly
increasing list).  The product is (A,p)(B,q) = (A Δ (B+p), p+q), so right multiplication by
a = ({0},0) is (A,p) ↦ (A Δ {p}, p) and by t^{±1} = (∅,±1) is (A,p) ↦ (A,p±1): this is `lstep`,
the right-regular action, so the word length defined below is the word length of the group
itself (no faithfulness question arises: the model IS the semidirect product).

Proved: `lamplighter_length`: for every finite A and every p, the length of (A,p) is l(A,p).
Also `geodesic_letters`: a word over S' = {a,t,t⁻¹,z} of length l(A,p) whose value in G_I has
lamp set A and position p contains no z and exactly |A| letters a (used in §6.1 of the paper:
the letter counts of geodesics).
-/
import BodartQ35

namespace BodartLamplighter
open BodartQ35

inductive LGen where
  | a | t | ti
  deriving DecidableEq, Repr

structure LElt where
  lamps : List Int
  pos : Int
  deriving DecidableEq, Repr

/-- right multiplication by a generator in C_2 ≀ Z -/
def lstep (g : LElt) : LGen → LElt
  | .a => ⟨toggle g.pos g.lamps, g.pos⟩
  | .t => ⟨g.lamps, g.pos + 1⟩
  | .ti => ⟨g.lamps, g.pos - 1⟩

def leval (w : List LGen) : LElt := w.foldl lstep ⟨[], 0⟩

/-- word length in C_2 ≀ Z with respect to {a, t, t⁻¹} -/
def IsLLength (g : LElt) (n : Nat) : Prop :=
  (∃ w : List LGen, w.length = n ∧ leval w = g) ∧ ∀ w : List LGen, leval w = g → n ≤ w.length

def emb : LGen → Gen
  | .a => .a
  | .t => .t
  | .ti => .ti

/-- drop the letters z -/
def strip : List Gen → List LGen
  | [] => []
  | .a :: w => .a :: strip w
  | .t :: w => .t :: strip w
  | .ti :: w => .ti :: strip w
  | .z :: w => strip w

def proj (g : Elt) : LElt := ⟨g.lamps, g.pos⟩

theorem foldl_emb (I : Int → Bool) : ∀ (w : List LGen) (g : Elt),
    w.foldl lstep (proj g) = proj ((w.map emb).foldl (step I) g)
  | [], _ => rfl
  | x :: w, g => by
    simp only [List.foldl, List.map]
    rw [← foldl_emb I w (step I g (emb x))]
    cases x <;> rfl

theorem leval_emb (I : Int → Bool) (w : List LGen) : leval w = proj (eval I (w.map emb)) :=
  foldl_emb I w one

theorem foldl_strip (I : Int → Bool) : ∀ (w : List Gen) (g : Elt),
    (strip w).foldl lstep (proj g) = proj (w.foldl (step I) g)
  | [], _ => rfl
  | x :: w, g => by
    cases x with
    | a => exact foldl_strip I w (step I g .a)
    | t => exact foldl_strip I w (step I g .t)
    | ti => exact foldl_strip I w (step I g .ti)
    | z => exact foldl_strip I w (step I g .z)

/-- number of letters z, and of letters a, in a word over S' -/
def numZ : List Gen → Nat
  | [] => 0
  | .z :: w => numZ w + 1
  | _ :: w => numZ w

def numA : List Gen → Nat
  | [] => 0
  | .a :: w => numA w + 1
  | _ :: w => numA w

theorem length_strip : ∀ w : List Gen, (strip w).length + numZ w = w.length
  | [] => rfl
  | x :: w => by
    have := length_strip w
    cases x <;> simp only [strip, numZ, List.length_cons] <;> omega

/-- lower bound: every word for (A,p) has length ≥ l(A,p) -/
theorem lower_bound (A : List Int) (p : Int) (w : List LGen) (hw : leval w = ⟨A, p⟩) :
    ell A p ≤ w.length := by
  have h := leval_emb (fun _ => false) w
  rw [hw] at h
  have e : eval (fun _ => false) (w.map emb) =
      ⟨A, p, (eval (fun _ => false) (w.map emb)).bit⟩ := by
    simp only [proj, LElt.mk.injEq] at h
    cases hh : eval (fun _ => false) (w.map emb)
    rw [hh] at h
    simp only at h ⊢
    rw [h.1, h.2]
  have := eval_lower (fun _ => false) (w.map emb) e
  rwa [List.length_map] at this

/-- **(eq:ell)**: the word length of (A,p) in C_2 ≀ Z w.r.t. {a,t,t⁻¹} is l(A,p). -/
theorem lamplighter_length (A : List Int) (p : Int) (hs : Sorted A) :
    IsLLength ⟨A, p⟩ (ell A p).toNat := by
  have hnn := ell_nonneg A p
  have hR := example_rigid_empty A p
  obtain ⟨⟨w, hwl, hwe⟩, _⟩ := ((theoremA (fun _ => false) A p hs).1 hR).1
  have hs' : leval (strip w) = ⟨A, p⟩ := by
    have := foldl_strip (fun _ => false) w one
    unfold leval
    rw [show (⟨[], 0⟩ : LElt) = proj one from rfl, this]
    show proj (eval (fun _ => false) w) = _
    rw [hwe]; rfl
  have hlow := lower_bound A p (strip w) hs'
  have hlen := length_strip w
  refine ⟨⟨strip w, ?_, hs'⟩, fun w' hw' => ?_⟩
  · omega
  · have := lower_bound A p w' hw'; omega

/-! ### letter counts along a lamplighter word -/

theorem length_toggle_le (q : Int) : ∀ A : List Int, (toggle q A).length ≤ A.length + 1
  | [] => by simp [toggle]
  | x :: xs => by
    have := length_toggle_le q xs
    rw [toggle_cons]
    split
    · simp
    · split
      · simp; omega
      · simp; omega

/-- number of letters a, and of letters t^{±1}, in a lamplighter word -/
def cntA : List LGen → Nat
  | [] => 0
  | .a :: w => cntA w + 1
  | _ :: w => cntA w

def cntT : List LGen → Nat
  | [] => 0
  | .a :: w => cntT w
  | _ :: w => cntT w + 1

/-- the range invariant: everything visited lies in [m, M] -/
def Inv (g : LElt) (m M : Int) : Prop :=
  m ≤ 0 ∧ 0 ≤ M ∧ m ≤ g.pos ∧ g.pos ≤ M ∧ ∀ i ∈ g.lamps, m ≤ i ∧ i ≤ M

theorem counts_inv : ∀ (w : List LGen) (g : LElt) (m M : Int), Inv g m M →
    ∃ m' M' : Int, Inv (w.foldl lstep g) m' M' ∧
      ((w.foldl lstep g).lamps.length : Int) ≤ g.lamps.length + cntA w ∧
      2 * (M' - m') - absI (w.foldl lstep g).pos ≤ 2 * (M - m) - absI g.pos + cntT w
  | [], g, m, M, h => ⟨m, M, h, by simp [cntA], by simp [cntT]⟩
  | x :: w, g, m, M, h => by
    obtain ⟨hm, hM, hmp, hpM, hin⟩ := h
    have hf : (x :: w).foldl lstep g = w.foldl lstep (lstep g x) := rfl
    rw [hf]
    cases x with
    | a =>
      have h' : Inv (lstep g .a) m M := ⟨hm, hM, hmp, hpM, fun i hi => by
        rcases mem_toggle_sub hi with hi | hi
        · subst hi; exact ⟨hmp, hpM⟩
        · exact hin i hi⟩
      obtain ⟨m', M', hi', hl, ht⟩ := counts_inv w (lstep g .a) m M h'
      have h1 : (lstep g .a).lamps.length ≤ g.lamps.length + 1 := length_toggle_le g.pos g.lamps
      have h2 : (lstep g .a).pos = g.pos := rfl
      have c1 : cntA (.a :: w) = cntA w + 1 := rfl
      have c2 : cntT (.a :: w) = cntT w := rfl
      rw [h2] at ht
      refine ⟨m', M', hi', ?_, ?_⟩
      · rw [c1]; omega
      · rw [c2]; omega
    | t =>
      have h' : Inv (lstep g .t) m (max M (g.pos + 1)) := ⟨hm, by omega,
        by show m ≤ g.pos + 1; omega, by show g.pos + 1 ≤ max M (g.pos + 1); omega,
        fun i hi => by have := hin i hi; omega⟩
      obtain ⟨m', M', hi', hl, ht⟩ := counts_inv w (lstep g .t) m (max M (g.pos + 1)) h'
      have h1 : (lstep g .t).lamps = g.lamps := rfl
      have h2 : (lstep g .t).pos = g.pos + 1 := rfl
      have c1 : cntA (.t :: w) = cntA w := rfl
      have c2 : cntT (.t :: w) = cntT w + 1 := rfl
      rw [h1] at hl
      rw [h2] at ht
      refine ⟨m', M', hi', ?_, ?_⟩
      · rw [c1]; exact hl
      · rw [c2]; unfold absI at ht ⊢; omega
    | ti =>
      have h' : Inv (lstep g .ti) (min m (g.pos - 1)) M := ⟨by omega, hM,
        by show min m (g.pos - 1) ≤ g.pos - 1; omega, by show g.pos - 1 ≤ M; omega,
        fun i hi => by have := hin i hi; omega⟩
      obtain ⟨m', M', hi', hl, ht⟩ := counts_inv w (lstep g .ti) (min m (g.pos - 1)) M h'
      have h1 : (lstep g .ti).lamps = g.lamps := rfl
      have h2 : (lstep g .ti).pos = g.pos - 1 := rfl
      have c1 : cntA (.ti :: w) = cntA w := rfl
      have c2 : cntT (.ti :: w) = cntT w + 1 := rfl
      rw [h1] at hl
      rw [h2] at ht
      refine ⟨m', M', hi', ?_, ?_⟩
      · rw [c1]; exact hl
      · rw [c2]; unfold absI at ht ⊢; omega

theorem length_counts : ∀ u : List LGen, u.length = cntA u + cntT u
  | [] => rfl
  | x :: u => by
    have := length_counts u
    cases x <;> simp only [cntA, cntT, List.length_cons] <;> omega

theorem cntA_strip : ∀ w : List Gen, cntA (strip w) = numA w
  | [] => rfl
  | x :: w => by
    have := cntA_strip w
    cases x <;> simp only [strip, numA, cntA] <;> omega

/-- a lamplighter word of length l(A,p) for (A,p) contains exactly |A| letters a -/
theorem count_a_geodesic (A : List Int) (p : Int) (u : List LGen)
    (hu : leval u = ⟨A, p⟩) (hl : (u.length : Int) = ell A p) : cntA u = A.length := by
  have h0 : Inv ⟨[], 0⟩ 0 0 := ⟨Int.le_refl 0, Int.le_refl 0, Int.le_refl 0, Int.le_refl 0,
    fun i hi => by simp at hi⟩
  obtain ⟨m, M, ⟨hm, hM, hmp, hpM, hin⟩, hla, ht⟩ := counts_inv u ⟨[], 0⟩ 0 0 h0
  have e : u.foldl lstep ⟨[], 0⟩ = ⟨A, p⟩ := hu
  rw [e] at hla ht hmp hpM hin
  simp only at hla ht hmp hpM hin
  have h1 : hA A ≤ M := hA_le hM (fun y hy => (hin y hy).2)
  have h2 : m ≤ lA A := le_lA hm (fun y hy => (hin y hy).1)
  have hlc := length_counts u
  unfold ell at hl
  simp only [List.length_nil] at hla ht
  unfold absI at hl ht
  omega

/-- letter counts of geodesics: a word over S' of length l(A,p) representing an element with
    lamp set A and position p uses no z and exactly |A| letters a (any I). -/
theorem geodesic_letters (I : Int → Bool) (A : List Int) (p : Int) (b : Bool) (hs : Sorted A)
    (w : List Gen) (hw : eval I w = ⟨A, p, b⟩) (hl : (w.length : Int) = ell A p) :
    numZ w = 0 ∧ numA w = A.length := by
  have hs' : leval (strip w) = ⟨A, p⟩ := by
    have := foldl_strip I w one
    unfold leval
    rw [show (⟨[], 0⟩ : LElt) = proj one from rfl, this]
    show proj (eval I w) = _
    rw [hw]; rfl
  have hlow := lower_bound A p (strip w) hs'
  have hlen := length_strip w
  have hz : numZ w = 0 := by omega
  refine ⟨hz, ?_⟩
  -- the stripped word is a lamplighter geodesic; count its a's
  rw [← cntA_strip]
  exact count_a_geodesic A p (strip w) hs' (by omega)

theorem length_toggle_pm (q : Int) : ∀ A : List Int,
    (toggle q A).length = A.length + 1 ∨ (toggle q A).length + 1 = A.length
  | [] => by simp [toggle]
  | x :: xs => by
    have := length_toggle_pm q xs
    rw [toggle_cons]
    split
    · simp
    · split
      · simp
      · simp; omega

/-- parity: |A| + p ≡ (length of any lamplighter word for (A,p)) mod 2 -/
theorem parity_inv : ∀ (w : List LGen) (g : LElt),
    (((w.foldl lstep g).lamps.length : Int) + (w.foldl lstep g).pos
      - (g.lamps.length + g.pos) - w.length) % 2 = 0
  | [], g => by simp
  | x :: w, g => by
    have ih := parity_inv w (lstep g x)
    have hf : (x :: w).foldl lstep g = w.foldl lstep (lstep g x) := rfl
    rw [hf, List.length_cons]
    generalize w.foldl lstep (lstep g x) = r at ih ⊢
    cases x with
    | a =>
      have h1 : (lstep g .a).lamps = toggle g.pos g.lamps := rfl
      have h2 : (lstep g .a).pos = g.pos := rfl
      rw [h1, h2] at ih
      rcases length_toggle_pm g.pos g.lamps with h | h <;> omega
    | t =>
      have h1 : (lstep g .t).lamps = g.lamps := rfl
      have h2 : (lstep g .t).pos = g.pos + 1 := rfl
      rw [h1, h2] at ih
      omega
    | ti =>
      have h1 : (lstep g .ti).lamps = g.lamps := rfl
      have h2 : (lstep g .ti).pos = g.pos - 1 := rfl
      rw [h1, h2] at ih
      omega

/-- geodesics of the long lift: a word over S' of length l(A,p)+1 whose value has lamp set A
    and position p contains exactly one z and exactly |A| letters a (any I). -/
theorem geodesic_letters_long (I : Int → Bool) (A : List Int) (p : Int) (b : Bool)
    (w : List Gen) (hw : eval I w = ⟨A, p, b⟩) (hl : (w.length : Int) = ell A p + 1) :
    numZ w = 1 ∧ numA w = A.length := by
  have hs' : leval (strip w) = ⟨A, p⟩ := by
    have := foldl_strip I w one
    unfold leval
    rw [show (⟨[], 0⟩ : LElt) = proj one from rfl, this]
    show proj (eval I w) = _
    rw [hw]; rfl
  have hlow := lower_bound A p (strip w) hs'
  have hlen := length_strip w
  have hpar := parity_inv (strip w) ⟨[], 0⟩
  have e : (strip w).foldl lstep ⟨[], 0⟩ = ⟨A, p⟩ := hs'
  rw [e] at hpar
  simp only [List.length_nil] at hpar
  unfold ell absI at hlow hl
  have hz : numZ w = 1 := by omega
  refine ⟨hz, ?_⟩
  rw [← cntA_strip]
  exact count_a_geodesic A p (strip w) hs' (by unfold ell absI; omega)

end BodartLamplighter
