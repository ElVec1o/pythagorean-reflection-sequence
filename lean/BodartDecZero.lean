/-
BodartDecZero.lean  --  Mathlib-free (Lean core v4.13.0).  Imports BodartDecAsm, BodartKappa.

Proposition prop:dec of lamplighter_q35.tex, the case p = 0, element by element.
For B₁, B₂ ⊂ Z_{≥0} with 0 ∈ B₁ ⟺ 0 ∈ B₂ put  asm0 B₁ B₂ = (−B₁) ∪ B₂  (A ∩ (−∞,0] = −B₁,
A ∩ [0,∞) = B₂, as in the paper).  Proved:
  * `asm0_inj`, `split0_asm`: this is a bijection onto all finite A ⊂ Z;
  * `ell_asm0` : l(A,0) + [0 ∈ A] = w(B₁) + w(B₂);
  * `rigid_asm0`: (A,0) rigid ⟺ B₁, B₂ rigid and κ(B₁,B₂) even, with the paper's
        κ(B₁,B₂) = #{(i,j) ∈ B₁ × B₂ : i,j ≥ 1, i + j ∈ I};
  * `kappa_par` : for rigid B₂, κ and the κ' of BodartKappa have the same parity.
-/
import BodartDecAsm
import BodartKappa

namespace BodartDecZero
open BodartQ35 BodartBox BodartRecur BodartSig BodartTSeries BodartDecAsm BodartKappa

def asm0 (B₁ B₂ : List Int) : List Int := refl 0 B₁ ++ B₂.filter (fun x => decide (0 < x))

def Pieces0 (B₁ B₂ : List Int) : Prop :=
  Nonneg B₁ ∧ Sorted B₁ ∧ Nonneg B₂ ∧ Sorted B₂ ∧ ((0 : Int) ∈ B₁ ↔ (0 : Int) ∈ B₂)

/-- the paper's κ -/
def kappa (I : Int → Bool) (B₁ B₂ : List Int) : Nat :=
  ssum (fun j => if 1 ≤ j then ssum (fun i => if 1 ≤ i then ind (I (i + j)) else 0) B₁ else 0) B₂

theorem mem_asm0 (B₁ B₂ : List Int) (x : Int) : x ∈ asm0 B₁ B₂ ↔ -x ∈ B₁ ∨ (0 < x ∧ x ∈ B₂) := by
  unfold asm0
  rw [List.mem_append, mem_refl, List.mem_filter, show (0 : Int) - x = -x by omega]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨of_decide_eq_true h2, h1⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h2, decide_eq_true h1⟩

theorem sorted_asm0 {B₁ B₂ : List Int} (h : Pieces0 B₁ B₂) : Sorted (asm0 B₁ B₂) := by
  obtain ⟨h1, h2, _, h4, _⟩ := h
  unfold asm0 Sorted
  rw [List.pairwise_append]
  refine ⟨sorted_refl 0 h2, sorted_filter _ h4, ?_⟩
  intro a ha b hb
  rw [mem_refl] at ha
  rw [List.mem_filter] at hb
  have := h1 _ ha; have := of_decide_eq_true hb.2; omega

theorem decode01 {B₁ B₂ : List Int} (h : Pieces0 B₁ B₂) (b : Int) :
    b ∈ B₁ ↔ 0 ≤ b ∧ -b ∈ asm0 B₁ B₂ := by
  obtain ⟨h1, _, _, _, _⟩ := h
  rw [mem_asm0, show - -b = b by omega]
  constructor
  · intro hb; exact ⟨h1 b hb, Or.inl hb⟩
  · rintro ⟨hb, e | e⟩
    · exact e
    · omega

theorem decode02 {B₁ B₂ : List Int} (h : Pieces0 B₁ B₂) (c : Int) :
    c ∈ B₂ ↔ 0 ≤ c ∧ c ∈ asm0 B₁ B₂ := by
  obtain ⟨h1, _, h3, _, h5⟩ := h
  rw [mem_asm0]
  constructor
  · intro hc
    refine ⟨h3 c hc, ?_⟩
    by_cases hc0 : c = 0
    · subst hc0; exact Or.inl (h5.2 hc)
    · exact Or.inr ⟨by have := h3 c hc; omega, hc⟩
  · rintro ⟨hc, e | e⟩
    · have := h1 _ e
      have hc0 : c = 0 := by omega
      subst hc0; exact h5.1 e
    · exact e.2

theorem asm0_inj {B₁ B₂ B₁' B₂' : List Int} (h : Pieces0 B₁ B₂) (h' : Pieces0 B₁' B₂')
    (e : asm0 B₁ B₂ = asm0 B₁' B₂') : B₁ = B₁' ∧ B₂ = B₂' :=
  ⟨sorted_ext h.2.1 h'.2.1 (fun x => by rw [decode01 h, decode01 h', e]),
   sorted_ext h.2.2.2.1 h'.2.2.2.1 (fun x => by rw [decode02 h, decode02 h', e])⟩

/-! ## Length -/

theorem length_filter_pos : ∀ (B : List Int), Nonneg B → Sorted B →
    (B.filter (fun x => decide (0 < x))).length + (if (0 : Int) ∈ B then 1 else 0) = B.length
  | [], _, _ => rfl
  | x :: l, hn, hs => by
    have hs' := sorted_cons.1 hs
    have ih := length_filter_pos l (fun c hc => hn c (List.mem_cons_of_mem _ hc)) hs'.2
    have hx := hn x (List.mem_cons_self _ _)
    rw [List.filter_cons]
    by_cases hx0 : x = 0
    · subst hx0
      have h0 : (0 : Int) ∉ l := fun h => by have := hs'.1 0 h; omega
      rw [if_neg h0] at ih
      rw [if_neg (by decide), if_pos (List.mem_cons_self _ _), List.length_cons]
      omega
    · have hpos : (0 : Int) < x := by omega
      simp only [decide_eq_true hpos, if_true, List.length_cons]
      have : ((0 : Int) ∈ x :: l) ↔ ((0 : Int) ∈ l) := by
        rw [List.mem_cons]; constructor
        · rintro (e | e)
          · omega
          · exact e
        · exact Or.inr
      by_cases h0 : (0 : Int) ∈ l
      · rw [if_pos (this.2 h0)]; rw [if_pos h0] at ih; omega
      · rw [if_neg (fun hh => h0 (this.1 hh))]; rw [if_neg h0] at ih; omega

theorem ell_asm0 {B₁ B₂ : List Int} (h : Pieces0 B₁ B₂) :
    ell (asm0 B₁ B₂) 0 + (if (0 : Int) ∈ B₁ then 1 else 0) = ((wN B₁ + wN B₂ : Nat) : Int) := by
  have h' := h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h'
  have hR : max (hA (asm0 B₁ B₂)) 0 = hA B₂ := by
    have hub : ∀ y ∈ (asm0 B₁ B₂), y ≤ hA B₂ := by
      intro y hy
      rcases (mem_asm0 B₁ B₂ y).1 hy with e | e
      · have := h1 _ e; have := hA_nonneg B₂; omega
      · exact le_hA e.2
    have := hA_le (hA_nonneg B₂) hub
    have h2' : hA B₂ ≤ max (hA (asm0 B₁ B₂)) 0 := by
      rcases hA_cases B₂ with e | e
      · have := hA_nonneg (asm0 B₁ B₂); omega
      · have := (decode02 h _).1 e
        have := le_hA this.2; omega
    have := hA_nonneg B₂; have := hA_nonneg (asm0 B₁ B₂); omega
  have hL : min (lA (asm0 B₁ B₂)) 0 = -hA B₁ := by
    have hlb : ∀ y ∈ (asm0 B₁ B₂), -hA B₁ ≤ y := by
      intro y hy
      rcases (mem_asm0 B₁ B₂ y).1 hy with e | e
      · have := le_hA e; omega
      · have := hA_nonneg B₁; omega
    have := le_lA (by have := hA_nonneg B₁; omega) hlb
    have h2' : min (lA (asm0 B₁ B₂)) 0 ≤ -hA B₁ := by
      rcases hA_cases B₁ with e | e
      · have := lA_nonpos (asm0 B₁ B₂); omega
      · have := (decode01 h _).1 e
        have := lA_le this.2; omega
    have := hA_nonneg B₁; have := lA_nonpos (asm0 B₁ B₂); omega
  have hlen := length_filter_pos B₂ h3 h4
  have hz : ((0 : Int) ∈ B₁) ↔ ((0 : Int) ∈ B₂) := h5
  have hlenA : ((asm0 B₁ B₂).length : Int) = B₁.length + (B₂.filter (fun x => decide (0 < x))).length := by
    show ((asm0 B₁ B₂).length : Int) = _
    unfold asm0; simp [length_refl]
  show ((asm0 B₁ B₂).length : Int) + 2 * (max (hA (asm0 B₁ B₂)) 0 - min (lA (asm0 B₁ B₂)) 0) - absI 0 + _ = _
  rw [hR, hL, hlenA]
  have ha0 : absI 0 = 0 := rfl
  rw [ha0]
  unfold wN
  have := toNat_hA B₁; have := toNat_hA B₂
  by_cases h0 : (0 : Int) ∈ B₁
  · rw [if_pos h0]; rw [if_pos (hz.1 h0)] at hlen; omega
  · rw [if_neg h0]; rw [if_neg (fun hh => h0 (hz.2 hh))] at hlen; omega

/-! ## Rigidity -/

theorem ssum_filter_ite (f : Int → Nat) (p : Int → Bool) : ∀ l : List Int,
    ssum f (l.filter p) = ssum (fun x => if p x then f x else 0) l
  | [] => rfl
  | x :: l => by
    rw [List.filter_cons]
    cases hp : p x
    · simp only [hp, Bool.false_eq_true, if_false, ssum]; rw [ssum_filter_ite f p l]; simp
    · simp only [if_true, ssum, hp]; rw [ssum_filter_ite f p l]

theorem CL_asm0 (I : Int → Bool) {B₁ B₂ : List Int} (b : Int) (hb : 0 ≤ b) :
    CL I (asm0 B₁ B₂) (-b) = CR I B₁ b := by
  unfold CL asm0
  rw [ssum_append, ssum_refl, ssum_filter_ite]
  have z : ssum (fun x => if decide (0 < x) = true then ind (decide (x < -b) && I (-b - x)) else 0) B₂ = 0 :=
    ssum_eq_zero (fun x _ => by
      by_cases hx : (0 : Int) < x
      · rw [if_pos (decide_eq_true hx), ind_false (show ¬ x < -b by omega)]
      · rw [if_neg (fun h => hx (of_decide_eq_true h))])
  rw [z, Nat.add_zero]
  unfold CR
  apply ssum_congr
  intro c _
  rw [show -b - (0 - c) = c - b by omega]
  congr 2
  exact decide_eq_decide.2 (by omega)

theorem CR_asm0 (I : Int → Bool) {B₁ B₂ : List Int} (h1 : Nonneg B₁) (c : Int) (hc : 0 ≤ c) :
    CR I (asm0 B₁ B₂) c = CR I B₂ c := by
  unfold CR asm0
  rw [ssum_append, ssum_refl, ssum_filter_ite]
  have z : ssum (fun b => ind (decide (c < 0 - b) && I (0 - b - c))) B₁ = 0 :=
    ssum_eq_zero (fun b hb => by have := h1 b hb; rw [ind_false (show ¬ c < 0 - b by omega)])
  rw [z, Nat.zero_add]
  apply ssum_congr
  intro x _
  by_cases hx : (0 : Int) < x
  · rw [if_pos (decide_eq_true hx)]
  · rw [if_neg (fun h => hx (of_decide_eq_true h)), ind_false (show ¬ c < x by omega)]

/-- splitting off the element 0 of a nonnegative set -/
theorem ssum_split0 (f : Int → Nat) : ∀ (B : List Int), Nonneg B → Sorted B →
    ssum f B = ssum (fun i => if 1 ≤ i then f i else 0) B + (if (0 : Int) ∈ B then f 0 else 0)
  | [], _, _ => rfl
  | x :: l, hn, hs => by
    have hs' := sorted_cons.1 hs
    have ih := ssum_split0 f l (fun c hc => hn c (List.mem_cons_of_mem _ hc)) hs'.2
    have hx := hn x (List.mem_cons_self _ _)
    simp only [ssum]
    by_cases hx0 : x = 0
    · subst hx0
      have h0 : (0 : Int) ∉ l := fun h => by have := hs'.1 0 h; omega
      rw [if_neg h0] at ih
      rw [if_neg (show ¬ (1 : Int) ≤ 0 by omega), if_pos (List.mem_cons_self _ _)]
      omega
    · rw [if_pos (show (1 : Int) ≤ x by omega)]
      have : ((0 : Int) ∈ x :: l) ↔ ((0 : Int) ∈ l) := by
        rw [List.mem_cons]; constructor
        · rintro (e | e)
          · omega
          · exact e
        · exact Or.inr
      by_cases h0 : (0 : Int) ∈ l
      · rw [if_pos (this.2 h0)]; rw [if_pos h0] at ih; omega
      · rw [if_neg (fun hh => h0 (this.1 hh))]; rw [if_neg h0] at ih; omega

theorem kappa'_eq (I : Int → Bool) {B₁ B₂ : List Int} (h1 : Nonneg B₁) (hs1 : Sorted B₁) :
    kappa' I B₁ B₂ = kappa I B₁ B₂ + (if (0 : Int) ∈ B₁ then CR I B₂ 0 else 0) := by
  unfold kappa' kappa
  have e : ∀ j ∈ B₂, (if 1 ≤ j then ssum (fun i => ind (I (i + j))) B₁ else 0) =
      (if 1 ≤ j then ssum (fun i => if 1 ≤ i then ind (I (i + j)) else 0) B₁ else 0) +
      (if (0 : Int) ∈ B₁ then ind (decide ((0 : Int) < j) && I (j - 0)) else 0) := by
    intro j _
    by_cases hj : 1 ≤ j
    · rw [if_pos hj, if_pos hj, ssum_split0 _ B₁ h1 hs1, decide_eq_true (show (0 : Int) < j by omega),
        Bool.true_and, show (0 : Int) + j = j - 0 by omega]
    · rw [if_neg hj, if_neg hj, ind_false (show ¬ (0 : Int) < j by omega)]
      split <;> rfl
  rw [ssum_congr e, ssum_add]
  congr 1
  by_cases h0 : (0 : Int) ∈ B₁
  · simp only [if_pos h0]; rfl
  · simp only [if_neg h0]; exact ssum_eq_zero (fun _ _ => rfl)

theorem kappa_par (I : Int → Bool) {B₁ B₂ : List Int} (h : Pieces0 B₁ B₂) (hR : RigidSet I B₂) :
    kappa' I B₁ B₂ % 2 = kappa I B₁ B₂ % 2 := by
  rw [kappa'_eq I h.1 h.2.1]
  by_cases h0 : (0 : Int) ∈ B₁
  · rw [if_pos h0]
    have := hR 0 (h.2.2.2.2.1 h0)
    omega
  · rw [if_neg h0, Nat.add_zero]

theorem E_asm0 (I : Int → Bool) {B₁ B₂ : List Int} (h : Pieces0 B₁ B₂) :
    E I (asm0 B₁ B₂) = ssum (fun b => CR I B₁ b) B₁ + kappa' I B₁ B₂ +
      ssum (fun c => CR I B₂ c) (B₂.filter (fun x => decide (0 < x))) := by
  obtain ⟨h1, _, _, _, _⟩ := h
  have e1 : ∀ c ∈ B₂.filter (fun x => decide (0 < x)), CR I (asm0 B₁ B₂) c = CR I B₂ c := by
    intro c hc
    rw [List.mem_filter] at hc
    exact CR_asm0 I h1 c (by have := of_decide_eq_true hc.2; omega)
  have e2 : ∀ b ∈ B₁, CR I (asm0 B₁ B₂) (0 - b) = CL I B₁ b +
      ssum (fun j => if 1 ≤ j then ind (I (b + j)) else 0) B₂ := by
    intro b hb
    have := h1 b hb
    unfold CR asm0
    rw [ssum_append, ssum_refl, ssum_filter_ite]
    congr 1
    · unfold CL
      apply ssum_congr
      intro c _
      rw [show 0 - c - (0 - b) = b - c by omega]
      congr 2
      exact decide_eq_decide.2 (by omega)
    · apply ssum_congr
      intro j _
      by_cases hj : (0 : Int) < j
      · rw [if_pos (decide_eq_true hj), if_pos (show (1 : Int) ≤ j by omega),
          decide_eq_true (show 0 - b < j by omega), Bool.true_and,
          show j - (0 - b) = b + j by omega]
      · rw [if_neg (fun h => hj (of_decide_eq_true h)), if_neg (show ¬ (1 : Int) ≤ j by omega)]
  unfold E
  rw [show asm0 B₁ B₂ = refl 0 B₁ ++ B₂.filter (fun x => decide (0 < x)) from rfl]
  rw [ssum_append]
  rw [show ssum (fun i => CR I (refl 0 B₁ ++ B₂.filter (fun x => decide (0 < x))) i) (refl 0 B₁) =
    ssum (fun i => CR I (asm0 B₁ B₂) i) (refl 0 B₁) from rfl, ssum_refl, ssum_congr e2, ssum_add]
  rw [show ssum (fun i => CR I (refl 0 B₁ ++ B₂.filter (fun x => decide (0 < x))) i)
      (B₂.filter (fun x => decide (0 < x))) =
    ssum (fun i => CR I (asm0 B₁ B₂) i) (B₂.filter (fun x => decide (0 < x))) from rfl, ssum_congr e1]
  have hk : ssum (fun b => ssum (fun j => if 1 ≤ j then ind (I (b + j)) else 0) B₂) B₁ = kappa' I B₁ B₂ := by
    unfold kappa'
    rw [ssum_swap]
    apply ssum_congr
    intro j _
    by_cases hj : 1 ≤ j
    · rw [if_pos hj]; exact ssum_congr (fun i _ => by rw [if_pos hj])
    · rw [if_neg hj]; exact ssum_eq_zero (fun i _ => by rw [if_neg hj])
  have hE : ssum (fun b => CL I B₁ b) B₁ = ssum (fun b => CR I B₁ b) B₁ := (E_eq_sumCL I B₁).symm
  rw [hk, hE]

theorem rigid_asm0 (I : Int → Bool) {B₁ B₂ : List Int} (h : Pieces0 B₁ B₂) :
    Rigid I (asm0 B₁ B₂) 0 ↔ RigidSet I B₁ ∧ RigidSet I B₂ ∧ kappa I B₁ B₂ % 2 = 0 := by
  have h' := h
  obtain ⟨h1, _, h3, _, h5⟩ := h'
  unfold Rigid
  rw [show min (0 : Int) 0 = 0 from rfl, show max (0 : Int) 0 = 0 from rfl]
  have hR1 : (∀ i ∈ asm0 B₁ B₂, i ≤ 0 → CL I (asm0 B₁ B₂) i % 2 = 0) ↔ RigidSet I B₁ := by
    constructor
    · intro c b hb
      have := c (-b) ((decode01 h b).1 hb).2 (by have := h1 b hb; omega)
      rwa [CL_asm0 I b (h1 b hb)] at this
    · intro r i hi hle
      rcases (mem_asm0 B₁ B₂ i).1 hi with e | e
      · have := CL_asm0 (B₁ := B₁) (B₂ := B₂) I (-i) (by omega)
        rw [show - -i = i by omega] at this
        rw [this]; exact r _ e
      · omega
  have hR2 : (∀ i ∈ asm0 B₁ B₂, 0 ≤ i → CR I (asm0 B₁ B₂) i % 2 = 0) ↔ RigidSet I B₂ := by
    constructor
    · intro c x hx
      have := c x ((decode02 h x).1 hx).2 (h3 x hx)
      rwa [CR_asm0 I h1 x (h3 x hx)] at this
    · intro r i hi hge
      rw [CR_asm0 I h1 i hge]
      exact r i ((decode02 h i).2 ⟨hge, hi⟩)
  rw [hR1, hR2]
  constructor
  · rintro ⟨r1, r2, r3⟩
    refine ⟨r1, r2, ?_⟩
    have hE := r3 rfl
    rw [E_asm0 I h] at hE
    have e1 : ssum (fun b => CR I B₁ b) B₁ % 2 = 0 := ssum_even (fun b hb => r1 b hb)
    have e2 : ssum (fun c => CR I B₂ c) (B₂.filter (fun x => decide (0 < x))) % 2 = 0 :=
      ssum_even (fun c hc => r2 c (List.mem_filter.1 hc).1)
    have := kappa_par I h r2
    omega
  · rintro ⟨r1, r2, r3⟩
    refine ⟨r1, r2, fun _ => ?_⟩
    rw [E_asm0 I h]
    have e1 : ssum (fun b => CR I B₁ b) B₁ % 2 = 0 := ssum_even (fun b hb => r1 b hb)
    have e2 : ssum (fun c => CR I B₂ c) (B₂.filter (fun x => decide (0 < x))) % 2 = 0 :=
      ssum_even (fun c hc => r2 c (List.mem_filter.1 hc).1)
    have := kappa_par I h r2
    omega

/-! ## Every sorted A splits -/

def pcL (A : List Int) : List Int := refl 0 (A.filter (fun x => decide (x ≤ 0)))
def pcR (A : List Int) : List Int := A.filter (fun x => decide (0 ≤ x))

theorem split0_pieces {A : List Int} (hs : Sorted A) : Pieces0 (pcL A) (pcR A) := by
  refine ⟨fun x hx => ?_, sorted_refl 0 (sorted_filter _ hs), fun x hx => ?_, sorted_filter _ hs, ?_⟩
  · unfold pcL at hx; rw [mem_refl, List.mem_filter] at hx
    have := of_decide_eq_true hx.2; omega
  · unfold pcR at hx; rw [List.mem_filter] at hx
    exact of_decide_eq_true hx.2
  · unfold pcL pcR
    rw [mem_refl, List.mem_filter, List.mem_filter, show (0 : Int) - 0 = 0 from rfl]

theorem split0_asm {A : List Int} (hs : Sorted A) : asm0 (pcL A) (pcR A) = A := by
  apply sorted_ext (sorted_asm0 (split0_pieces hs)) hs
  intro x
  rw [mem_asm0]
  unfold pcL pcR
  rw [mem_refl, List.mem_filter, List.mem_filter, show (0 : Int) - -x = x by omega]
  constructor
  · rintro (h | ⟨_, h, _⟩)
    · exact h.1
    · exact h
  · intro h
    by_cases h1 : x ≤ 0
    · exact Or.inl ⟨h, decide_eq_true h1⟩
    · exact Or.inr ⟨by omega, h, decide_eq_true (by omega)⟩

end BodartDecZero
