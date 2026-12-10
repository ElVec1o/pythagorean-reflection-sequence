/-
M3SecPM.lean  --  Mathlib-free (Lean core v4.13.0).  Imports M3Junc, M3Tail.

paper2b app:kpos and app:kneg: the sector sums for k > 0 and k < 0, over configurations
  k > 0:  x = (c^L, (ds, (dl, (D, ε, δ, c^R))))   travel word ds ++ [dl], D = dl,
  k < 0:  x = ((D_1, c^R), (ds, (dl, (D, ε, δ, c^L))))   D_1 = first travel deposit, D = dl,
with weight (near end) + (travel block, +1) + (far end) - 1, the travel block's x^{-1}
(lem:travel) being the final `-1`.
  * `secPos_gf` :  Σ_{k>0 configurations} = x^{-1} ⟨μ, (I-T)^{-1} D_e λ⟩ = W_+ ;
  * `secNeg_gf` :  Σ_{k<0 configurations} = x^{-1} ⟨½E, (I-T)^{-1} D_e λ⟩ = W_- .
The identification of these configurations with the elements g ∈ G of the sector, weight for
weight, is M3Link.
-/
import M3Port.Junc
import M3Port.Tail

namespace M3

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

/-- x^{-1}: lowering every weight by one -/
theorem gf_down {α : Type} [DecidableEq α] {p : α → Prop} {w c : α → Nat} {F : PS}
    (h : IsGF p w c F) (h1 : ∀ a, p a → 1 ≤ w a) : IsGF p (fun a => w a - 1) c (shiftDown F) := by
  intro n m
  obtain ⟨k, hk, e⟩ := h (n + 1) m
  refine ⟨k, card_congr (fun a => ⟨fun ⟨hp, h2, h3⟩ => ⟨hp, by have := h1 a hp; dsimp only; omega, h3⟩,
    fun ⟨hp, h2, h3⟩ => ⟨hp, by have := h1 a hp; dsimp only at h2; omega, h3⟩⟩) hk, e⟩

theorem tail_first {β : Type} [DecidableEq β] {FarP : Int → Nat → β → Prop} {s : Nat} {x : List Int × (Int × β)}
    (h : TailP FarP s x) : mag (firstDep x) = s ∧ (firstDep x) % 2 = 1 := by
  obtain ⟨t, hp, hl⟩ := h
  simp only [firstDep]
  cases e : x.1 with
  | nil =>
    have := hp.2.1 e; subst this
    simp only [List.headD]
    have := last_mag FarP hl
    refine ⟨this, ?_⟩
    rcases hl with ⟨e', _⟩ | ⟨e', _⟩ <;> rw [e'] <;> omega
  | cons d r =>
    simp only [List.headD]
    exact ⟨hp.2.2 d r e, hp.1 d (by rw [e]; exact List.mem_cons_self)⟩

theorem farPos_hyp (P : Nat → PS) (hP : IsBulkSol P) :
    ∀ t, IsGF (FarPosP 1 t) farPosW farPosC (lamV P t) ∧ IsGF (FarPosP (-1) t) farPosW farPosC (lamV P t) :=
  fun t => ⟨farPos_gf P hP 1 (Or.inl rfl) t, farPos_gf P hP (-1) (Or.inr rfl) t⟩

theorem farNeg_hyp (P : Nat → PS) (hP : IsBulkSol P) :
    ∀ t, IsGF (FarNegP 1 t) farNegW farNegC (lamV P t) ∧ IsGF (FarNegP (-1) t) farNegW farNegC (lamV P t) :=
  fun t => ⟨farNeg_gf P hP 1 (Or.inl rfl) t, farNeg_gf P hP (-1) (Or.inr rfl) t⟩

/-! ### sector k > 0 -/

abbrev PosX := List Int × (List Int × (Int × Cfg))

def SecPosP (x : PosX) : Prop := Valid x.1 ∧ ∃ s, TailP FarPosP s x.2
def secPosW (x : PosX) : Nat :=
  wl x.1 + max (x.1.headD 0 - 1).natAbs (firstDep x.2).natAbs + tailW farPosW x.2 - 1
def secPosC (x : PosX) : Nat := gl x.1 + farPosC x.2.2.2

theorem secPos_gf (P : Nat → PS) (hP : IsBulkSol P) : IsGF SecPosP secPosW secPosC (Wp P) := by
  have hs : ∀ s, IsGF (fun x : PosX => Valid x.1 ∧ TailP FarPosP s x.2)
      (fun x => wl x.1 + max (x.1.headD 0 - 1).natAbs (firstDep x.2).natAbs + tailW farPosW x.2)
      (fun x => secPosC x) (mul (muV P s) (GV P s)) := by
    intro s
    have h := gf_prod (nearPos_gf P hP s) (tail_gf FarPosP farPosW farPosC (lamV P) (farPos_hyp P hP) s)
    refine gf_congr (w' := fun x : PosX => wl x.1 + max (x.1.headD 0 - 1).natAbs (firstDep x.2).natAbs
      + tailW farPosW x.2) (c' := secPosC) (fun _ => Iff.rfl) (fun x hx => ⟨?_, ?_⟩) h
    · have := tail_first hx.2
      have e : (firstDep x.2).natAbs = 2 * s + 1 := by have := this.1; simp only [mag] at this; omega
      dsimp only; rw [e]
    · simp only [secPosC, tailC]
  have hu := gf_iUnion (fun s s' x hss h1 h2 => hss ((tail_first h1.2).1.symm.trans (tail_first h2.2).1))
    (fun s x hx => by
      have := tail_first hx.2
      have : s ≤ (firstDep x.2).natAbs := by have := this.1; simp only [mag] at this; omega
      show s ≤ _ ; omega) hs
  have hd := gf_down hu (fun x ⟨s, _, ht⟩ => by
    have := tail_first ht; simp only [tailW]; omega)
  exact gf_congr (fun x => ⟨fun ⟨s, h1, h2⟩ => ⟨h1, s, h2⟩, fun ⟨h1, s, h2⟩ => ⟨s, h1, h2⟩⟩)
    (fun x _ => ⟨by simp only [secPosW], rfl⟩) hd

/-! ### sector k < 0 -/

abbrev NegX := (Int × List Int) × (List Int × (Int × Cfg))

def SecNegP (x : NegX) : Prop := Valid x.1.2 ∧ x.1.1 = firstDep x.2 ∧ ∃ s, TailP FarNegP s x.2
def secNegW (x : NegX) : Nat := nearNegW x.1 + tailW farNegW x.2 - 1
def secNegC (x : NegX) : Nat := nearNegC x.1 + farNegC x.2.2.2

theorem mul_add_right (f g h : PS) : mul f (add g h) = add (mul f g) (mul f h) := by
  funext n m; simp only [mul, add]
  rw [← fsum_add]; apply fsum_congr; intro i _
  rw [← fsum_add]; apply fsum_congr; intro j _
  rw [Int.mul_add]

theorem secNeg_gf (P : Nat → PS) (hP : IsBulkSol P) : IsGF SecNegP secNegW secNegC (Wm P) := by
  have hfar := farNeg_hyp P hP
  -- X_s: tails with a fixed sign of the first deposit
  have hX : ∀ s, ∃ X : PS, GV P s = add X X ∧
      IsGF (fun x => TailP FarNegP s x ∧ 0 < firstDep x) (tailW farNegW) (tailC farNegC) X ∧
      IsGF (fun x => TailP FarNegP s x ∧ firstDep x < 0) (tailW farNegW) (tailC farNegC) X := by
    intro s
    obtain ⟨X, h1, h2⟩ := tail_half FarNegP farNegW farNegC (lamV P) hfar s
    refine ⟨X, gf_unique (tail_gf FarNegP farNegW farNegC (lamV P) hfar s) ?_, h1, h2⟩
    have := gf_or (fun x a b => by omega) h1 h2
    refine gf_congr (fun x => ⟨fun h => ?_, fun h => ?_⟩) (fun _ _ => ⟨rfl, rfl⟩) this
    · rcases h with h | h <;> exact h.1
    · have := (tail_first h).2
      by_cases g : 0 < firstDep x
      · exact Or.inl ⟨h, g⟩
      · exact Or.inr ⟨h, by omega⟩
  obtain ⟨X, hXs⟩ : ∃ X : Nat → PS, ∀ s, GV P s = add (X s) (X s) ∧
      IsGF (fun x => TailP FarNegP s x ∧ 0 < firstDep x) (tailW farNegW) (tailC farNegC) (X s) ∧
      IsGF (fun x => TailP FarNegP s x ∧ firstDep x < 0) (tailW farNegW) (tailC farNegC) (X s) :=
    ⟨fun s => Classical.choose (hX s), fun s => Classical.choose_spec (hX s)⟩
  have hs : ∀ s, IsGF (fun x : NegX => Valid x.1.2 ∧ x.1.1 = firstDep x.2 ∧ TailP FarNegP s x.2)
      (fun x => nearNegW x.1 + tailW farNegW x.2) secNegC (mul (EV P s) (X s)) := by
    intro s
    have nn := nearNeg_gf P hP s
    have hp := gf_prod nn.1 (hXs s).2.1
    have hn := gf_prod nn.2.1 (hXs s).2.2
    have ho := gf_or (fun x a b => by have := a.1.1; have := b.1.1; omega) hp hn
    rw [← nn.2.2, mul_add_left]
    refine gf_congr (w' := fun x : NegX => nearNegW x.1 + tailW farNegW x.2) (c' := secNegC)
      (fun x => ⟨fun h => ?_, fun h => ?_⟩) (fun x _ => ⟨rfl, by simp only [secNegC, tailC]⟩) ho
    · rcases h with ⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2⟩, h3, h4⟩
      · have := tail_first h3; simp only [mag] at this
        exact ⟨h2, by rw [h1]; omega, h3⟩
      · have := tail_first h3; simp only [mag] at this
        exact ⟨h2, by rw [h1]; omega, h3⟩
    · obtain ⟨h1, h2, h3⟩ := h
      have := tail_first h3; simp only [mag] at this
      by_cases g : 0 < firstDep x.2
      · exact Or.inl ⟨⟨by rw [h2]; omega, h1⟩, h3, g⟩
      · exact Or.inr ⟨⟨by rw [h2]; omega, h1⟩, h3, by omega⟩
  have hu := gf_iUnion (fun s s' x hss h1 h2 => hss ((tail_first h1.2.2).1.symm.trans (tail_first h2.2.2).1))
    (fun s x hx => by
      have := tail_first hx.2.2; simp only [mag] at this
      have e := hx.2.1
      show s ≤ nearNegW x.1 + tailW farNegW x.2
      simp only [nearNegW, tailW]; rw [e]; omega) hs
  have hd := gf_down hu (fun x ⟨s, _, _, ht⟩ => by have := tail_first ht; simp only [tailW]; omega)
  refine gf_congr (fun x => ⟨fun ⟨s, h1, h2, h3⟩ => ⟨h1, h2, s, h3⟩, fun ⟨h1, h2, s, h3⟩ => ⟨s, h1, h2, h3⟩⟩)
    (fun x _ => ⟨by simp only [secNegW], rfl⟩) (gf_eq hd ?_)
  -- Σ_s E_s X_s = ½ Σ_s E_s GV_s
  show shiftDown _ = shiftDown (halfPS (pairE P))
  unfold pairE
  funext n m
  simp only [shiftDown, halfPS, tsum]
  have : ∀ k, mul (EV P k) (GV P k) (n + 1) m = 2 * mul (EV P k) (X k) (n + 1) m := by
    intro k; rw [(hXs k).1, mul_add_right]; simp only [add]; omega
  rw [fsum_congr (fun k _ => this k), fsum_mul_left]; omega

end M3
