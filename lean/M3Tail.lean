/-
M3Tail.lean  --  Mathlib-free (Lean core v4.13.0).  Imports M3Paths.

paper2b app:travel, eq:app-transfer and Lemma M3:lem:sign, for an abstract far end.

A far end is a family of weighted sets FarP σ t (σ = sign of the last travel deposit, t its
magnitude) with GF Λ_t for BOTH signs σ = ±1 (hypothesis eq:app-Finv; verified for the real
far ends in M3FarPos / M3FarNeg).  A tail (s) is: a path ds from s to t, the last deposit
dl = ±(2t+1), and a far configuration f for (sign dl, t).  Weight
  pathW ds t + (2 + 2t) + fw f ,   cuts  fc f.
  * `tail_gf`  : Σ_{tails(s)} = Σ_t Res(s,t) · 2 x^{2+2t} Λ_t      (eq:app-transfer);
  * `tail_half`: the tails whose FIRST travel deposit is positive, resp. negative, have the
                 same GF X_s, hence Σ_{tails(s)} = 2 X_s (lem:sign; for |k| = 1 the first and
                 last deposit coincide and this is where eq:app-Finv is used).
-/
import M3Paths

namespace M3

set_option linter.unusedSectionVars false

section
variable {β : Type} [DecidableEq β] (FarP : Int → Nat → β → Prop) (fw fc : β → Nat)

def LastP (t : Nat) (y : Int × β) : Prop :=
  (y.1 = 2 * (t : Int) + 1 ∧ FarP 1 t y.2) ∨ (y.1 = -(2 * (t : Int) + 1) ∧ FarP (-1) t y.2)

def TailP (s : Nat) (x : List Int × (Int × β)) : Prop := ∃ t, PathP s t x.1 ∧ LastP FarP t x.2

def tailW (x : List Int × (Int × β)) : Nat := pathW x.1 (mag x.2.1) + (2 + 2 * mag x.2.1 + fw x.2.2)

def tailC (x : List Int × (Int × β)) : Nat := fc x.2.2

theorem last_mag {t : Nat} {y : Int × β} (h : LastP FarP t y) : mag y.1 = t := by
  rcases h with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
  · exact (mag_odd t).1
  · exact (mag_odd t).2


theorem last_gf (Lam : Nat → PS)
    (hfar : ∀ t, IsGF (FarP 1 t) fw fc (Lam t) ∧ IsGF (FarP (-1) t) fw fc (Lam t)) (t : Nat) :
    IsGF (LastP FarP t) (fun y => 2 + 2 * t + fw y.2) (fun y => fc y.2) (mulMono (2 + 2 * t) 0 2 (Lam t)) := by
  have h1 := gf_image (fun f => (2 * (t : Int) + 1, f)) (fun a b e => by simpa using e)
    (w' := fun y : Int × β => 2 + 2 * t + fw y.2) (c' := fun y => fc y.2)
    (fun f _ => ⟨by dsimp only; omega, by dsimp only; omega⟩) (gf_shift (2 + 2 * t) 0 (hfar t).1)
  have h2 := gf_image (fun f => (-(2 * (t : Int) + 1), f)) (fun a b e => by simpa using e)
    (w' := fun y : Int × β => 2 + 2 * t + fw y.2) (c' := fun y => fc y.2)
    (fun f _ => ⟨by dsimp only; omega, by dsimp only; omega⟩) (gf_shift (2 + 2 * t) 0 (hfar t).2)
  have h3 := gf_or (fun y ⟨f, _, e⟩ ⟨f', _, e'⟩ => by rw [e] at e'; simp at e'; omega) h1 h2
  rw [mulMono_two]
  refine gf_congr (fun y => ?_) (fun _ _ => ⟨rfl, rfl⟩) h3
  constructor
  · rintro (⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩)
    · exact Or.inl ⟨rfl, hf⟩
    · exact Or.inr ⟨rfl, hf⟩
  · rintro (⟨e, hf⟩ | ⟨e, hf⟩)
    · exact Or.inl ⟨y.2, hf, by rw [← e]⟩
    · exact Or.inr ⟨y.2, hf, by rw [← e]⟩

/-- **eq:app-transfer**: Σ over tails from s = Σ_t Res(s,t) · 2x^{2+2t} Λ_t -/
theorem tail_gf (Lam : Nat → PS)
    (hfar : ∀ t, IsGF (FarP 1 t) fw fc (Lam t) ∧ IsGF (FarP (-1) t) fw fc (Lam t)) (s : Nat) :
    IsGF (TailP FarP s) (tailW fw) (tailC fc) (tsum (fun t => mul (Res s t) (mulMono (2 + 2 * t) 0 2 (Lam t)))) := by
  have hT : ∀ t, IsGF (fun x : List Int × (Int × β) => PathP s t x.1 ∧ LastP FarP t x.2) (tailW fw) (tailC fc)
      (mul (Res s t) (mulMono (2 + 2 * t) 0 2 (Lam t))) := fun t => by
    have hp := gf_prod (paths_gf s t) (last_gf FarP fw fc Lam hfar t)
    exact gf_congr (w' := tailW fw) (c' := tailC fc) (fun _ => Iff.rfl)
      (fun x h => ⟨by simp only [tailW, last_mag FarP h.2], by simp [tailC]⟩) hp
  refine gf_congr (fun x => Iff.rfl) (fun _ _ => ⟨rfl, rfl⟩)
    (gf_iUnion (fun t t' x htt h1 h2 => htt ((last_mag FarP h1.2).symm.trans (last_mag FarP h2.2)))
      (fun t x h => by simp only [tailW, last_mag FarP h.2]; omega) hT)

def negHead : List Int → List Int
  | [] => []
  | d :: r => (-d) :: r

theorem negHead_inv (l : List Int) : negHead (negHead l) = l := by
  cases l <;> simp [negHead]

theorem pathW_negHead (l : List Int) (t : Nat) : pathW (negHead l) t = pathW l t := by
  cases l with
  | nil => rfl
  | cons d r => simp only [negHead, pathW, mag, Int.natAbs_neg]

theorem path_negHead {s t : Nat} {l : List Int} (h : PathP s t l) : PathP s t (negHead l) := by
  cases l with
  | nil => exact h
  | cons d r =>
    refine ⟨fun e he => ?_, fun h' => by simp [negHead] at h', fun e r' h' => ?_⟩
    · simp only [negHead] at he
      rcases List.mem_cons.1 he with e' | e'
      · have := h.1 d (List.mem_cons_self d r); omega
      · exact h.1 e (List.mem_cons_of_mem d e')
    · simp only [negHead] at h'; simp at h'; rw [← h'.1]
      have := h.2.2 d r rfl; simp only [mag] at this ⊢; omega

/-- first travel deposit: head of ds, or the last deposit if ds = [] -/
def firstDep (x : List Int × (Int × β)) : Int := x.1.headD x.2.1

/-- **lem:sign**: both signs of the first travel deposit give the same GF -/
theorem tail_half (Lam : Nat → PS)
    (hfar : ∀ t, IsGF (FarP 1 t) fw fc (Lam t) ∧ IsGF (FarP (-1) t) fw fc (Lam t)) (s : Nat) : ∃ X : PS,
    IsGF (fun x => TailP FarP s x ∧ 0 < firstDep x) (tailW fw) (tailC fc) X ∧
    IsGF (fun x => TailP FarP s x ∧ firstDep x < 0) (tailW fw) (tailC fc) X := by
  -- the length-one tails
  have hA : ∀ σ : Int, (σ = 1 ∨ σ = -1) → IsGF (fun x : List Int × (Int × β) =>
      x.1 = [] ∧ x.2.1 = σ * (2 * (s : Int) + 1) ∧ FarP σ s x.2.2) (tailW fw) (tailC fc)
      (mulMono (2 + 2 * s) 0 1 (Lam s)) := by
    intro σ hσ
    have hF : IsGF (FarP σ s) fw fc (Lam s) := by rcases hσ with rfl | rfl; exact (hfar s).1; exact (hfar s).2
    have := gf_image (fun f => (([] : List Int), (σ * (2 * (s : Int) + 1), f))) (fun a b e => by simpa using e)
      (w' := tailW fw) (c' := tailC fc) (fun f _ => by
        simp only [tailW, tailC, pathW]
        have : mag (σ * (2 * (s : Int) + 1)) = s := by
          rcases hσ with rfl | rfl
          · rw [Int.one_mul]; exact (mag_odd s).1
          · rw [show (-1 : Int) * (2 * (s : Int) + 1) = -(2 * (s : Int) + 1) by omega]; exact (mag_odd s).2
        rw [this]; omega) (gf_shift (2 + 2 * s) 0 hF)
    refine gf_congr (fun x => ⟨fun ⟨f, hf, e⟩ => by rw [e]; exact ⟨rfl, rfl, hf⟩,
      fun ⟨h1, h2, h3⟩ => ⟨x.2.2, h3, by rw [← h1, ← h2]⟩⟩) (fun _ _ => ⟨rfl, rfl⟩) this
  -- the longer tails with first deposit +(2s+1); their GF Y exists as a subset of all tails
  let Cp : List Int × (Int × β) → Prop := fun x => TailP FarP s x ∧ ∃ r, x.1 = (2 * (s : Int) + 1) :: r
  let Cn : List Int × (Int × β) → Prop := fun x => TailP FarP s x ∧ ∃ r, x.1 = (-(2 * (s : Int) + 1)) :: r
  obtain ⟨Y, hY⟩ := gf_sub (tail_gf FarP fw fc Lam hfar s) (q := Cp) (fun x h => h.1)
  have hYn : IsGF Cn (tailW fw) (tailC fc) Y := by
    have := gf_image (fun x : List Int × (Int × β) => (negHead x.1, x.2))
      (fun a b e => by
        have e1 := congrArg (fun y => negHead y.1) e; have e2 := congrArg Prod.snd e
        simp only [negHead_inv] at e1; exact Prod.ext e1 e2)
      (w' := tailW fw) (c' := tailC fc) (fun x _ => ⟨by simp only [tailW, pathW_negHead], rfl⟩) hY
    refine gf_congr (fun x => ⟨?_, ?_⟩) (fun _ _ => ⟨rfl, rfl⟩) this
    · rintro ⟨y, ⟨⟨t, hp, hl⟩, r, hr⟩, rfl⟩
      exact ⟨⟨t, path_negHead hp, hl⟩, r, by simp [hr, negHead]⟩
    · rintro ⟨⟨t, hp, hl⟩, r, hr⟩
      refine ⟨(negHead x.1, x.2), ⟨⟨t, path_negHead hp, hl⟩, r, by simp [hr, negHead]⟩, ?_⟩
      simp [negHead_inv]
  have dis : ∀ σ : Int, ∀ (C : List Int × (Int × β) → Prop), (∀ x, C x → x.1 ≠ []) →
      ∀ x, (x.1 = [] ∧ x.2.1 = σ * (2 * (s : Int) + 1) ∧ FarP σ s x.2.2) → ¬ C x :=
    fun σ C hC x h1 h2 => hC x h2 h1.1
  have hp := gf_or (dis 1 Cp (fun x h => by obtain ⟨r, e⟩ := h.2; rw [e]; simp)) (hA 1 (Or.inl rfl)) hY
  have hn := gf_or (dis (-1) Cn (fun x h => by obtain ⟨r, e⟩ := h.2; rw [e]; simp)) (hA (-1) (Or.inr rfl)) hYn
  refine ⟨_, gf_congr (fun x => ?_) (fun _ _ => ⟨rfl, rfl⟩) hp, gf_congr (fun x => ?_) (fun _ _ => ⟨rfl, rfl⟩) hn⟩
  · constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨ht, r, hr⟩)
      · refine ⟨⟨s, ⟨fun d hd => by rw [h1] at hd; simp at hd, fun _ => rfl, fun d r h => by rw [h1] at h; simp at h⟩,
          Or.inl ⟨by rw [h2]; omega, by simpa using h3⟩⟩, ?_⟩
        simp only [firstDep, h1, List.headD, h2]; omega
      · exact ⟨ht, by simp only [firstDep, hr, List.headD]; omega⟩
    · rintro ⟨⟨t, hpt, hl⟩, hpos⟩
      cases h : x.1 with
      | nil =>
        have hst := hpt.2.1 h; subst hst
        rw [firstDep, h] at hpos; simp only [List.headD] at hpos
        rcases hl with ⟨e, hf⟩ | ⟨e, _⟩
        · left; exact ⟨rfl, by rw [e]; omega, by simpa using hf⟩
        · omega
      | cons d r =>
        right
        refine ⟨⟨t, hpt, hl⟩, r, ?_⟩
        rw [firstDep, h] at hpos; simp only [List.headD] at hpos
        have hm := hpt.2.2 d r h; have ho := hpt.1 d (by rw [h]; exact List.mem_cons_self d r)
        simp only [mag] at hm; rw [h]; congr 1; omega
  · constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨ht, r, hr⟩)
      · refine ⟨⟨s, ⟨fun d hd => by rw [h1] at hd; simp at hd, fun _ => rfl, fun d r h => by rw [h1] at h; simp at h⟩,
          Or.inr ⟨by rw [h2]; omega, by simpa using h3⟩⟩, ?_⟩
        simp only [firstDep, h1, List.headD, h2]; omega
      · exact ⟨ht, by simp only [firstDep, hr, List.headD]; omega⟩
    · rintro ⟨⟨t, hpt, hl⟩, hneg⟩
      cases h : x.1 with
      | nil =>
        have hst := hpt.2.1 h; subst hst
        rw [firstDep, h] at hneg; simp only [List.headD] at hneg
        rcases hl with ⟨e, _⟩ | ⟨e, hf⟩
        · omega
        · left; exact ⟨rfl, by rw [e]; omega, by simpa using hf⟩
      | cons d r =>
        right
        refine ⟨⟨t, hpt, hl⟩, r, ?_⟩
        rw [firstDep, h] at hneg; simp only [List.headD] at hneg
        have hm := hpt.2.2 d r h; have ho := hpt.1 d (by rw [h]; exact List.mem_cons_self d r)
        simp only [mag] at hm; rw [h]; congr 1; omega

end

end M3
