/-
M3Junc.lean  --  Mathlib-free (Lean core v4.13.0).  Imports M3Ends.

The junction ends of paper2b app:kpos and app:kneg, as weighted sets of configurations, with
the junction-site costs and cut indicators exactly as in M3Junction.pointwise_pos/neg
(written with v = c_1 = head of the chain, ℓ>0 / r>0 = chain nonempty).

Far ends (configuration f = (D, ε, δ, chain), D = the last travel deposit):
  * `farPos_gf` (eq:app-k+far): for D = σ(2t+1), σ = ±1:
        Σ_{ε,δ,c^R} x^{ℓ(c^R) + max(|D+ε d0|, |v-ε d1|)} y^{γ(c^R) + [δ=0 ∧ D=-ε ∧ v=0 ∧ r>0]} = λ_t;
  * `farNeg_gf` (eq:app-k-far): for D = σ(2t+1):
        Σ_{ε,δ,c^L} x^{ℓ(c^L) + max(|u+ε d0|, |D-ε d1|)} y^{γ(c^L) + [δ=1 ∧ u=0 ∧ D=ε ∧ ℓ>0]} = λ_t.
So hypothesis eq:app-Finv holds in both sectors (the GF does not depend on σ).
Near ends:
  * `nearPos_gf` (eq:app-k+near): Σ_{c^L} x^{ℓ + max(|u-1|, 2s+1)} y^{γ} = μ_s;
  * `nearNeg_gf` (eq:app-k-near): for D_1 = σ(2s+1) the sum over c^R of
        x^{ℓ + max(|D_1 - 1|, |v|)} y^{γ + [D_1=1 ∧ v=0 ∧ r>0]} is N(σ), and N(+1) + N(-1) = E_s.
-/
import M3Port.Ends

namespace M3

def dz (δ : Bool) : Int := if δ then 0 else 1
def dOne (δ : Bool) : Int := if δ then 1 else 0

theorem kind1_iff (L : List Int) (hv : Valid L) : kindOf L = 1 ↔ (L.headD 0 = 0 ∧ L ≠ []) := by
  have h := kind_head L hv
  constructor
  · intro e; rw [e] at h; exact ⟨h.1, fun e' => by have := h.2.1 e'; omega⟩
  · rintro ⟨h1, h2⟩
    cases L with
    | nil => exact absurd rfl h2
    | cons x t =>
      simp at h1; subst h1
      simp [kindOf]

abbrev Cfg := Int × (Int × (Bool × List Int))

/-- the image of the chain set at fixed (D, ε, δ) -/
theorem chain_img {F : PS} {w c : List Int → Nat} {W C : Cfg → Nat} (D ε : Int) (δ : Bool)
    (h : IsGF Valid w c F) (hw : ∀ L, Valid L → W (D, ε, δ, L) = w L ∧ C (D, ε, δ, L) = c L) :
    IsGF (fun f : Cfg => f.1 = D ∧ f.2.1 = ε ∧ f.2.2.1 = δ ∧ Valid f.2.2.2) W C F := by
  have := gf_image (fun L => ((D, ε, δ, L) : Cfg)) (fun a b e => by simpa using e)
    (w' := W) (c' := C) (fun L hv => hw L hv) h
  refine gf_congr (fun f => ⟨fun ⟨L, hv, e⟩ => by rw [e]; exact ⟨rfl, rfl, rfl, hv⟩,
    fun ⟨h1, h2, h3, h4⟩ => ⟨f.2.2.2, h4, by rw [← h1, ← h2, ← h3]⟩⟩) (fun _ _ => ⟨rfl, rfl⟩) this

/-- union of the four (ε, δ) parts -/
theorem four_union {W C : Cfg → Nat} (D : Int) (σ : Int) (hσ : σ = 1 ∨ σ = -1) {F1 F2 F3 F4 : PS}
    (h1 : IsGF (fun f : Cfg => f.1 = D ∧ f.2.1 = 1 ∧ f.2.2.1 = true ∧ Valid f.2.2.2) W C F1)
    (h2 : IsGF (fun f : Cfg => f.1 = D ∧ f.2.1 = -1 ∧ f.2.2.1 = true ∧ Valid f.2.2.2) W C F2)
    (h3 : IsGF (fun f : Cfg => f.1 = D ∧ f.2.1 = σ ∧ f.2.2.1 = false ∧ Valid f.2.2.2) W C F3)
    (h4 : IsGF (fun f : Cfg => f.1 = D ∧ f.2.1 = -σ ∧ f.2.2.1 = false ∧ Valid f.2.2.2) W C F4) :
    IsGF (fun f : Cfg => f.1 = D ∧ (f.2.1 = 1 ∨ f.2.1 = -1) ∧ Valid f.2.2.2) W C
      (add (add F1 F2) (add F3 F4)) := by
  have a := gf_or (fun f x y => by have := x.2.1; have := y.2.1; omega) h1 h2
  have b := gf_or (fun f x y => by have := x.2.1; have := y.2.1; omega) h3 h4
  have c := gf_or (fun f x y => by
    rcases x with x | x <;> rcases y with y | y
    all_goals (have := x.2.2.1; have := y.2.2.1; rw [this] at *; simp_all)) a b
  refine gf_congr (fun f => ⟨?_, ?_⟩) (fun _ _ => ⟨rfl, rfl⟩) c
  · rintro ((⟨a1, a2, _, a4⟩ | ⟨a1, a2, _, a4⟩) | (⟨a1, a2, _, a4⟩ | ⟨a1, a2, _, a4⟩))
    · exact ⟨a1, Or.inl a2, a4⟩
    · exact ⟨a1, Or.inr a2, a4⟩
    · exact ⟨a1, by omega, a4⟩
    · exact ⟨a1, by omega, a4⟩
  · rintro ⟨a1, a2, a4⟩
    cases hd : f.2.2.1
    · right
      rcases hσ with rfl | rfl <;> rcases a2 with e | e
      · exact Or.inl ⟨a1, e, rfl, a4⟩
      · exact Or.inr ⟨a1, by omega, rfl, a4⟩
      · exact Or.inr ⟨a1, by omega, rfl, a4⟩
      · exact Or.inl ⟨a1, e, rfl, a4⟩
    · left
      rcases a2 with e | e
      · exact Or.inl ⟨a1, e, rfl, a4⟩
      · exact Or.inr ⟨a1, e, rfl, a4⟩

theorem lam_eq (P : Nat → PS) (t : Nat) :
    add (add (muV P t) (muV P t)) (add (Ehalf P (2 * t + 2) false) (Ehalf P (2 * t) (decide (t = 0))))
      = lamV P t := by
  simp only [lamV]; rw [E_split]; funext n m; simp only [add]; omega

/-! ### far end, k > 0 -/

def farPosW (f : Cfg) : Nat :=
  wl f.2.2.2 + max (f.1 + f.2.1 * dz f.2.2.1).natAbs (f.2.2.2.headD 0 - f.2.1 * dOne f.2.2.1).natAbs
def farPosC (f : Cfg) : Nat :=
  gl f.2.2.2 + (if f.2.2.1 = false ∧ f.1 = -f.2.1 ∧ f.2.2.2.headD 0 = 0 ∧ f.2.2.2 ≠ [] then 1 else 0)
def FarPosP (σ : Int) (t : Nat) (f : Cfg) : Prop :=
  f.1 = σ * (2 * (t : Int) + 1) ∧ (f.2.1 = 1 ∨ f.2.1 = -1) ∧ Valid f.2.2.2

theorem farPos_gf (P : Nat → PS) (hP : IsBulkSol P) (σ : Int) (hσ : σ = 1 ∨ σ = -1) (t : Nat) :
    IsGF (FarPosP σ t) farPosW farPosC (lamV P t) := by
  have hc : ∀ L : List Int, Valid L → (L.headD 0 = 0 ∧ L ≠ [] ↔ kindOf L = 1) := fun L hv => (kind1_iff L hv).symm
  rw [← lam_eq]
  apply four_union _ σ hσ
  · refine chain_img _ _ _ (chain_mu P hP t 1 (Or.inl rfl)) (fun L hv => ⟨?_, ?_⟩)
    · simp only [farPosW, dz, dOne, if_true]; rcases hσ with rfl | rfl <;> omega
    · simp [farPosC]
  · refine chain_img _ _ _ (chain_mu P hP t (-1) (Or.inr rfl)) (fun L hv => ⟨?_, ?_⟩)
    · simp only [farPosW, dz, dOne, if_true]; rcases hσ with rfl | rfl <;> omega
    · simp [farPosC]
  · refine chain_img _ _ _ (chain_max P hP (2 * t + 2) false) (fun L hv => ⟨?_, ?_⟩)
    · simp only [farPosW, dz, dOne, Bool.false_eq_true, if_false]; rcases hσ with rfl | rfl <;> omega
    · simp only [farPosC, Bool.false_eq_true, false_and, if_false]
      rw [if_neg (by rcases hσ with rfl | rfl <;> omega)]
  · refine chain_img _ _ _ (chain_max P hP (2 * t) (decide (t = 0))) (fun L hv => ⟨?_, ?_⟩)
    · simp only [farPosW, dz, dOne, Bool.false_eq_true, if_false]; rcases hσ with rfl | rfl <;> omega
    · simp only [farPosC]
      have e1 : (σ * (2 * (t : Int) + 1) = - -σ) ↔ t = 0 := by rcases hσ with rfl | rfl <;> omega
      by_cases ht : t = 0
      · by_cases hk : kindOf L = 1
        · rw [if_pos ⟨by simp, e1.2 ht, (hc L hv).2 hk⟩, if_pos ⟨by simp [ht], hk⟩]
        · rw [if_neg (fun h => hk ((hc L hv).1 h.2.2)), if_neg (fun h => hk h.2)]
      · rw [if_neg (fun h => ht (e1.1 h.2.1)), if_neg (fun h => ht (by simpa using h.1))]

/-! ### far end, k < 0 -/

def farNegW (f : Cfg) : Nat :=
  wl f.2.2.2 + max (f.2.2.2.headD 0 + f.2.1 * dz f.2.2.1).natAbs (f.1 - f.2.1 * dOne f.2.2.1).natAbs
def farNegC (f : Cfg) : Nat :=
  gl f.2.2.2 + (if f.2.2.1 = true ∧ f.2.2.2.headD 0 = 0 ∧ f.1 = f.2.1 ∧ f.2.2.2 ≠ [] then 1 else 0)
def FarNegP (σ : Int) (t : Nat) (f : Cfg) : Prop :=
  f.1 = σ * (2 * (t : Int) + 1) ∧ (f.2.1 = 1 ∨ f.2.1 = -1) ∧ Valid f.2.2.2

theorem farNeg_gf (P : Nat → PS) (hP : IsBulkSol P) (σ : Int) (hσ : σ = 1 ∨ σ = -1) (t : Nat) :
    IsGF (FarNegP σ t) farNegW farNegC (lamV P t) := by
  have hc : ∀ L : List Int, Valid L → (L.headD 0 = 0 ∧ L ≠ [] ↔ kindOf L = 1) := fun L hv => (kind1_iff L hv).symm
  rw [← lam_eq]
  -- δ = false is the μ part (both ε), δ = true splits by ε = σ / -σ; reorder the four parts
  have hA := chain_img (W := farNegW) (C := farNegC) (σ * (2 * (t : Int) + 1)) 1 false
    (chain_mu P hP t (-1) (Or.inr rfl)) (fun L hv => ⟨by
      simp only [farNegW, dz, dOne, Bool.false_eq_true, if_false]; rcases hσ with rfl | rfl <;> omega,
      by simp [farNegC]⟩)
  have hB := chain_img (W := farNegW) (C := farNegC) (σ * (2 * (t : Int) + 1)) (-1) false
    (chain_mu P hP t 1 (Or.inl rfl)) (fun L hv => ⟨by
      simp only [farNegW, dz, dOne, Bool.false_eq_true, if_false]; rcases hσ with rfl | rfl <;> omega,
      by simp [farNegC]⟩)
  have hC := chain_img (W := farNegW) (C := farNegC) (σ * (2 * (t : Int) + 1)) (-σ) true
    (chain_max P hP (2 * t + 2) false) (fun L hv => ⟨by
      simp only [farNegW, dz, dOne, if_true]; rcases hσ with rfl | rfl <;> omega, by
      simp only [farNegC, Bool.false_eq_true, false_and, if_false]
      rw [if_neg (by rcases hσ with rfl | rfl <;> omega)]⟩)
  have hD := chain_img (W := farNegW) (C := farNegC) (σ * (2 * (t : Int) + 1)) σ true
    (chain_max P hP (2 * t) (decide (t = 0))) (fun L hv => ⟨by
      simp only [farNegW, dz, dOne, if_true]; rcases hσ with rfl | rfl <;> omega, by
      simp only [farNegC]
      have e1 : (σ * (2 * (t : Int) + 1) = σ) ↔ t = 0 := by rcases hσ with rfl | rfl <;> omega
      by_cases ht : t = 0
      · by_cases hk : kindOf L = 1
        · rw [if_pos ⟨by simp, ((hc L hv).2 hk).1, e1.2 ht, ((hc L hv).2 hk).2⟩, if_pos ⟨by simp [ht], hk⟩]
        · rw [if_neg (fun h => hk ((hc L hv).1 ⟨h.2.1, h.2.2.2⟩)), if_neg (fun h => hk h.2)]
      · rw [if_neg (fun h => ht (e1.1 h.2.2.1)), if_neg (fun h => ht (by simpa using h.1))]⟩)
  -- the four parts: (1, false), (-1, false), (σ, true), (-σ, true)
  have a := gf_or (fun f x y => by have := x.2.1; have := y.2.1; omega) hA hB
  have b := gf_or (fun f x y => by have := x.2.1; have := y.2.1; rcases hσ with rfl | rfl <;> omega) hC hD
  have c := gf_or (fun f x y => by
    rcases x with x | x <;> rcases y with y | y
    all_goals (have := x.2.2.1; have := y.2.2.1; rw [this] at *; simp_all)) a b
  refine gf_congr (fun f => ⟨?_, ?_⟩) (fun _ _ => ⟨rfl, rfl⟩) (gf_eq c ?_)
  · rintro ((⟨a1, a2, _, a4⟩ | ⟨a1, a2, _, a4⟩) | (⟨a1, a2, _, a4⟩ | ⟨a1, a2, _, a4⟩))
    · exact ⟨a1, Or.inl a2, a4⟩
    · exact ⟨a1, Or.inr a2, a4⟩
    · exact ⟨a1, by rcases hσ with rfl | rfl <;> omega, a4⟩
    · exact ⟨a1, by rcases hσ with rfl | rfl <;> omega, a4⟩
  · rintro ⟨a1, a2, a4⟩
    cases hd : f.2.2.1
    · left
      rcases a2 with e | e
      · exact Or.inl ⟨a1, e, rfl, a4⟩
      · exact Or.inr ⟨a1, e, rfl, a4⟩
    · right
      rcases hσ with rfl | rfl <;> rcases a2 with e | e
      · exact Or.inr ⟨a1, e, rfl, a4⟩
      · exact Or.inl ⟨a1, by omega, rfl, a4⟩
      · exact Or.inl ⟨a1, by omega, rfl, a4⟩
      · exact Or.inr ⟨a1, e, rfl, a4⟩
  · funext n m; simp only [add]; try omega

/-! ### near ends -/

/-- eq:app-k+near: the near end for k > 0 depends only on |d_0| = 2s+1 -/
theorem nearPos_gf (P : Nat → PS) (hP : IsBulkSol P) (s : Nat) :
    IsGF Valid (fun L => wl L + max (L.headD 0 - 1).natAbs (2 * s + 1)) gl (muV P s) :=
  gf_congr (fun _ => Iff.rfl) (fun L _ => ⟨by simp only [Nat.max_comm], rfl⟩) (chain_mu P hP s 1 (Or.inl rfl))

def nearNegW (y : Int × List Int) : Nat := wl y.2 + max (y.1 - 1).natAbs (y.2.headD 0).natAbs
def nearNegC (y : Int × List Int) : Nat :=
  gl y.2 + (if y.1 = 1 ∧ y.2.headD 0 = 0 ∧ y.2 ≠ [] then 1 else 0)

/-- eq:app-k-near: N(+1) = Ehalf(2s, [s=0]), N(-1) = Ehalf(2s+2, false), and N(+1)+N(-1) = E_s -/
theorem nearNeg_gf (P : Nat → PS) (hP : IsBulkSol P) (s : Nat) :
    IsGF (fun y : Int × List Int => y.1 = 2 * (s : Int) + 1 ∧ Valid y.2) nearNegW nearNegC
      (Ehalf P (2 * s) (decide (s = 0))) ∧
    IsGF (fun y : Int × List Int => y.1 = -(2 * (s : Int) + 1) ∧ Valid y.2) nearNegW nearNegC
      (Ehalf P (2 * s + 2) false) ∧
    add (Ehalf P (2 * s) (decide (s = 0))) (Ehalf P (2 * s + 2) false) = EV P s := by
  have hc : ∀ L : List Int, Valid L → (L.headD 0 = 0 ∧ L ≠ [] ↔ kindOf L = 1) := fun L hv => (kind1_iff L hv).symm
  refine ⟨?_, ?_, (E_split P s).symm⟩
  · have := gf_image (fun L => (2 * (s : Int) + 1, L)) (fun a b e => by simpa using e)
      (w' := nearNegW) (c' := nearNegC) (fun L hv => ⟨by simp only [nearNegW]; omega, by
        simp only [nearNegC]
        by_cases hs : s = 0
        · by_cases hk : kindOf L = 1
          · rw [if_pos ⟨by omega, (hc L hv).2 hk⟩, if_pos ⟨by simp [hs], hk⟩]
          · rw [if_neg (fun h => hk ((hc L hv).1 h.2)), if_neg (fun h => hk h.2)]
        · rw [if_neg (fun h => hs (by omega)), if_neg (fun h => hs (by simpa using h.1))]⟩)
      (chain_max P hP (2 * s) (decide (s = 0)))
    exact gf_congr (fun y => ⟨fun ⟨L, hv, e⟩ => by rw [e]; exact ⟨rfl, hv⟩,
      fun ⟨h1, h2⟩ => ⟨y.2, h2, by rw [← h1]⟩⟩) (fun _ _ => ⟨rfl, rfl⟩) this
  · have := gf_image (fun L => (-(2 * (s : Int) + 1), L)) (fun a b e => by simpa using e)
      (w' := nearNegW) (c' := nearNegC) (fun L hv => ⟨by simp only [nearNegW]; omega, by
        simp only [nearNegC, Bool.false_eq_true, false_and, if_false]
        rw [if_neg (fun h => by omega)]⟩)
      (chain_max P hP (2 * s + 2) false)
    exact gf_congr (fun y => ⟨fun ⟨L, hv, e⟩ => by rw [e]; exact ⟨rfl, hv⟩,
      fun ⟨h1, h2⟩ => ⟨y.2, h2, by rw [← h1]⟩⟩) (fun _ _ => ⟨rfl, rfl⟩) this

end M3
