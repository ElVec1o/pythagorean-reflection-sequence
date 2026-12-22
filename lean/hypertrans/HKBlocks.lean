import HKDefs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Products in the blocks (Lemma 4)
-/

namespace HK

open Matrix

/-! ### Block sums, tensor products, coefficients -/

section
variable {m n : ℕ}

lemma dsum_mul (A A' : Mt m) (B B' : Mt n) : dsum A B * dsum A' B' = dsum (A * A') (B * B') := by
  rw [dsum, dsum, submatrix_mul_equiv, fromBlocks_multiply, dsum]; simp

lemma dsum_one : dsum (1 : Mt m) (1 : Mt n) = 1 := by
  rw [dsum, fromBlocks_one, submatrix_one_equiv]

lemma dsum_inj {A A' : Mt m} {B B' : Mt n} : dsum A B = dsum A' B' ↔ A = A' ∧ B = B' := by
  constructor
  · intro h
    have h1 := congrArg (fun M => M.submatrix finSumFinEquiv finSumFinEquiv) h
    simp only [dsum, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id] at h1
    have := fromBlocks_inj.1 h1
    exact ⟨this.1, this.2.2.2⟩
  · rintro ⟨rfl, rfl⟩; rfl

lemma dsum_eq_one {A : Mt m} {B : Mt n} : dsum A B = 1 ↔ A = 1 ∧ B = 1 := by rw [← dsum_one, dsum_inj]

lemma prod_dsum {α : Type*} (A : α → Mt m) (B : α → Mt n) (u : List α) :
    (u.map fun x => dsum (A x) (B x)).prod = dsum (u.map A).prod (u.map B).prod := by
  induction u with
  | nil => simp [dsum_one]
  | cons x u ih => simp only [List.map_cons, List.prod_cons, ih, dsum_mul]

lemma tens_mul (A A' : Mt m) (B B' : Mt n) : tens A B * tens A' B' = tens (A * A') (B * B') := by
  rw [tens, tens, submatrix_mul_equiv, tens]
  exact congrArg (fun M => M.submatrix finProdFinEquiv.symm finProdFinEquiv.symm) (mul_kronecker_mul A A' B B').symm

lemma tens_one : tens (1 : Mt m) (1 : Mt n) = 1 := by
  have : kroneckerMap (· * ·) (1 : Mt m) (1 : Mt n) = 1 := one_kronecker_one
  rw [tens, this, submatrix_one_equiv]

lemma ev_dsum (ρ : Fin 3 → Mt m) (ρ' : Fin 3 → Mt n) (w : List (Fin 3)) :
    ev (fun x => dsum (ρ x) (ρ' x)) w = dsum (ev ρ w) (ev ρ' w) := prod_dsum _ _ _

lemma ev_tens (ρ : Fin 3 → Mt m) (ρ' : Fin 3 → Mt n) (w : List (Fin 3)) :
    ev (fun x => tens (ρ x) (ρ' x)) w = tens (ev ρ w) (ev ρ' w) := by
  induction w with
  | nil => simp [tens_one]
  | cons x w ih => rw [ev_cons, ev_cons, ev_cons, ih, tens_mul]
end

namespace Cf

/-- The value `r ρ(w) c`. -/
def val (f : Cf) (w : List (Fin 3)) : ℤ := ∑ i, ∑ j, f.r i * ev f.rho w i j * f.c j

def Inv (f : Cf) : Prop := ∀ x, f.rho x * f.rho x = 1

lemma val_ent (ρ : Fin 3 → Mt 2) (i j : Fin 2) (w : List (Fin 3)) : (ent ρ i j).val w = ev ρ w i j := by
  change ∑ a : Fin 2, ∑ b : Fin 2, (if a = i then (1 : ℤ) else 0) * ev ρ w a b * (if b = j then 1 else 0) = _
  simp

lemma val_one (w : List (Fin 3)) : one.val w = 1 := by
  have : ev one.rho w = 1 := by
    induction w with
    | nil => rfl
    | cons x w ih => rw [ev_cons, ih]; exact one_mul (1 : Mt 1)
  rw [val, this]
  change ∑ a : Fin 1, ∑ b : Fin 1, (1 : ℤ) * (1 : Mt 1) a b * 1 = 1
  simp

lemma val_mul (f g : Cf) (w : List (Fin 3)) : (f.mul g).val w = f.val w * g.val w := by
  have h1 : ev (f.mul g).rho w = tens (ev f.rho w) (ev g.rho w) := ev_tens _ _ _
  rw [val, h1]
  have h2 : ∀ H : Fin f.n × Fin g.n → Fin f.n × Fin g.n → ℤ,
      ∑ i : Fin (f.n * g.n), ∑ j : Fin (f.n * g.n), H (finProdFinEquiv.symm i) (finProdFinEquiv.symm j) =
        ∑ i, ∑ k, ∑ j, ∑ l, H (i, k) (j, l) := by
    intro H
    refine (Fintype.sum_equiv finProdFinEquiv.symm _ (fun p => ∑ j, ∑ l, H p (j, l)) fun k => ?_).trans
      (Fintype.sum_prod_type _)
    exact (Fintype.sum_equiv finProdFinEquiv.symm _ (fun p => H (finProdFinEquiv.symm k) p) fun l => rfl).trans
      (Fintype.sum_prod_type _)
  have h3 := h2 fun p p' => f.r p.1 * g.r p.2 * (ev f.rho w p.1 p'.1 * ev g.rho w p.2 p'.2) * (f.c p'.1 * g.c p'.2)
  refine h3.trans ?_
  rw [val, val, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  ring

lemma val_add (f : Cf) (t : ℤ) (g : Cf) (w : List (Fin 3)) : (f.add t g).val w = f.val w + t * g.val w := by
  have h1 : ev (f.add t g).rho w = dsum (ev f.rho w) (ev g.rho w) := ev_dsum _ _ _
  rw [val, h1]
  have h2 : ∀ F : Fin f.n ⊕ Fin g.n → Fin f.n ⊕ Fin g.n → ℤ,
      ∑ i : Fin (f.n + g.n), ∑ j : Fin (f.n + g.n), F (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) =
        ∑ i, ∑ j, F i j := by
    intro F
    refine Fintype.sum_equiv finSumFinEquiv.symm _ _ fun k => ?_
    exact Fintype.sum_equiv finSumFinEquiv.symm _ _ fun l => rfl
  have h3 := h2 fun i j => Sum.elim f.r (fun i => t * g.r i) i *
    fromBlocks (ev f.rho w) 0 0 (ev g.rho w) i j * Sum.elim f.c g.c j
  refine h3.trans ?_
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero,
    zero_add, val, Finset.mul_sum, mul_assoc]

lemma Inv.ent {ρ : Fin 3 → Mt 2} (h : ∀ x, ρ x * ρ x = 1) (i j : Fin 2) : (ent ρ i j).Inv := h
lemma Inv.one : one.Inv := fun _ => one_mul _
lemma Inv.mul {f g : Cf} (hf : f.Inv) (hg : g.Inv) : (f.mul g).Inv := fun x => by
  exact (tens_mul (f.rho x) (f.rho x) (g.rho x) (g.rho x)).trans (by rw [hf, hg, tens_one]; rfl)
lemma Inv.add {f g : Cf} (hf : f.Inv) (t : ℤ) (hg : g.Inv) : (f.add t g).Inv := fun x => by
  exact (dsum_mul (f.rho x) (f.rho x) (g.rho x) (g.rho x)).trans (by rw [hf, hg, dsum_one]; rfl)
end Cf

open Cf in
lemma eqs_inv (i : Fin 5) : (eqs i).Inv := by
  have E := Inv.ent rE_sq 0 1
  have X := Inv.ent rX_sq 0 1
  have Y := Inv.ent rY_sq 0 1
  have M := fun i j => Inv.ent rmu_sq i j
  fin_cases i
  · exact (((((X.add _ (E.mul E)).add _ (E.mul Y)).add _ (Y.mul Y)).add _ E).add _ Y)
  · exact (M 1 0).add _ X
  · exact ((M 1 1).add _ Inv.one).add _ (X.mul Y)
  · exact (((M 0 0).add _ Inv.one).add _ (E.mul X)).add _ (X.mul Y)
  · exact (((M 0 1).add _ E).add _ ((X.mul Y).mul E)).add _ ((X.mul Y).mul Y)

open Cf in
/-- The five coefficients are the left sides of (E). -/
lemma Sol_iff_val (w : List (Fin 3)) : Sol w ↔ ∀ i, (eqs i).val w = 0 := by
  have h0 : (eqs 0).val w = vX w - 4 * (vE w - vY w) * (vE w - vY w) - 2 * (vE w - vY w) := by
    change ((((((ent rX 0 1).add (-4) ((ent rE 0 1).mul (ent rE 0 1))).add 8 ((ent rE 0 1).mul (ent rY 0 1))).add (-4)
      ((ent rY 0 1).mul (ent rY 0 1))).add (-2) (ent rE 0 1)).add 2 (ent rY 0 1)).val w = _
    simp only [val_add, val_mul, val_ent, vX, vE, vY]; ring
  have h1 : (eqs 1).val w = ev rmu w 1 0 + 2 * vX w := by
    change ((ent rmu 1 0).add 2 (ent rX 0 1)).val w = _
    simp only [val_add, val_ent, vX]
  have h2 : (eqs 2).val w = ev rmu w 1 1 - 1 - 4 * (vX w * vY w) := by
    change (((ent rmu 1 1).add (-1) one).add (-4) ((ent rX 0 1).mul (ent rY 0 1))).val w = _
    simp only [val_add, val_mul, val_one, val_ent, vX, vY]; ring
  have h3 : (eqs 3).val w = ev rmu w 0 0 - 1 - 4 * ((vE w - vY w) * vX w) := by
    change ((((ent rmu 0 0).add (-1) one).add (-4) ((ent rE 0 1).mul (ent rX 0 1))).add 4
      ((ent rX 0 1).mul (ent rY 0 1))).val w = _
    simp only [val_add, val_mul, val_one, val_ent, vX, vE, vY]; ring
  have h4 : (eqs 4).val w = ev rmu w 0 1 + 2 * vE w + 8 * (vX w * vY w * (vE w - vY w)) := by
    change ((((ent rmu 0 1).add 2 (ent rE 0 1)).add 8 (((ent rX 0 1).mul (ent rY 0 1)).mul (ent rE 0 1))).add (-8)
      (((ent rX 0 1).mul (ent rY 0 1)).mul (ent rY 0 1))).val w = _
    simp only [val_add, val_mul, val_ent, vX, vE, vY]; ring
  constructor
  · rintro ⟨a0, a1, a2, a3, a4⟩ i
    fin_cases i
    · exact h0.trans a0
    · exact h1.trans a1
    · exact h2.trans a2
    · exact h3.trans a3
    · exact h4.trans a4
  · intro h
    exact ⟨h0.symm.trans (h 0), h1.symm.trans (h 1), h2.symm.trans (h 2), h3.symm.trans (h 3), h4.symm.trans (h 4)⟩

/-! ### Triangular blocks -/

section tri
variable {a b d : ℕ}

lemma tri_mul (S S' : Mt b) (T T' : Mt d) (r r' : Matrix (Fin a) (Fin b) ℤ) (t t' : Matrix (Fin a) (Fin d) ℤ)
    (c c' : Matrix (Fin b) (Fin d) ℤ) : tri S T r t c * tri S' T' r' t' c' =
      tri (S * S') (T * T') (r' + r * S') (t' + r * c' + t * T') (S * c' + c * T') := by
  rw [tri, tri, fromBlocks_multiply, fromBlocks_multiply, tri]
  congr 1
  · simp
  · ext i j
    rcases i with i | i <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.add_apply, Matrix.one_apply]
  · simp
  · simp

lemma tri_one : tri (1 : Mt b) (1 : Mt d) (0 : Matrix (Fin a) (Fin b) ℤ) 0 0 = 1 := by
  have : Matrix.of (Sum.elim (0 : Matrix (Fin a) (Fin d) ℤ) (0 : Matrix (Fin b) (Fin d) ℤ)) = 0 := by
    ext i j; rcases i with i | i <;> rfl
  rw [tri, this, fromBlocks_one, fromBlocks_one]

lemma tri_inj {S S' : Mt b} {T T' : Mt d} {r r' : Matrix (Fin a) (Fin b) ℤ} {t t' : Matrix (Fin a) (Fin d) ℤ}
    {c c' : Matrix (Fin b) (Fin d) ℤ} : tri S T r t c = tri S' T' r' t' c' ↔ S = S' ∧ T = T' ∧ r = r' ∧ t = t' ∧ c = c' := by
  constructor
  · intro h
    obtain ⟨h1, h2, _, h4⟩ := fromBlocks_inj.1 h
    obtain ⟨_, h5, _, h6⟩ := fromBlocks_inj.1 h1
    refine ⟨h6, h4, h5, ?_, ?_⟩
    · ext i j; exact congrFun (congrFun h2 (.inl i)) j
    · ext i j; exact congrFun (congrFun h2 (.inr i)) j
  · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩; rfl

lemma tri_eq_one {S : Mt b} {T : Mt d} {r : Matrix (Fin a) (Fin b) ℤ} {t : Matrix (Fin a) (Fin d) ℤ}
    {c : Matrix (Fin b) (Fin d) ℤ} : tri S T r t c = 1 ↔ S = 1 ∧ T = 1 ∧ r = 0 ∧ t = 0 ∧ c = 0 := by
  rw [← tri_one, tri_inj]

variable (σ : Fin 3 → Mt b) (τ : Fin 3 → Mt d) (r : Matrix (Fin a) (Fin b) ℤ)
    (t : Matrix (Fin a) (Fin d) ℤ) (c : Matrix (Fin b) (Fin d) ℤ)

lemma blk_P (e : Bool) : blk σ τ r t c (.inr (0, e)) = tri 1 1 (eps e • r) (eps e • t) 0 := rfl
lemma blk_Q (e : Bool) : blk σ τ r t c (.inr (1, e)) = tri 1 1 0 0 (eps e • c) := rfl
lemma blk_R (e : Bool) : blk σ τ r t c (.inr (2, e)) = 1 := rfl

lemma prod_blk_inl (V : List (Fin 3)) :
    ((V.map Sum.inl).map (blk σ τ r t c)).prod = tri (ev σ V) (ev τ V) 0 0 0 := by
  induction V with
  | nil => simp [tri_one]
  | cons x V ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, ih, ev_cons, ev_cons]
    change tri (σ x) (τ x) 0 0 0 * _ = _
    rw [tri_mul]; simp

lemma blk_linv (hσ : ∀ x, σ x * σ x = 1) (hτ : ∀ x, τ x * τ x = 1) (x : Lt) :
    blk σ τ r t c (linv x) * blk σ τ r t c x = 1 := by
  rcases x with i | ⟨k, e⟩
  · change tri (σ i) (τ i) 0 0 0 * tri (σ i) (τ i) 0 0 0 = 1
    rw [tri_mul, hσ, hτ, tri_eq_one]; simp
  · have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    have he : eps e + eps (!e) = 0 := by cases e <;> rfl
    rcases hk with rfl | rfl | rfl
    · change blk σ τ r t c (.inr (0, !e)) * _ = 1
      rw [blk_P, blk_P, tri_mul, tri_eq_one]
      simp [← add_smul, he]
    · change blk σ τ r t c (.inr (1, !e)) * _ = 1
      rw [blk_Q, blk_Q, tri_mul, tri_eq_one]
      simp [← add_smul, he]
    · change blk σ τ r t c (.inr (2, !e)) * _ = 1
      rw [blk_R, blk_R, one_mul]
end tri

/-! ### The gadget word -/

/-- `P V₁ Q V₂ P⁻¹ V₃ Q⁻¹ V₄`. -/
def gw (V₁ V₂ V₃ V₄ : List (Fin 3)) : List Lt :=
  .inr (0, true) :: (V₁.map Sum.inl ++ .inr (1, true) :: (V₂.map Sum.inl ++
    .inr (0, false) :: (V₃.map Sum.inl ++ .inr (1, false) :: V₄.map Sum.inl)))

lemma prod_gw {a b d : ℕ} (σ : Fin 3 → Mt b) (τ : Fin 3 → Mt d) (r : Matrix (Fin a) (Fin b) ℤ)
    (t : Matrix (Fin a) (Fin d) ℤ) (c : Matrix (Fin b) (Fin d) ℤ) (V₁ V₂ V₃ V₄ : List (Fin 3)) :
    ((gw V₁ V₂ V₃ V₄).map (blk σ τ r t c)).prod =
      tri (ev σ V₁ * (ev σ V₂ * (ev σ V₃ * ev σ V₄))) (ev τ V₁ * (ev τ V₂ * (ev τ V₃ * ev τ V₄)))
        (r * (ev σ V₁ * (ev σ V₂ * (ev σ V₃ * ev σ V₄))) - r * (ev σ V₃ * ev σ V₄))
        (t * (ev τ V₁ * (ev τ V₂ * (ev τ V₃ * ev τ V₄))) - t * (ev τ V₃ * ev τ V₄)
          + r * (ev σ V₁ * (c * (ev τ V₂ * (ev τ V₃ * ev τ V₄))))
          - r * (ev σ V₁ * (ev σ V₂ * (ev σ V₃ * (c * ev τ V₄)))) + r * (ev σ V₃ * (c * ev τ V₄)))
        (ev σ V₁ * (c * (ev τ V₂ * (ev τ V₃ * ev τ V₄))) - ev σ V₁ * (ev σ V₂ * (ev σ V₃ * (c * ev τ V₄)))) := by
  simp only [gw, List.map_cons, List.prod_cons, List.map_append, List.prod_append, prod_blk_inl]
  rw [blk_P, blk_Q, blk_P, blk_Q]
  generalize ev σ V₁ = S1
  generalize ev σ V₂ = S2
  generalize ev σ V₃ = S3
  generalize ev σ V₄ = S4
  generalize ev τ V₁ = T1
  generalize ev τ V₂ = T2
  generalize ev τ V₃ = T3
  generalize ev τ V₄ = T4
  simp only [tri_mul, tri_inj, eps, if_true, Bool.false_eq_true, if_false, one_smul, neg_smul, Matrix.mul_zero,
    Matrix.zero_mul, Matrix.one_mul, zero_add, add_zero, Matrix.mul_add, Matrix.neg_mul,
    Matrix.mul_neg, true_and]
  refine ⟨?_, ?_, ?_⟩ <;> abel

end HK
