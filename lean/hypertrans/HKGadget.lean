import HKAdm

/-!
# The gadget (Lemma 4)
-/

namespace HK

open Matrix Finset

/-! ### The gadget -/

/-- The conditions on the four words of the gadget. -/
def Cond (V₁ V₂ V₃ V₄ : List (Fin 3)) : Prop :=
  ev rmu V₁ * ev rmu V₂ = 1 ∧ ev rmu V₂ * ev rmu V₃ = 1 ∧ ev rmu V₃ * ev rmu V₄ = 1 ∧ Sol V₁

lemma hz_inl (V : List (Fin 3)) (u : List Lt) : hz (V.map Sum.inl ++ u) = hz u := by
  induction V with
  | nil => rfl
  | cons x V ih => exact ih

lemma mm_inl_append (V : List (Fin 3)) (u : List Lt) : mm (V.map Sum.inl ++ u) = mm u := by
  induction V with
  | nil => rfl
  | cons x V ih => rw [List.map_cons, List.cons_append, mm_inl, ih]

lemma isK_inl (V : List (Fin 3)) : (V.map (Sum.inl : Fin 3 → Lt)).countP (isK 2) = 0 := by
  rw [List.countP_map]; exact List.countP_eq_zero.2 fun x _ => by simp [isK]

lemma mul_col {f : Cf} (w : List (Fin 3)) :
    (Matrix.of fun _ => f.r : Matrix (Fin 1) (Fin f.n) ℤ) * (ev f.rho w * (Matrix.of fun i _ => f.c i)) =
      Matrix.of fun _ (_ : Fin 1) => f.val w := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply, Cf.val, Finset.mul_sum, mul_assoc]

lemma six_prod (V₁ V₂ V₃ V₄ : List (Fin 3)) :
    (((.inr (2, true) :: gw V₁ V₂ V₃ V₄ : List Lt)).map sixBlk).prod = 1 ↔
    ev rmu V₁ * ev rmu V₂ = 1 ∧ ev rmu V₂ * ev rmu V₃ = 1 ∧ ev rmu V₃ * ev rmu V₄ = 1 := by
  have ev1 : ev (fun _ => (1 : Mt 2)) = fun _ => 1 := by
    funext w; induction w with
    | nil => rfl
    | cons x w ih => rw [ev_cons, ih, one_mul]
  rw [List.map_cons, List.prod_cons, show sixBlk (.inr (2, true)) = 1 from rfl, one_mul]
  unfold sixBlk
  rw [prod_gw, ev1, tri_eq_one]
  simp only [one_mul, mul_one, Matrix.zero_mul, sub_zero, add_zero]
  generalize ev rmu V₁ = T1
  generalize ev rmu V₂ = T2
  generalize ev rmu V₃ = T3
  generalize ev rmu V₄ = T4
  constructor
  · rintro ⟨-, h1, -, h2, h3⟩
    have h34 : T3 * T4 = 1 := by
      have h5 : T1 * (T2 * (T3 * T4)) = T3 * T4 := sub_eq_zero.1 (by simpa using h2)
      rw [← h5, h1]
    have h4 : T2 = T4 := by
      have := sub_eq_zero.1 h3
      rwa [h34, mul_one] at this
    refine ⟨by rwa [h34, mul_one] at h1, by rw [h4]; exact mul_eq_one_comm.1 h34, h34⟩
  · rintro ⟨h12, h23, h34⟩
    have h4 : T2 = T4 := by
      calc T2 = T2 * (T3 * T4) := by rw [h34, mul_one]
        _ = T4 := by rw [← mul_assoc, h23, one_mul]
    refine ⟨trivial, by rw [h34, mul_one, h12], trivial, by simp [h34, h12], by rw [h34, mul_one, h4, sub_self]⟩

lemma eq_prod {f : Cf} (hf : f.Inv) {V₁ V₂ V₃ V₄ : List (Fin 3)} (h12 : ev rmu V₁ * ev rmu V₂ = 1)
    (h23 : ev rmu V₂ * ev rmu V₃ = 1) (h34 : ev rmu V₃ * ev rmu V₄ = 1) :
    ((.inr (2, true) :: gw V₁ V₂ V₃ V₄ : List Lt).map (eqBlk f)).prod = 1 ↔ f.val V₁ = 0 := by
  have ev1' : ev (fun _ => (1 : Mt 1)) = fun _ => 1 := by
    funext w; induction w with
    | nil => rfl
    | cons x w ih => rw [ev_cons, ih, one_mul]
  rw [List.map_cons, List.prod_cons, show eqBlk f (.inr (2, true)) = 1 from rfl, one_mul]
  unfold eqBlk
  have hS : ∀ v w : List (Fin 3), ev rmu v * ev rmu w = 1 → ev f.rho v * ev f.rho w = 1 := by
    intro v w h
    rw [← ev_append] at h ⊢
    exact ev_eq_of_mu (w := []) (hf) h
  have s12 := hS _ _ h12
  have s23 := hS _ _ h23
  have s34 := hS _ _ h34
  have s13 : ev f.rho V₁ = ev f.rho V₃ := by
    calc ev f.rho V₁ = ev f.rho V₁ * (ev f.rho V₂ * ev f.rho V₃) := by rw [s23, mul_one]
      _ = _ := by rw [← mul_assoc, s12, one_mul]
  rw [prod_gw, ev1', tri_eq_one, s34, mul_one, s12]
  have e1 : ∀ B : Matrix (Fin f.n) (Fin 1) ℤ, ev f.rho V₁ * (ev f.rho V₂ * (ev f.rho V₃ * B)) =
      ev f.rho V₃ * B := by
    intro B; rw [← Matrix.mul_assoc, s12, Matrix.one_mul]
  simp only [e1]
  simp only [mul_one, Matrix.mul_one, sub_self, zero_add, true_and, s13, and_true]
  rw [mul_col, Cf.val, Cf.val, s13]
  constructor
  · intro h; exact congrFun (congrFun h 0) 0
  · intro h; ext a b; exact h

/-- **Lemma 4.** -/
theorem gadget {V₁ V₂ V₃ V₄ : List (Fin 3)} (hl : Even (V₁.length + V₂.length + V₃.length + V₄.length)) :
    full (.inr (2, true) :: gw V₁ V₂ V₃ V₄) ↔ Cond V₁ V₂ V₃ V₄ := by
  have h3 : hz (.inr (2, true) :: gw V₁ V₂ V₃ V₄) = (0, 0, 0) := by
    have h4 : hz (V₄.map Sum.inl) = (0, 0, 0) := by
      have := hz_inl V₄ []; rwa [List.append_nil] at this
    simp [gw, hz, hz_inl, h4, eps]
  have h4 : Even ((.inr (2, true) :: gw V₁ V₂ V₃ V₄ : List Lt).length -
      (.inr (2, true) :: gw V₁ V₂ V₃ V₄ : List Lt).countP (isK 2)) := by
    have e1 : (.inr (2, true) :: gw V₁ V₂ V₃ V₄ : List Lt).length =
        V₁.length + V₂.length + V₃.length + V₄.length + 5 := by simp [gw]; omega
    have e2 : (.inr (2, true) :: gw V₁ V₂ V₃ V₄ : List Lt).countP (isK 2) = 1 := by
      simp only [gw, List.countP_cons, List.countP_append, isK_inl]; simp [isK]
    rw [e1, e2]
    obtain ⟨k, hk⟩ := hl
    exact ⟨k + 2, by omega⟩
  rw [full_iff, six_prod, heis_one, sgn_one, Cond, Sol_iff_val]
  constructor
  · rintro ⟨h1, h2, -, -⟩
    exact ⟨h2.1, h2.2.1, h2.2.2, fun i => (eq_prod (eqs_inv i) h2.1 h2.2.1 h2.2.2).1 (h1 i)⟩
  · rintro ⟨h1, h2, h3', h5⟩
    exact ⟨fun i => (eq_prod (eqs_inv i) h1 h2 h3').2 (h5 i), ⟨h1, h2, h3'⟩, h3, h4⟩

end HK
