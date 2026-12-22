import HKSLCount

/-!
# The core in `SL(7 + m, ℤ)` and `GL(7 + m, ℤ)`; 27 matrices in `GL(8, ℤ)`
-/

namespace HS

open Finset HK Matrix

/-- The matrices of the letters, of size 7. -/
def M7 (a : Lt) : Mt 7 := toFin (blk7 a)

lemma M7_prod (u : List Lt) : (u.map M7).prod = toFin (u.map blk7).prod := prod_toFin _ _

lemma M7_one (u : List Lt) : (u.map M7).prod = 1 ↔ full7 u := by rw [M7_prod]; exact toFin_eq_one

lemma M7_corner (u : List Lt) : (u.map M7).prod 0 0 = 1 := by rw [M7_prod, prod7]; rfl

lemma det_dsum {m n : ℕ} (A : Mt m) (B : Mt n) : (dsum A B).det = A.det * B.det := by
  rw [dsum, det_submatrix_equiv_self, det_fromBlocks_zero₂₁]

lemma det_tri {a b d : ℕ} (S : Mt b) (T : Mt d) (r : Matrix (Fin a) (Fin b) ℤ) (t : Matrix (Fin a) (Fin d) ℤ)
    (c : Matrix (Fin b) (Fin d) ℤ) : (tri S T r t c).det = S.det * T.det := by
  rw [tri, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁, det_one, one_mul]

lemma det_rho (i : Fin 3) : (rho i).det = 1 := by
  rw [rho, det_dsum, det_fin_two, det_fin_two]
  rcases fin3 i with rfl | rfl | rfl <;> simp [rmu, rsg]

lemma det_M7 (a : Lt) : (M7 a).det = 1 := by
  rw [M7, toFin, det_submatrix_equiv_self]
  rcases a with i | ⟨k, e⟩
  · change (tri (rho i) 1 0 0 0).det = 1
    rw [det_tri, det_rho, det_one, one_mul]
  · rcases fin3 k with rfl | rfl | rfl
    · change (tri 1 1 (eps e • R0) 0 0).det = 1
      rw [det_tri, det_one, det_one, one_mul]
    · change (tri 1 1 0 0 (eps e • c0)).det = 1
      rw [det_tri, det_one, det_one, one_mul]
    · change (tri 1 1 0 (-eps e • ta) 0).det = 1
      rw [det_tri, det_one, det_one, one_mul]

/-- The core in `SL(7 + m, ℤ)`. -/
def ySL (m : ℕ) (a : Lt) : SpecialLinearGroup (Fin (7 + m)) ℤ := ⟨dsum (M7 a) 1, by rw [det_dsum, det_M7, det_one, one_mul]⟩

lemma ySL_prod (m : ℕ) (u : List Lt) :
    ((u.map (ySL m)).prod : Matrix (Fin (7 + m)) (Fin (7 + m)) ℤ) = dsum (u.map M7).prod 1 := by
  induction u with
  | nil => exact dsum_one.symm
  | cons a u ih =>
    rw [List.map_cons, List.prod_cons, SpecialLinearGroup.coe_mul, ih, List.map_cons, List.prod_cons]
    exact (dsum_mul _ _ _ _).trans (by rw [one_mul])

theorem core_SL (m : ℕ) : IsCore (ySL m) := fun u => by
  rw [← M7_one]
  constructor
  · intro h
    have h1 := ySL_prod m u
    rw [h] at h1
    exact (dsum_eq_one.1 h1.symm).1
  · intro h
    apply Subtype.ext
    rw [ySL_prod, h]; exact dsum_one

lemma IsCore.map {L L' : Type*} [Group L] [Group L'] {y : Lt → L} (hy : IsCore y) (f : L →* L') (hf : Function.Injective f) :
    IsCore fun a => f (y a) := fun u => by
  have : (u.map fun a => f (y a)).prod = f (u.map y).prod := by rw [map_list_prod, List.map_map]; rfl
  rw [this, ← hy u]; exact map_eq_one_iff f hf

/-- The core in `GL(7 + m, ℤ)`. -/
def yGL (m : ℕ) (a : Lt) : GL (Fin (7 + m)) ℤ := SpecialLinearGroup.toGL (ySL m a)

theorem core_GL (m : ℕ) : IsCore (yGL m) := (core_SL m).map _ SpecialLinearGroup.toGL_injective

/-! ### 27 matrices -/

lemma dsum_smul_comm {m n : ℕ} (A : Mt m) (B : Mt n) (ε : ℤ) :
    dsum A 1 * dsum (ε • 1) B = dsum (ε • 1) B * dsum A 1 := by
  rw [dsum_mul, dsum_mul, one_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul, one_mul, mul_one]

/-- The decorations `diag(ε, ..., ε, δ)`. -/
def decM : HH →* Mt (7 + 1) where
  toFun h := dsum ((h 0 : ℤ) • 1) ((h 1 : ℤ) • 1)
  map_one' := by
    change dsum ((1 : ℤ) • (1 : Mt 7)) ((1 : ℤ) • (1 : Mt 1)) = 1
    rw [one_smul, one_smul, dsum_one]
  map_mul' h h' := by
    rw [dsum_mul]
    simp only [Pi.mul_apply, Units.val_mul, Matrix.mul_smul, mul_one, smul_smul, mul_comm]

def dGL : HH →* GL (Fin (7 + 1)) ℤ := decM.toHomUnits

/-- **27 matrices in `GL(8, ℤ)`.** -/
def T27 : Finset (GL (Fin 8) ℤ) := univ.image (dec (yGL 1) dGL)

lemma dGL_comm (a : Lt) (h : HH) : Commute (yGL 1 a) (dGL h) := Units.ext (dsum_smul_comm _ _ _)

lemma dGL_one (u : List Lt) (h : HH) (e : (u.map (yGL 1)).prod * dGL h = 1) : h = 1 := by
  have h1 : (u.map (yGL 1)).prod = SpecialLinearGroup.toGL (u.map (ySL 1)).prod := by
    rw [map_list_prod, List.map_map]; rfl
  have h2 : dsum (u.map M7).prod (1 : Mt 1) * dsum ((h 0 : ℤ) • (1 : Mt 7)) ((h 1 : ℤ) • (1 : Mt 1)) = 1 := by
    have := congrArg Units.val e
    rw [h1, Units.val_mul] at this
    rw [← ySL_prod]; exact this
  rw [dsum_mul, dsum_eq_one] at h2
  have h3 := congrFun (congrFun h2.1 0) 0
  have h4 := congrFun (congrFun h2.2 0) 0
  rw [Matrix.mul_smul, mul_one, Matrix.smul_apply, M7_corner] at h3
  have h5 : (h 0 : ℤ) = 1 := by simpa using h3
  have h6 : (h 1 : ℤ) = 1 := by
    rwa [one_mul, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at h4
  funext i
  fin_cases i
  · exact Units.ext h5
  · exact Units.ext h6

/-- `T27` is a symmetric set of 27 matrices in `GL(8, ℤ)` whose cogrowth series satisfies the criterion with `e = 11`. -/
theorem T27_mod : T27.card = 27 ∧ (∀ g ∈ T27, g⁻¹ ∈ T27) ∧
    ∀ j, cogrowth T27 (8 * j + 5) ≡ 2 ^ 11 * cnt j [MOD 2 ^ 12] := by
  have hinj := (core_GL 1).dec_injective dGL_comm dGL_one
  refine ⟨?_, ?_, ?_⟩
  · rw [T27, card_image_of_injective _ hinj, card_univ, Fintype.card_sum, Fintype.card_prod, card_HH]; rfl
  · intro g hg
    obtain ⟨x, _, rfl⟩ := mem_image.1 hg
    rw [(core_GL 1).dec_inv dGL_comm]
    exact mem_image_of_mem _ (mem_univ _)
  · intro j
    rw [T27, cogrowth_image hinj]
    exact (core_GL 1).wc_dec dGL_comm dGL_one j

end HS

#print axioms HS.T27_mod
