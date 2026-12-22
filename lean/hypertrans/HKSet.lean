import HKQuad

/-!
# The set `T` in `GL(82, ℤ)` and its cogrowth
-/

namespace HK

open Matrix Finset

lemma decBlk_mul (h h' : HH) : decBlk h * decBlk h' = decBlk (h * h') := by
  rw [decBlk, decBlk, diagonal_mul_diagonal, decBlk]; simp

lemma decBlk_eq_one {h : HH} : decBlk h = 1 ↔ h = 1 := by
  constructor
  · intro e
    funext i
    have := congrFun (congrFun e i) i
    rw [decBlk, diagonal_apply_eq, one_apply_eq] at this
    exact Units.ext this
  · rintro rfl; ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma prod_decBlk (w : List Dc) : (w.map fun x => decBlk (hpart x)).prod = decBlk (w.map hpart).prod := by
  induction w with
  | nil => exact (decBlk_eq_one.2 rfl).symm
  | cons x w ih => simp only [List.map_cons, List.prod_cons, ih, decBlk_mul]

/-- Reindexing to `Fin 82`. -/
lemma cast_mul (A B : Mt (1 + (eqs 0).n + 1 + (1 + (eqs 1).n + 1) + (1 + (eqs 2).n + 1) + (1 + (eqs 3).n + 1) +
    (1 + (eqs 4).n + 1) + (2 + 2 + 2) + 3 + 1 + 2)) :
    A.submatrix (Fin.cast size_eq.symm) (Fin.cast size_eq.symm) * B.submatrix (Fin.cast size_eq.symm) (Fin.cast size_eq.symm)
      = (A * B).submatrix (Fin.cast size_eq.symm) (Fin.cast size_eq.symm) :=
  submatrix_mul_equiv A B _ (finCongr size_eq.symm) _

lemma cast_one : (1 : Mt (1 + (eqs 0).n + 1 + (1 + (eqs 1).n + 1) + (1 + (eqs 2).n + 1) + (1 + (eqs 3).n + 1) +
    (1 + (eqs 4).n + 1) + (2 + 2 + 2) + 3 + 1 + 2)).submatrix (Fin.cast size_eq.symm) (Fin.cast size_eq.symm) = 1 :=
  submatrix_one_equiv (finCongr size_eq.symm)

lemma cast_inj {A B : Mt (1 + (eqs 0).n + 1 + (1 + (eqs 1).n + 1) + (1 + (eqs 2).n + 1) + (1 + (eqs 3).n + 1) +
    (1 + (eqs 4).n + 1) + (2 + 2 + 2) + 3 + 1 + 2)}
    (h : A.submatrix (Fin.cast size_eq.symm) (Fin.cast size_eq.symm) =
      B.submatrix (Fin.cast size_eq.symm) (Fin.cast size_eq.symm)) : A = B := by
  ext i j
  exact congrFun (congrFun h (Fin.cast size_eq i)) (Fin.cast size_eq j)

lemma mat82_dinv (x : Dc) : mat82 (dinv x) * mat82 x = 1 := by
  rw [mat82, mat82, cast_mul, ← cast_one]
  congr 1
  rw [mat, mat, dsum_mul, dsum_eq_one]
  have h1 : und (dinv x) = linv (und x) := by rcases x with i | ⟨⟨k, e⟩, h⟩ <;> rfl
  have h2 : hpart (dinv x) * hpart x = 1 := by
    rcases x with i | ⟨⟨k, e⟩, h⟩
    · rfl
    · funext i; exact Int.units_mul_self _
  exact ⟨by rw [h1, mat80_linv], by rw [decBlk_mul, h2, decBlk_eq_one]⟩

lemma dinv_dinv (x : Dc) : dinv (dinv x) = x := by
  rcases x with i | ⟨⟨k, e⟩, h⟩
  · rfl
  · simp [dinv]

/-- The letters as elements of `GL(82, ℤ)`. -/
def letter (x : Dc) : GL (Fin 82) ℤ :=
  ⟨mat82 x, mat82 (dinv x), by have := mat82_dinv (dinv x); rwa [dinv_dinv] at this, mat82_dinv x⟩

lemma letter_inv (x : Dc) : (letter x)⁻¹ = letter (dinv x) := Units.ext rfl

lemma und_injective {x y : Lt} (h : mat80 x = mat80 y) : x = y := by
  unfold mat80 at h
  obtain ⟨⟨⟨-, h6⟩, h3⟩, -⟩ := (dsum_inj.1 h).imp_left fun h => (dsum_inj.1 h).imp_left fun h => dsum_inj.1 h
  have key : ∀ y y' : Fin 3 × Bool, heisBlk (.inr y) = heisBlk (.inr y') → y = y' := by decide
  have key1 : ∀ y : Fin 3 × Bool, heisBlk (.inr y) ≠ 1 := by decide
  have key2 : ∀ i j, rmu i = rmu j → i = j := by decide
  rcases x with i | y₁ <;> rcases y with j | y₂
  · have h7 : sixBlk (.inl i) = sixBlk (.inl j) := by
      ext a b
      have := congrFun (congrFun h6 (((finSumFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv) a))
        (((finSumFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv) b)
      simpa only [toFin, submatrix_apply, Equiv.symm_apply_apply] using this
    rw [key2 i j (tri_inj.1 h7).2.1]
  · exact absurd h3.symm (key1 y₂)
  · exact absurd h3 (key1 y₁)
  · rw [key _ _ h3]

lemma letter_injective : Function.Injective letter := by
  intro x y h
  have h1 : mat x = mat y := cast_inj (congrArg Units.val h)
  obtain ⟨h2, h3⟩ := dsum_inj.1 h1
  have h2 := und_injective h2
  have h3 : hpart x = hpart y := by
    funext i
    have := congrFun (congrFun h3 i) i
    rw [decBlk, decBlk, diagonal_apply_eq, diagonal_apply_eq] at this
    exact Units.ext this
  rcases x with i | ⟨y1, h⟩ <;> rcases y with j | ⟨y2, h'⟩
  · simpa [und] using h2
  · simp [und] at h2
  · simp [und] at h2
  · simp only [und, Sum.inr.injEq] at h2
    simp only [hpart] at h3
    rw [h2, h3]

/-- **The set `T`.** -/
def T : Finset (GL (Fin 82) ℤ) := univ.image letter

theorem card_T : T.card = 27 := by
  rw [T, card_image_of_injective _ letter_injective, card_univ, Fintype.card_sum, Fintype.card_prod, card_HH]
  rfl

theorem T_symm : ∀ g ∈ T, g⁻¹ ∈ T := by
  intro g hg
  obtain ⟨x, _, rfl⟩ := mem_image.1 hg
  rw [letter_inv]
  exact mem_image_of_mem _ (mem_univ _)

/-- The number of words of length `n` in the finite set `S` that are equal to 1. -/
def cogrowth {Γ : Type*} [Group Γ] [DecidableEq Γ] (S : Finset Γ) (n : ℕ) : ℕ :=
  Fintype.card {w : Fin n → S // (List.ofFn fun i => (w i : Γ)).prod = 1}

lemma prod_letter (w : List Dc) : (w.map letter).prod = 1 ↔ full (w.map und) ∧ (w.map hpart).prod = 1 := by
  have h1 : ((w.map letter).prod : Matrix (Fin 82) (Fin 82) ℤ) =
      ((w.map mat).prod).submatrix (Fin.cast size_eq.symm) (Fin.cast size_eq.symm) := by
    induction w with
    | nil => exact cast_one.symm
    | cons x w ih =>
      rw [List.map_cons, List.prod_cons, Units.val_mul, ih, List.map_cons, List.prod_cons, ← cast_mul]; rfl
  have h2 : (w.map letter).prod = 1 ↔ (w.map mat).prod = 1 := by
    constructor
    · intro h
      rw [h] at h1
      exact (cast_inj (cast_one.trans h1)).symm
    · intro h
      rw [h, cast_one] at h1
      exact Units.ext h1
  rw [h2]
  have h3 : (w.map mat).prod = dsum ((w.map und).map mat80).prod (decBlk (w.map hpart).prod) := by
    rw [← prod_decBlk, List.map_map]
    exact prod_dsum _ _ _
  rw [h3, dsum_eq_one, decBlk_eq_one, full]

open Classical in
theorem cogrowth_T (n : ℕ) :
    cogrowth T n = ((words Dc n).filter fun w => full (w.map und) ∧ (w.map hpart).prod = 1).card := by
  have hmem : ∀ x, letter x ∈ T := fun x => mem_image_of_mem _ (mem_univ _)
  let e : Dc ≃ T := Equiv.ofBijective (fun x => ⟨letter x, hmem x⟩)
    ⟨fun x y h => letter_injective (congrArg Subtype.val h), fun ⟨g, hg⟩ => by
      obtain ⟨x, _, rfl⟩ := mem_image.1 hg; exact ⟨x, rfl⟩⟩
  have he : ∀ g : T, letter (e.symm g) = g := fun g => congrArg Subtype.val (e.apply_symm_apply g)
  rw [cogrowth, Fintype.card_subtype]
  refine card_bij (fun w _ => List.ofFn fun i => e.symm (w i)) ?_ ?_ ?_
  · intro w hw
    rw [mem_filter] at hw ⊢
    refine ⟨mem_words.2 List.length_ofFn, (prod_letter _).1 ?_⟩
    rw [List.map_ofFn, ← hw.2]
    congr 2
    funext i; exact he _
  · intro w _ w' _ h
    have := List.ofFn_injective h
    funext i
    exact e.symm.injective (congrFun this i)
  · intro l hl
    rw [mem_filter, mem_words] at hl
    obtain ⟨rfl, hl⟩ := hl
    refine ⟨fun i => e (l.get i), ?_, ?_⟩
    · rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      rw [← prod_letter] at hl
      rw [← hl]
      congr 1
      conv_rhs => rw [← List.ofFn_get l, List.map_ofFn]
      rfl
    · simp only [Equiv.symm_apply_apply]
      exact List.ofFn_get l

/-- **Part (1) of Theorem K**: `a(8j+5) = 2^11 b(j)`, and `b(j)` has the parity of the number of `t` with `ℓ t ≤ j`. -/
theorem cogrowth_mod (j : ℕ) : ∃ b : ℕ, cogrowth T (8 * j + 5) = 2 ^ 11 * b ∧
    b % 2 = ((range (j + 1)).filter fun t => ell t ≤ j).card % 2 := by
  classical
  obtain ⟨b, h1, h2⟩ := count_mod adm_full j
  refine ⟨b, ?_, h2.trans (EE_mod j)⟩
  rw [cogrowth_T, ← h1]

end HK

#print axioms HK.cogrowth_mod
