import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Support
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn

/-!
# HTLL1: the lamplighter group `F ≀ ℤ` (restricted wreath product) and its cogrowth

`Wr F`: pairs `(η, K)`, `η : ℤ → F` with finite `mulSupport` (the lamps), `K : ℤ` (the lamplighter), with
`(η, K) (η', K') = (i ↦ η i * η' (i - K), K + K')`.  `gen true f = f t = (δ_f, 1)`, `gen false f = (f t)⁻¹`.
`S F` is the set of these `2 |F|` elements.  `cogrowth S n` is the number of words of length `n` over `S` with product `1`
(same text as `HK.cogrowth`, HKSet).
-/

namespace LL

noncomputable section

variable {F : Type*} [Group F]

@[ext]
structure Wr (F : Type*) [Group F] where
  lamp : ℤ → F
  pos : ℤ
  fin : (Function.mulSupport lamp).Finite

namespace Wr

instance : Mul (Wr F) where
  mul a b :=
    { lamp := fun i => a.lamp i * b.lamp (i - a.pos)
      pos := a.pos + b.pos
      fin := by
        refine (a.fin.union ((b.fin.preimage (f := fun i : ℤ => i - a.pos)
          (fun x _ y _ h => by simpa using h)))).subset ?_
        intro i hi
        by_contra h
        simp only [Set.mem_union, Set.mem_preimage, Function.mem_mulSupport, not_or, not_not] at h
        exact hi (by simp [h.1, h.2]) }

instance : One (Wr F) where
  one := ⟨fun _ => 1, 0, by simp⟩

instance : Inv (Wr F) where
  inv a :=
    { lamp := fun i => (a.lamp (i + a.pos))⁻¹
      pos := -a.pos
      fin := by
        refine (a.fin.preimage (f := fun i : ℤ => i + a.pos) (fun x _ y _ h => by simpa using h)).subset ?_
        intro i hi
        by_contra h
        simp only [Set.mem_preimage, Function.mem_mulSupport, not_not] at h
        exact hi (by simp [h]) }

@[simp] lemma mul_lamp (a b : Wr F) (i : ℤ) : (a * b).lamp i = a.lamp i * b.lamp (i - a.pos) := rfl
@[simp] lemma mul_pos (a b : Wr F) : (a * b).pos = a.pos + b.pos := rfl
@[simp] lemma one_lamp (i : ℤ) : (1 : Wr F).lamp i = 1 := rfl
@[simp] lemma one_pos : (1 : Wr F).pos = 0 := rfl
@[simp] lemma inv_lamp (a : Wr F) (i : ℤ) : (a⁻¹).lamp i = (a.lamp (i + a.pos))⁻¹ := rfl
@[simp] lemma inv_pos (a : Wr F) : (a⁻¹).pos = -a.pos := rfl

instance : Group (Wr F) where
  mul_assoc a b c := by
    ext i
    · simp only [mul_lamp, mul_pos]
      rw [mul_assoc, sub_add_eq_sub_sub]
    · simp [add_assoc]
  one_mul a := by ext i <;> simp
  mul_one a := by ext i <;> simp
  inv_mul_cancel a := by
    ext i
    · simp
    · simp

end Wr

/-- `f t = (δ_f, 1)`. -/
def up (f : F) : Wr F :=
  ⟨fun i => if i = 0 then f else 1, 1, by
    refine (Set.finite_singleton (0 : ℤ)).subset ?_
    intro i hi
    by_contra h
    simp only [Set.mem_singleton_iff] at h
    exact hi (by simp [h])⟩

/-- `b = true`: `f t`; `b = false`: `(f t)⁻¹`. -/
def gen (x : Bool × F) : Wr F := if x.1 then up x.2 else (up x.2)⁻¹

lemma mul_up (h : Wr F) (f : F) :
    (h * up f).lamp = fun i => if i = h.pos then h.lamp i * f else h.lamp i := by
  funext i
  by_cases hi : i = h.pos
  · simp [up, hi]
  · have : i - h.pos ≠ 0 := sub_ne_zero.2 hi
    simp [up, hi, this]

lemma mul_up_pos (h : Wr F) (f : F) : (h * up f).pos = h.pos + 1 := rfl

lemma mul_up_inv (h : Wr F) (f : F) :
    (h * (up f)⁻¹).lamp = fun i => if i = h.pos - 1 then h.lamp i * f⁻¹ else h.lamp i := by
  funext i
  by_cases hi : i = h.pos - 1
  · have : i - h.pos + 1 = 0 := by omega
    simp [up, hi]
  · have : i - h.pos + 1 ≠ 0 := by omega
    simp [up, hi, this]

lemma mul_up_inv_pos (h : Wr F) (f : F) : (h * (up f)⁻¹).pos = h.pos - 1 := by
  simp [up, sub_eq_add_neg]

lemma gen_injective : Function.Injective (gen : Bool × F → Wr F) := by
  rintro ⟨b, f⟩ ⟨b', f'⟩ h
  have hp : (gen (b, f)).pos = (gen (b', f')).pos := by rw [h]
  have hl : ∀ i, (gen (b, f)).lamp i = (gen (b', f')).lamp i := fun i => by rw [h]
  cases b <;> cases b' <;> simp only [gen, Bool.false_eq_true, if_true, if_false] at hp hl
  · have := hl (-1)
    simp [up] at this
    simp [this]
  · simp [up] at hp
  · simp [up] at hp
  · have := hl 0
    simp [up] at this
    simp [this]

section

variable [Fintype F] [DecidableEq F]

/-- The generating set `{f t} ∪ {(f t)⁻¹}`, `2 |F|` elements. -/
def S (F : Type*) [Group F] [Fintype F] [DecidableEq F] [DecidableEq (Wr F)] : Finset (Wr F) :=
  Finset.univ.image gen

end

/-- The number of words of length `n` in the finite set `S` that are equal to 1 (same text as `HK.cogrowth`). -/
def cogrowth {Γ : Type*} [Group Γ] [DecidableEq Γ] (S : Finset Γ) (n : ℕ) : ℕ :=
  Fintype.card {w : Fin n → S // (List.ofFn fun i => (w i : Γ)).prod = 1}

/-- The same count over the index type `Bool × F`. -/
def cnt (n : ℕ) (h : Wr F) [Fintype F] [DecidableEq (Wr F)] : ℕ :=
  (Finset.univ.filter fun w : Fin n → Bool × F => (List.ofFn fun i => gen (w i)).prod = h).card

variable [Fintype F] [DecidableEq F] [DecidableEq (Wr F)]

lemma card_S : (S F).card = Fintype.card (Bool × F) := by
  rw [S, Finset.card_image_of_injective _ gen_injective, Finset.card_univ]

theorem cogrowth_eq (n : ℕ) : cogrowth (S F) n = cnt n (1 : Wr F) := by
  classical
  unfold cogrowth cnt
  let e : (Bool × F) ≃ (S F) :=
    Equiv.ofBijective (fun x => ⟨gen x, by simp [S]⟩)
      ⟨fun x y h => gen_injective (by simpa using congrArg Subtype.val h),
       fun y => by
         obtain ⟨y, hy⟩ := y
         simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hy
         obtain ⟨x, rfl⟩ := hy
         exact ⟨x, rfl⟩⟩
  rw [← Fintype.card_subtype]
  refine (Fintype.card_congr ?_).symm
  refine Equiv.subtypeEquiv (Equiv.arrowCongr (Equiv.refl (Fin n)) e) ?_
  intro w
  simp [e, Equiv.arrowCongr]

end

end LL

#print axioms LL.cogrowth_eq
