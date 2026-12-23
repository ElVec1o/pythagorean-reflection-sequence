import HTGM12
import Mathlib.Tactic.Group

/-!
# HTGM12b: the generating set `X_F` of `W = (ℤ × F) ≀ ℤ` and pairs of letters of `S_lab`

`bW` (generator of the top group), `zW` (generator of the factor `ℤ` of the lamp group at the origin), `fW f`
(the element `f` of the factor `F` of the lamp group at the origin), and

  `X_F = {f b z f' b, f b, z f b}^{±1} ∪ {f, b⁻¹ f b : f ≠ 1}`    (Theorem C, `main:wreath`(ii)).

The letters of `S_lab` act on `W × Bool` (`step`; the `Bool` is the mode).  From a state with `ε = 0`:
two letters multiply the `W`-component on the right by an element of `X_F ∪ {1}` (`pair_mem`), and every element of
`X_F` arises (`mem_pair`).  Hence words: `pairs_word`, `word_pairs`.
-/

namespace HTGM12

open HTGM1 HTGM6 LL

variable {F : Type} [Group F]

/-- `W = (ℤ × F) ≀ ℤ` -/
abbrev W (F : Type) [Group F] : Type := Wr (Zl F)

theorem fin_single (x : Zl F) : (Function.mulSupport fun i : ℤ => if i = 0 then x else 1).Finite := by
  refine (Set.finite_singleton (0 : ℤ)).subset ?_
  intro i hi
  by_contra h
  simp only [Set.mem_singleton_iff] at h
  exact hi (by simp [h])

/-- `b`: the generator of the top group -/
def bW : W F := ⟨fun _ => 1, 1, by simp⟩

/-- `z`: the generator of the factor `ℤ` of the lamp group at the origin -/
def zW : W F := ⟨fun i => if i = 0 then mkZ 1 1 else 1, 0, fin_single _⟩

/-- `f`: an element of the factor `F` of the lamp group at the origin -/
def fW (f : F) : W F := ⟨fun i => if i = 0 then mkZ 0 f else 1, 0, fin_single _⟩

/-- the generating set `X_F` of Theorem C(ii) -/
def XF (F : Type) [Group F] : Set (W F) := {x |
  (∃ f f' : F, x = fW f * bW * zW * fW f' * bW ∨ x = (fW f * bW * zW * fW f' * bW)⁻¹) ∨
  (∃ f : F, x = fW f * bW ∨ x = (fW f * bW)⁻¹) ∨
  (∃ f : F, x = zW * fW f * bW ∨ x = (zW * fW f * bW)⁻¹) ∨
  (∃ f : F, f ≠ 1 ∧ (x = fW f ∨ x = bW⁻¹ * fW f * bW))}

theorem sg0 (f : F) : sg 0 f = fW f * bW := by
  refine Wr.ext (funext fun i => ?_) rfl
  show (if i = 0 then mkZ 0 f else 1) = (if i = 0 then mkZ 0 f else 1) * 1
  rw [mul_one]

theorem sg1 (f : F) : sg 1 f = zW * fW f * bW := by
  refine Wr.ext (funext fun i => ?_) rfl
  show (if i = 0 then mkZ 1 f else 1) =
    (if i = 0 then mkZ 1 1 else 1) * (if i - 0 = 0 then mkZ 0 f else 1) * 1
  by_cases hi : i = 0
  · rw [if_pos hi, if_pos hi, if_pos (show i - 0 = 0 by omega), mkZ_mul, mul_one, one_mul]
    rfl
  · rw [if_neg hi, if_neg hi, if_neg (show ¬ (i - 0 = 0) by omega), mul_one, mul_one]

theorem fW_mul (f g : F) : fW f * fW g = fW (f * g) := by
  refine Wr.ext (funext fun i => ?_) rfl
  show (if i = 0 then mkZ 0 f else 1) * (if i - 0 = 0 then mkZ 0 g else 1) =
    if i = 0 then mkZ 0 (f * g) else 1
  by_cases hi : i = 0
  · rw [if_pos hi, if_pos (show i - 0 = 0 by omega), if_pos hi, mkZ_mul]
    rfl
  · rw [if_neg hi, if_neg (show ¬ (i - 0 = 0) by omega), if_neg hi, mul_one]

theorem fW_one : fW (1 : F) = 1 := by
  refine Wr.ext (funext fun i => ?_) rfl
  show (if i = 0 then mkZ 0 (1 : F) else 1) = 1
  split_ifs <;> rfl

theorem fW_inv (f : F) : (fW f)⁻¹ = fW f⁻¹ :=
  inv_eq_of_mul_eq_one_right (by rw [fW_mul, mul_inv_cancel, fW_one])

/-! ### The action of `S_lab` on `W × Bool` -/

def step (x : W F × Bool) : GenL F → W F × Bool
  | .up f => (x.1 * sg (epsZ x.1.pos x.2) f, x.2)
  | .dn f => (x.1 * (sg (1 - epsZ x.1.pos x.2) f)⁻¹, x.2)
  | .nu => (x.1, !x.2)

theorem hat_act (p : PL F) (γ : GenL F) : hat (actL p γ) = step (hat p) γ := by
  cases γ with
  | up f => exact Prod.ext (Φ_up p f) rfl
  | dn f => exact Prod.ext (Φ_dn p f) rfl
  | nu => exact Prod.ext (Φ_nu p) rfl

theorem hat_one : hat (oneL : PL F) = (1, true) := Prod.ext Φ_one rfl

theorem hat_foldl (l : List (GenL F)) : ∀ p : PL F, hat (l.foldl actL p) = l.foldl step (hat p) := by
  induction l with
  | nil => intro p; rfl
  | cons γ l ih =>
    intro p
    simp only [List.foldl]
    rw [ih, hat_act]

theorem epsZ_cases (k : ℤ) (s : Bool) : epsZ k s = 0 ∨ epsZ k s = 1 := by
  unfold epsZ
  omega

theorem eps_succ (k : ℤ) (s : Bool) : epsZ (k + 1) s = 1 - epsZ k s := by
  unfold epsZ
  cases s <;> simp only [cond_true, cond_false] <;> omega

theorem eps_pred (k : ℤ) (s : Bool) : epsZ (k + -1) s = 1 - epsZ k s := by
  unfold epsZ
  cases s <;> simp only [cond_true, cond_false] <;> omega

theorem eps_not (k : ℤ) (s : Bool) : epsZ k (!s) = 1 - epsZ k s := by
  unfold epsZ
  cases s <;> simp only [cond_true, cond_false, Bool.not_true, Bool.not_false] <;> omega

theorem eps_inj {k : ℤ} {s s' : Bool} (h : epsZ k s = epsZ k s') : s = s' := by
  unfold epsZ at h
  cases s <;> cases s' <;> simp only [cond_true, cond_false] at h <;> first | rfl | omega

theorem eps_step (x : W F × Bool) (γ : GenL F) :
    epsZ (step x γ).1.pos (step x γ).2 = 1 - epsZ x.1.pos x.2 := by
  cases γ with
  | up f => exact eps_succ x.1.pos x.2
  | dn f => exact eps_pred x.1.pos x.2
  | nu => exact eps_not x.1.pos x.2

theorem eps_foldl (l : List (GenL F)) : ∀ x : W F × Bool,
    epsZ (l.foldl step x).1.pos (l.foldl step x).2 = (epsZ x.1.pos x.2 + l.length) % 2 := by
  induction l with
  | nil =>
    intro x
    have := epsZ_cases x.1.pos x.2
    simp only [List.foldl, List.length_nil]
    omega
  | cons γ l ih =>
    intro x
    have h1 := epsZ_cases x.1.pos x.2
    have h2 := eps_step x γ
    simp only [List.foldl, List.length_cons]
    rw [ih, h2]
    omega

variable (w : W F) (s : Bool) (f : F)

theorem step_up0 (h : epsZ w.pos s = 0) : step (w, s) (.up f) = (w * sg 0 f, s) := by
  show (w * sg (epsZ w.pos s) f, s) = _
  rw [h]

theorem step_up1 (h : epsZ w.pos s = 1) : step (w, s) (.up f) = (w * sg 1 f, s) := by
  show (w * sg (epsZ w.pos s) f, s) = _
  rw [h]

theorem step_dn0 (h : epsZ w.pos s = 0) : step (w, s) (.dn f) = (w * (sg 1 f)⁻¹, s) := by
  show (w * (sg (1 - epsZ w.pos s) f)⁻¹, s) = _
  rw [h]
  rfl

theorem step_dn1 (h : epsZ w.pos s = 1) : step (w, s) (.dn f) = (w * (sg 0 f)⁻¹, s) := by
  show (w * (sg (1 - epsZ w.pos s) f)⁻¹, s) = _
  rw [h]
  rfl

theorem step_nu : step (w, s) (.nu : GenL F) = (w, !s) := rfl

theorem eps_sg (e : ℤ) (h : epsZ w.pos s = 0) : epsZ (w * sg e f).pos s = 1 := by
  show epsZ (w.pos + 1) s = 1
  rw [eps_succ, h]
  rfl

theorem eps_sgi (e : ℤ) (h : epsZ w.pos s = 0) : epsZ (w * (sg e f)⁻¹).pos s = 1 := by
  show epsZ (w.pos + -1) s = 1
  rw [eps_pred, h]
  rfl

theorem eps_nu (h : epsZ w.pos s = 0) : epsZ w.pos (!s) = 1 := by
  rw [eps_not, h]
  rfl

end HTGM12

#print axioms HTGM12.hat_act
#print axioms HTGM12.eps_foldl
#print axioms HTGM12.sg1
