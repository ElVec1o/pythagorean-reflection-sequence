import HTWR3
import HTGM12c
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# HTWR4: the growth series of `W = (ℤ × F) ≀ ℤ` for `Y_F` is rational (`main:wreath`(i))

`Y_F = {z, z⁻¹} ∪ (F ∖ 1) ∪ {b, b⁻¹}`, where `z` generates the factor `ℤ` of the lamp group at the origin and `b`
generates the top group.  `F` is any finite group (the trivial group is allowed).

* `YF_generates`, `YF_sphere_finite`: `Y_F` generates `W`, and its spheres are finite.
* `growthY_eq`: with `P = (1 + x)(1 + (|F| - 1) x)`,
  `growth * (1 - x - x² P)² (1 - x - x P) = P (1 - x) (1 - x²)² (1 - x + x P)`.
* `main_wreath_i`: the growth series is the quotient of two integer polynomials, the denominator having constant
  coefficient `1`.
-/

namespace HTWR4

open HTWR HTGM
open HTGM12 (W Zl mkZ mkZ_mul mkZ_one mkZ_inv mkZ_inj bW zW fW)
open Classical

noncomputable section

variable {F : Type} [Group F]

/-- the generating set `{z^±1} ∪ (F ∖ 1) ∪ {b^±1}` -/
def YF (F : Type) [Group F] : Set (W F) :=
  {x | (x = zW ∨ x = zW⁻¹) ∨ (∃ f : F, f ≠ 1 ∧ x = fW f) ∨ (x = bW ∨ x = bW⁻¹)}

/-- the growth series of `W` for `Y_F`: the coefficient of `x^n` is the number of elements of length `n` -/
def growthY (F : Type) [Group F] : PowerSeries ℤ :=
  PowerSeries.mk fun n => (Nat.card {w : W F // HTGM12.IsLen (YF F) w n} : ℤ)

/-! ### The lamp group -/

/-- the generators of the lamp group `ℤ × F` -/
def YL (F : Type) [Group F] : Set (Zl F) :=
  {y | (y = mkZ 1 1 ∨ y = mkZ (-1) 1) ∨ ∃ f : F, f ≠ 1 ∧ y = mkZ 0 f}

/-- the word length of `ℤ × F` for `YL F` -/
def Nz (z : Zl F) : ℕ := (Multiplicative.toAdd z.1).natAbs + (if z.2 = 1 then 0 else 1)

theorem Nz_mk (n : ℤ) (f : F) : Nz (mkZ n f) = n.natAbs + (if f = 1 then 0 else 1) := rfl

theorem exists_mk (z : Zl F) : ∃ n f, z = mkZ n f := ⟨Multiplicative.toAdd z.1, z.2, rfl⟩

theorem Nrm_Nz : Nrm (YL F) (Nz (F := F)) where
  one := by
    rw [← mkZ_one, Nz_mk, if_pos rfl]
    rfl
  up := by
    intro x y hy
    obtain ⟨n, f, rfl⟩ := exists_mk x
    rcases hy with (rfl | rfl) | ⟨g, _, rfl⟩
    · rw [mkZ_mul, mul_one, Nz_mk, Nz_mk]
      omega
    · rw [mkZ_mul, mul_one, Nz_mk, Nz_mk]
      omega
    · rw [mkZ_mul, add_zero, Nz_mk, Nz_mk]
      split_ifs <;> omega
  down := by
    intro x hx
    obtain ⟨n, f, rfl⟩ := exists_mk x
    rcases lt_trichotomy n 0 with h | h | h
    · refine ⟨mkZ (n + 1) f, mkZ (-1) 1, Or.inl (Or.inr rfl), ?_, ?_⟩
      · rw [mkZ_mul, mul_one, add_neg_cancel_right]
      · rw [Nz_mk, Nz_mk]
        omega
    · subst h
      have hf : f ≠ 1 := fun e => hx (by rw [e, mkZ_one])
      refine ⟨mkZ 0 1, mkZ 0 f, Or.inr ⟨f, hf, rfl⟩, ?_, ?_⟩
      · rw [mkZ_mul, one_mul, add_zero]
      · rw [Nz_mk, Nz_mk, if_pos rfl, if_neg hf]
    · refine ⟨mkZ (n - 1) f, mkZ 1 1, Or.inl (Or.inl rfl), ?_, ?_⟩
      · rw [mkZ_mul, mul_one, sub_add_cancel]
      · rw [Nz_mk, Nz_mk]
        omega

theorem at0_neg : at0 (mkZ (-1) (1 : F)) = zW⁻¹ := by
  refine LL.Wr.ext (funext fun i => ?_) rfl
  show (if i = 0 then mkZ (-1) (1 : F) else 1) = (if i + 0 = 0 then mkZ 1 1 else 1)⁻¹
  rw [add_zero]
  split_ifs
  · rw [mkZ_inv, inv_one]
  · rw [inv_one]

theorem GY_YL : GY (YL F) = YF F := by
  have e1 : at0 (mkZ 1 (1 : F)) = zW := rfl
  have e2 : ∀ f : F, at0 (mkZ 0 f) = fW f := fun _ => rfl
  have e3 : (top : W F) = bW := rfl
  ext x
  constructor
  · rintro (⟨y, (rfl | rfl) | ⟨f, hf, rfl⟩, rfl⟩ | rfl | rfl)
    · exact Or.inl (Or.inl e1)
    · exact Or.inl (Or.inr at0_neg)
    · exact Or.inr (Or.inl ⟨f, hf, e2 f⟩)
    · exact Or.inr (Or.inr (Or.inl e3))
    · exact Or.inr (Or.inr (Or.inr (by rw [e3])))
  · rintro ((rfl | rfl) | ⟨f, hf, rfl⟩ | rfl | rfl)
    · exact Or.inl ⟨_, Or.inl (Or.inl rfl), e1.symm⟩
    · exact Or.inl ⟨_, Or.inl (Or.inr rfl), at0_neg.symm⟩
    · exact Or.inl ⟨_, Or.inr ⟨f, hf, rfl⟩, (e2 f).symm⟩
    · exact Or.inr (Or.inl e3.symm)
    · exact Or.inr (Or.inr (by rw [e3]))

theorem isLen_YF (w : W F) (n : ℕ) : HTGM12.IsLen (YF F) w n ↔ HTWR.IsLen (GY (YL F)) w n := by
  rw [GY_YL]
  exact Iff.rfl

theorem growthY_growth : growthY F = growth ℤ (GY (YL F)) := by
  unfold growthY growth
  simp only [isLen_YF]

/-! ### The growth series of the lamp group -/

section lampseries

open PowerSeries

theorem geom : FB (fun k : ℕ => k) ∧ gs ℤ (fun k : ℕ => k) * (1 - X) = 1 := by
  have f : FB (fun k : ℕ => k) := fun n => Set.finite_Iic n
  obtain ⟨f', e'⟩ := gs_succ (A := ℤ) f
  have h := (gs_split (A := ℤ) (fun _ : Unit => (0 : ℕ)) (fun k : ℕ => k + 1)
    (fun _ _ _ => rfl) (fun _ _ h => Nat.succ_injective h) (fun _ b h => absurd h.symm (Nat.succ_ne_zero b))
    (fun i => by
      cases i with
      | zero => exact Or.inl ⟨(), rfl⟩
      | succ k => exact Or.inr ⟨k, rfl⟩)
    (d := fun k : ℕ => k) (fun _ => Set.toFinite _) f').2
  have h0 : gs ℤ (fun _ : Unit => (0 : ℕ)) = 1 := by
    unfold gs
    rw [psum_fintype]
    simp
  rw [h0, e'] at h
  exact ⟨f, by linear_combination h⟩

theorem gs_Z : FB (fun z : Multiplicative ℤ => (Multiplicative.toAdd z).natAbs) ∧
    gs ℤ (fun z : Multiplicative ℤ => (Multiplicative.toAdd z).natAbs) * (1 - X) = 1 + X := by
  obtain ⟨f, e⟩ := geom
  obtain ⟨f', e'⟩ := gs_succ (A := ℤ) f
  obtain ⟨h1, h2⟩ := gs_split (A := ℤ) (fun k : ℕ => Multiplicative.ofAdd (Int.ofNat k))
    (fun k : ℕ => Multiplicative.ofAdd (Int.negSucc k))
    (fun _ _ h => Int.ofNat.inj (Multiplicative.ofAdd.injective h))
    (fun _ _ h => Int.negSucc.inj (Multiplicative.ofAdd.injective h))
    (fun _ _ h => Int.noConfusion (Multiplicative.ofAdd.injective h))
    (fun i => by
      obtain ⟨k, rfl⟩ := Multiplicative.ofAdd.surjective i
      cases k with
      | ofNat k => exact Or.inl ⟨k, rfl⟩
      | negSucc k => exact Or.inr ⟨k, rfl⟩)
    (d := fun z : Multiplicative ℤ => (Multiplicative.toAdd z).natAbs) f f'
  refine ⟨h1, ?_⟩
  have h2' : gs ℤ (fun z : Multiplicative ℤ => (Multiplicative.toAdd z).natAbs) =
      gs ℤ (fun k : ℕ => k) + gs ℤ (fun k : ℕ => k + 1) := h2
  rw [h2', e']
  linear_combination (1 + X) * e

theorem gs_F [Fintype F] : gs ℤ (fun f : F => if f = 1 then 0 else 1) =
    1 + ((Fintype.card F : PowerSeries ℤ) - 1) * X := by
  have key : ∀ f : F, (X : PowerSeries ℤ) ^ (if f = 1 then 0 else 1) = X + (if f = 1 then 1 - X else 0) := by
    intro f
    split_ifs
    · ring
    · ring
  unfold gs
  rw [psum_fintype, Finset.sum_congr rfl (fun f _ => key f), Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Finset.sum_ite_eq' Finset.univ (1 : F), if_pos (Finset.mem_univ _)]
  ring

theorem gs_Nz [Fintype F] : FB (Nz (F := F)) ∧
    gs ℤ (Nz (F := F)) * (1 - X) = (1 + X) * (1 + ((Fintype.card F : PowerSeries ℤ) - 1) * X) := by
  obtain ⟨h1, h2⟩ := gs_prod (A := ℤ) gs_Z.1 (show FB (fun f : F => if f = 1 then 0 else 1) from
    fun _ => Set.toFinite _)
  refine ⟨h1, ?_⟩
  have h2' : gs ℤ (Nz (F := F)) = _ := h2
  rw [h2', gs_F]
  linear_combination (1 + ((Fintype.card F : PowerSeries ℤ) - 1) * X) * gs_Z.2

end lampseries

/-! ### The theorem -/

/-- `Y_F` generates `W` -/
theorem YF_generates (w : W F) : ∃ n, HTGM12.IsLen (YF F) w n := ⟨_, (isLen_YF w _).2 (isLen_L Nrm_Nz w)⟩

/-- the spheres of `W` for `Y_F` are finite -/
theorem YF_sphere_finite [Fintype F] (n : ℕ) : Finite {w : W F // HTGM12.IsLen (YF F) w n} := by
  have := sphere_finite (Nrm_Nz (F := F)) gs_Nz.1 n
  exact Finite.of_equiv _ (Equiv.subtypeEquivRight fun w => (isLen_YF w n).symm)

section poly

open Polynomial

/-- `P = (1 + x)(1 + (|F| - 1) x)` -/
def Pp (F : Type) [Fintype F] : ℤ[X] := (1 + X) * (1 + ((Fintype.card F : ℤ[X]) - 1) * X)

/-- the numerator -/
def num (F : Type) [Fintype F] : ℤ[X] := Pp F * (1 - X) * (1 - X ^ 2) ^ 2 * (1 - X + X * Pp F)

/-- the denominator -/
def den (F : Type) [Fintype F] : ℤ[X] := (1 - X - X ^ 2 * Pp F) ^ 2 * (1 - X - X * Pp F)

theorem den_coeff_zero (F : Type) [Fintype F] : (den F).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero]
  simp [den]

end poly

/-- the growth series of `W` for `Y_F` is `num F / den F` -/
theorem growthY_eq (F : Type) [Group F] [Fintype F] :
    growthY F * (den F : PowerSeries ℤ) = (num F : PowerSeries ℤ) := by
  have hX : Polynomial.coeToPowerSeries.ringHom (Polynomial.X : Polynomial ℤ) = PowerSeries.X := Polynomial.coe_X
  have hP : Polynomial.coeToPowerSeries.ringHom (Pp F) =
      (1 + PowerSeries.X) * (1 + ((Fintype.card F : PowerSeries ℤ) - 1) * PowerSeries.X) := by
    simp only [Pp, map_mul, map_add, map_sub, map_one, map_natCast, hX]
  show growthY F * Polynomial.coeToPowerSeries.ringHom (den F) = Polynomial.coeToPowerSeries.ringHom (num F)
  simp only [den, num, map_mul, map_add, map_sub, map_one, map_pow, hX]
  rw [hP, ← gs_Nz.2, growthY_growth]
  have h := parry ℤ (Nrm_Nz (F := F)) gs_Nz.1
  linear_combination (1 - PowerSeries.X) ^ 3 * h

/-- **Theorem `main:wreath`(i).**  For a finite group `F`, the growth series of `W = (ℤ × F) ≀ ℤ` with respect to
`Y_F = {z^±1} ∪ (F ∖ 1) ∪ {b^±1}` is rational. -/
theorem main_wreath_i (F : Type) [Group F] [Fintype F] :
    ∃ p q : Polynomial ℤ, q.coeff 0 = 1 ∧ growthY F * (q : PowerSeries ℤ) = (p : PowerSeries ℤ) :=
  ⟨num F, den F, den_coeff_zero F, growthY_eq F⟩

end

end HTWR4

#print axioms HTWR4.YF_generates
#print axioms HTWR4.YF_sphere_finite
#print axioms HTWR4.den_coeff_zero
#print axioms HTWR4.growthY_eq
#print axioms HTWR4.main_wreath_i
