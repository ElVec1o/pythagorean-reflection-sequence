import Mathlib.Algebra.Group.EvenFunction
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Periodic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# PW1: Abel summation against an odd function on `ZMod m`

`c : ZMod m → ℂ` odd, `cC c K = c(1) + … + c(K)`.
* `cC_bdd`: `cC c` is bounded (it is periodic, since the sum of an odd function over a period is `0`).
* `abel0`: for summable `y`, `∑ c(k+1) y k = ∑ cC(k+1) (y k - y (k+1))`; `abel`: the same with shifted indices.
* `summable_wt2`: `∑ (k n)^{-3/2}` over pairs converges (`wt n = 1/((n+1) √(n+1))`).
-/

namespace HT.R.PW

noncomputable section

section Abel

variable {m : ℕ} [NeZero m] (c : ZMod m → ℂ)

/-- A sum over `0, …, m-1` is a sum over `ZMod m`. -/
theorem sum_range_zmod {E : Type*} [AddCommMonoid E] (F : ZMod m → E) :
    ∑ j ∈ Finset.range m, F ((j : ℕ) : ZMod m) = ∑ x : ZMod m, F x := by
  refine Finset.sum_nbij' (fun j : ℕ => (j : ZMod m)) (fun x : ZMod m => x.val) ?_ ?_ ?_ ?_ ?_
  · intro a _
    exact Finset.mem_univ _
  · intro x _
    exact Finset.mem_range.2 (ZMod.val_lt x)
  · intro a ha
    exact ZMod.val_natCast_of_lt (Finset.mem_range.1 ha)
  · intro x _
    exact ZMod.natCast_zmod_val x
  · intro a _
    rfl

theorem sum_univ_zero (hc : Function.Odd c) : ∑ x : ZMod m, c x = 0 := by
  have h : ∑ x : ZMod m, c (-x) = ∑ x : ZMod m, c x := Equiv.sum_comp (Equiv.neg (ZMod m)) c
  have h2 : ∑ x : ZMod m, c (-x) = -∑ x : ZMod m, c x := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => hc x
  rw [h2] at h
  have h3 : (2 : ℂ) * ∑ x : ZMod m, c x = 0 := by linear_combination (-1 : ℂ) * h
  exact (mul_eq_zero.1 h3).resolve_left two_ne_zero

theorem odd_zero (hc : Function.Odd c) : c 0 = 0 := by
  have h : c 0 = -c 0 := by
    have := hc 0
    rwa [neg_zero] at this
  have h3 : (2 : ℂ) * c 0 = 0 := by linear_combination h
  exact (mul_eq_zero.1 h3).resolve_left two_ne_zero

/-- `C(K) = c(1) + … + c(K)`. -/
def cC (K : ℕ) : ℂ := ∑ j ∈ Finset.range K, c ((j + 1 : ℕ) : ZMod m)

theorem cC_zero : cC c 0 = 0 := by simp [cC]

theorem cC_succ (K : ℕ) : cC c (K + 1) = cC c K + c ((K + 1 : ℕ) : ZMod m) := by
  unfold cC
  rw [Finset.sum_range_succ]

theorem cC_periodic (hc : Function.Odd c) : Function.Periodic (cC c) m := by
  intro K
  have h1 : ∑ j ∈ Finset.range m, c ((K + j + 1 : ℕ) : ZMod m) = 0 := by
    have h2 : ∀ j ∈ Finset.range m, c ((K + j + 1 : ℕ) : ZMod m)
        = (fun x : ZMod m => c (((K + 1 : ℕ) : ZMod m) + x)) ((j : ℕ) : ZMod m) := by
      intro j _
      show c ((K + j + 1 : ℕ) : ZMod m) = c (((K + 1 : ℕ) : ZMod m) + ((j : ℕ) : ZMod m))
      congr 1
      rw [← Nat.cast_add]
      congr 1
      omega
    rw [Finset.sum_congr rfl h2, sum_range_zmod (fun x : ZMod m => c (((K + 1 : ℕ) : ZMod m) + x))]
    have h3 : ∑ x : ZMod m, c (((K + 1 : ℕ) : ZMod m) + x) = ∑ x : ZMod m, c x :=
      Equiv.sum_comp (Equiv.addLeft ((K + 1 : ℕ) : ZMod m)) c
    rw [h3, sum_univ_zero c hc]
  unfold cC
  rw [Finset.sum_range_add, h1, add_zero]

theorem cC_bdd (hc : Function.Odd c) : ∃ B : ℝ, 0 ≤ B ∧ ∀ K, ‖cC c K‖ ≤ B := by
  refine ⟨∑ j ∈ Finset.range m, ‖c ((j + 1 : ℕ) : ZMod m)‖,
    Finset.sum_nonneg fun _ _ => norm_nonneg _, fun K => ?_⟩
  have hK : K % m < m := Nat.mod_lt K (Nat.pos_of_ne_zero (NeZero.ne m))
  calc ‖cC c K‖ = ‖cC c (K % m)‖ := by rw [(cC_periodic c hc).map_mod_nat K]
    _ ≤ ∑ j ∈ Finset.range (K % m), ‖c ((j + 1 : ℕ) : ZMod m)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range m, ‖c ((j + 1 : ℕ) : ZMod m)‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hK.le) fun _ _ _ => norm_nonneg _

/-- `c` is bounded. -/
theorem norm_c_le (x : ZMod m) : ‖c x‖ ≤ ∑ y : ZMod m, ‖c y‖ :=
  Finset.single_le_sum (f := fun y : ZMod m => ‖c y‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ x)

theorem summable_bdd_mul {ι : Type*} {a y : ι → ℂ} {B : ℝ} (ha : ∀ i, ‖a i‖ ≤ B) (hy : Summable y) :
    Summable fun i => a i * y i := by
  have hn : Summable fun i => ‖y i‖ := summable_norm_iff.2 hy
  refine Summable.of_norm_bounded (hn.mul_left B) fun i => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (ha i) (norm_nonneg _)

/-- **Abel summation.** -/
theorem abel0 (hc : Function.Odd c) {y : ℕ → ℂ} (hy : Summable y) :
    ∑' k : ℕ, c ((k + 1 : ℕ) : ZMod m) * y k = ∑' k : ℕ, cC c (k + 1) * (y k - y (k + 1)) := by
  obtain ⟨B, -, hB⟩ := cC_bdd c hc
  have h1 : Summable fun k : ℕ => cC c (k + 1) * y k := summable_bdd_mul (fun k => hB (k + 1)) hy
  have h2 : Summable fun k : ℕ => cC c k * y k := summable_bdd_mul hB hy
  have h3 : Summable fun k : ℕ => cC c (k + 1) * y (k + 1) :=
    summable_bdd_mul (fun k => hB (k + 1)) ((summable_nat_add_iff 1).2 hy)
  calc ∑' k : ℕ, c ((k + 1 : ℕ) : ZMod m) * y k
      = ∑' k : ℕ, (cC c (k + 1) * y k - cC c k * y k) :=
        tsum_congr fun k => by rw [cC_succ]; ring
    _ = ∑' k : ℕ, cC c (k + 1) * y k - ∑' k : ℕ, cC c k * y k := h1.tsum_sub h2
    _ = ∑' k : ℕ, cC c (k + 1) * y k - ∑' k : ℕ, cC c (k + 1) * y (k + 1) := by
        have h4 : ∑' k : ℕ, cC c k * y k = cC c 0 * y 0 + ∑' k : ℕ, cC c (k + 1) * y (k + 1) :=
          h2.tsum_eq_zero_add
        rw [h4, cC_zero, zero_mul, zero_add]
    _ = ∑' k : ℕ, (cC c (k + 1) * y k - cC c (k + 1) * y (k + 1)) := (h1.tsum_sub h3).symm
    _ = ∑' k : ℕ, cC c (k + 1) * (y k - y (k + 1)) := tsum_congr fun k => (mul_sub _ _ _).symm

/-- Abel summation in the indexing of `PRODUCT_ROUTE.md`. -/
theorem abel (hc : Function.Odd c) {x : ℕ → ℂ} (hx : Summable x) :
    ∑' k : ℕ, c ((k + 1 : ℕ) : ZMod m) * x (k + 1)
      = ∑' k : ℕ, cC c (k + 1) * (x (k + 1) - x (k + 2)) :=
  abel0 c hc (y := fun k : ℕ => x (k + 1)) ((summable_nat_add_iff 1).2 hx)

end Abel

/-! ### The weight `(n+1)^{-3/2}` -/

/-- `(n+1)^{-3/2}`. -/
def wt (n : ℕ) : ℝ := 1 / (((n + 1 : ℕ) : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ))

theorem wt_nonneg (n : ℕ) : 0 ≤ wt n := by
  unfold wt
  positivity

theorem summable_wt : Summable wt := by
  have h : Summable fun n : ℕ => 1 / (n : ℝ) ^ (3 / 2 : ℝ) :=
    Real.summable_one_div_nat_rpow.2 (by norm_num)
  have h1 : Summable fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := (summable_nat_add_iff 1).2 h
  refine h1.congr fun n => ?_
  have hx : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.2 n.succ_pos
  have e : ((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) = ((n + 1 : ℕ) : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one, Real.sqrt_eq_rpow]
  unfold wt
  rw [e]

theorem summable_wt2 : Summable fun p : ℕ × ℕ => wt p.1 * wt p.2 :=
  summable_wt.mul_of_nonneg summable_wt (fun n => wt_nonneg n) (fun n => wt_nonneg n)

theorem max_wt (a b : ℕ) :
    1 / (max ((a + 1 : ℕ) : ℝ) ((b + 1 : ℕ) : ℝ)) ^ 3 ≤ wt a * wt b := by
  have ha : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) := Nat.cast_pos.2 a.succ_pos
  have hb : (0 : ℝ) < ((b + 1 : ℕ) : ℝ) := Nat.cast_pos.2 b.succ_pos
  unfold wt
  generalize ((a + 1 : ℕ) : ℝ) = x at ha ⊢
  generalize ((b + 1 : ℕ) : ℝ) = y at hb ⊢
  have hx : x ≤ max x y := le_max_left _ _
  have hy : y ≤ max x y := le_max_right _ _
  have hM : 0 < max x y := lt_of_lt_of_le ha hx
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 ha
  have hsy : 0 < Real.sqrt y := Real.sqrt_pos.2 hb
  have hs : Real.sqrt x * Real.sqrt y ≤ max x y := by
    calc Real.sqrt x * Real.sqrt y ≤ Real.sqrt (max x y) * Real.sqrt (max x y) :=
          mul_le_mul (Real.sqrt_le_sqrt hx) (Real.sqrt_le_sqrt hy) hsy.le (Real.sqrt_nonneg _)
      _ = max x y := Real.mul_self_sqrt hM.le
  have h1 : (x * Real.sqrt x) * (y * Real.sqrt y) ≤ (max x y) ^ 3 := by
    calc (x * Real.sqrt x) * (y * Real.sqrt y) = (x * y) * (Real.sqrt x * Real.sqrt y) := by ring
      _ ≤ (max x y * max x y) * max x y :=
          mul_le_mul (mul_le_mul hx hy hb.le hM.le) hs (mul_pos hsx hsy).le (mul_pos hM hM).le
      _ = (max x y) ^ 3 := by ring
  have h0 : 0 < (x * Real.sqrt x) * (y * Real.sqrt y) := mul_pos (mul_pos ha hsx) (mul_pos hb hsy)
  calc 1 / (max x y) ^ 3 ≤ 1 / ((x * Real.sqrt x) * (y * Real.sqrt y)) :=
        one_div_le_one_div_of_le h0 h1
    _ = 1 / (x * Real.sqrt x) * (1 / (y * Real.sqrt y)) := by
        rw [one_div_mul_one_div]

end

end HT.R.PW

#print axioms HT.R.PW.cC_bdd
#print axioms HT.R.PW.abel0
#print axioms HT.R.PW.summable_wt2
