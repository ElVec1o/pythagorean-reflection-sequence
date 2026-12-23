import HTLL2
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# HTLL4: closed walks in a strip, as a power series in `Y = X/(1+X²)`

`vI I n K` = number of `n`-step paths `0 → K` all of whose edges lie in `I`.  Its series `Vs I K` satisfies
`V_K = [K=0] + X ([K-1 ∈ I] V_{K-1} + [K ∈ I] V_{K+1})`.  After `X ↦ Y` the solution is unique (order argument) and for
`I = Ico (-p) r` it is the explicit Dirichlet family `gh p r`, whose value at `0` is
`g p r = (1+q)(1-q^(p+1))(1-q^(r+1)) / ((1-q)(1-q^(p+r+2)))`, `q = X²`.
-/

namespace LL

open PowerSeries

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- `Y = X / (1 + X²)` -/
def Ys : ℚ⟦X⟧ := X * (1 + X ^ 2)⁻¹

lemma one_add_sq_inv : (1 + X ^ 2 : ℚ⟦X⟧) * (1 + X ^ 2)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp)

lemma Ys_mul : Ys * (1 + X ^ 2) = X := by
  unfold Ys; linear_combination X * one_add_sq_inv

lemma hasSubst_Ys : HasSubst Ys :=
  HasSubst.of_constantCoeff_zero' (by simp [Ys])

/-- substitution `X ↦ Y` as an algebra homomorphism -/
def sg : ℚ⟦X⟧ →ₐ[ℚ] ℚ⟦X⟧ := substAlgHom hasSubst_Ys

lemma sg_X : sg X = Ys := substAlgHom_X hasSubst_Ys

/-! ### path counts in a set of edges -/

def vI (I : Finset ℤ) (n : ℕ) (K : ℤ) : ℚ := PS n K (fun E => if E ⊆ I then 1 else 0)

def Vs (I : Finset ℤ) (K : ℤ) : ℚ⟦X⟧ := PowerSeries.mk fun n => vI I n K

lemma PS_ite (c : Prop) [Decidable c] (n : ℕ) (K : ℤ) (Φ : Finset ℤ → ℚ) :
    PS n K (fun E => if c then Φ E else 0) = if c then PS n K Φ else 0 := by
  by_cases h : c <;> simp [h, PS]

lemma vI_zero (I : Finset ℤ) (K : ℤ) : vI I 0 K = if K = 0 then 1 else 0 := by
  simp [vI, PS_zero]

lemma vI_succ (I : Finset ℤ) (n : ℕ) (K : ℤ) :
    vI I (n + 1) K = (if K - 1 ∈ I then vI I n (K - 1) else 0) + (if K ∈ I then vI I n (K + 1) else 0) := by
  unfold vI
  rw [PS_succ, Fintype.sum_bool]
  have h : ∀ (P e : ℤ), PS n P (fun E => if insert e E ⊆ I then (1 : ℚ) else 0) =
      if e ∈ I then PS n P (fun E => if E ⊆ I then 1 else 0) else 0 := by
    intro P e
    rw [← PS_ite]
    congr 1
    funext E
    by_cases he : e ∈ I <;> simp [Finset.insert_subset_iff, he]
  simp only [step, edgOf, if_true, Bool.false_eq_true, if_false]
  rw [h, h]
  simp

lemma Vs_rec (I : Finset ℤ) (K : ℤ) :
    Vs I K = (if K = 0 then 1 else 0) +
      X * ((if K - 1 ∈ I then Vs I (K - 1) else 0) + (if K ∈ I then Vs I (K + 1) else 0)) := by
  ext n
  cases n with
  | zero =>
    by_cases hK : K = 0 <;> simp [Vs, vI_zero, hK]
  | succ n =>
    rw [map_add, coeff_succ_X_mul, Vs, coeff_mk, vI_succ]
    have : (coeff (n + 1)) (if K = 0 then (1 : ℚ⟦X⟧) else 0) = 0 := by
      split_ifs <;> simp
    rw [this, zero_add]
    by_cases h1 : K - 1 ∈ I <;> by_cases h2 : K ∈ I <;> simp [h1, h2, Vs]

lemma Ws_rec (I : Finset ℤ) (K : ℤ) :
    sg (Vs I K) = (if K = 0 then 1 else 0) +
      Ys * ((if K - 1 ∈ I then sg (Vs I (K - 1)) else 0) + (if K ∈ I then sg (Vs I (K + 1)) else 0)) := by
  conv_lhs => rw [Vs_rec]
  rw [map_add, map_mul, sg_X]
  have h1 : sg (if K = 0 then (1 : ℚ⟦X⟧) else 0) = if K = 0 then 1 else 0 := by
    split_ifs <;> simp
  rw [h1, map_add]
  congr 3 <;> split_ifs <;> simp

/-! ### uniqueness -/

theorem sys_unique (I : Finset ℤ) (W W' : ℤ → ℚ⟦X⟧)
    (h : ∀ K, W K = (if K = 0 then 1 else 0) +
      Ys * ((if K - 1 ∈ I then W (K - 1) else 0) + (if K ∈ I then W (K + 1) else 0)))
    (h' : ∀ K, W' K = (if K = 0 then 1 else 0) +
      Ys * ((if K - 1 ∈ I then W' (K - 1) else 0) + (if K ∈ I then W' (K + 1) else 0))) :
    W = W' := by
  have hD : ∀ K, W K - W' K = Ys * ((if K - 1 ∈ I then W (K - 1) - W' (K - 1) else 0) +
      (if K ∈ I then W (K + 1) - W' (K + 1) else 0)) := by
    intro K
    rw [h K, h' K]
    by_cases h1 : K - 1 ∈ I <;> by_cases h2 : K ∈ I <;> simp [h1, h2] <;> ring
  have key : ∀ N K, X ^ N ∣ W K - W' K := by
    intro N
    induction N with
    | zero => intro K; simp
    | succ N ih =>
      intro K
      rw [hD K]
      have hY : (X : ℚ⟦X⟧) ∣ Ys := ⟨(1 + X ^ 2)⁻¹, rfl⟩
      have h2 : X ^ N ∣ (if K - 1 ∈ I then W (K - 1) - W' (K - 1) else 0) +
          (if K ∈ I then W (K + 1) - W' (K + 1) else 0) := by
        refine dvd_add ?_ ?_
        · split_ifs
          · exact ih _
          · exact dvd_zero _
        · split_ifs
          · exact ih _
          · exact dvd_zero _
      rw [pow_succ']
      exact mul_dvd_mul hY h2
  funext K
  have : W K - W' K = 0 := by
    ext n
    simpa using (PowerSeries.X_pow_dvd_iff.1 (key (n + 1) K)) n (Nat.lt_succ_self n)
  exact sub_eq_zero.1 this

/-! ### the Dirichlet family -/

section Strip

variable (p r : ℕ)

def Dn : ℚ⟦X⟧ := ((1 - X ^ 2) * (1 - (X ^ 2) ^ (p + r + 2)))⁻¹

lemma Dn_mul : Dn p r * ((1 - X ^ 2) * (1 - (X ^ 2) ^ (p + r + 2))) = 1 :=
  PowerSeries.inv_mul_cancel _ (by simp)

def alp : ℚ⟦X⟧ := (1 + X ^ 2) * (1 - (X ^ 2) ^ (p + 1)) * Dn p r
def bet : ℚ⟦X⟧ := (1 + X ^ 2) * (1 - (X ^ 2) ^ (r + 1)) * Dn p r

/-- the right half: `K = k ≥ 0` -/
def Rf (k : ℕ) : ℚ⟦X⟧ := alp p r * X ^ k * (1 - (X ^ 2) ^ (r + 1 - k))
/-- the left half: `K = -k ≤ 0` -/
def Lf (k : ℕ) : ℚ⟦X⟧ := bet p r * X ^ k * (1 - (X ^ 2) ^ (p + 1 - k))

def gh (K : ℤ) : ℚ⟦X⟧ := if 0 ≤ K then Rf p r K.toNat else Lf p r (-K).toNat

/-- the value at the origin -/
def gg : ℚ⟦X⟧ := (1 + X ^ 2) * (1 - (X ^ 2) ^ (p + 1)) * (1 - (X ^ 2) ^ (r + 1)) * Dn p r

lemma Rf_zero : Rf p r 0 = gg p r := by
  unfold Rf gg alp; simp; ring

lemma Lf_zero : Lf p r 0 = gg p r := by
  unfold Lf gg bet; simp; ring

lemma Rf_of_le (k : ℕ) (hk : r + 1 ≤ k) : Rf p r k = 0 := by
  unfold Rf; rw [Nat.sub_eq_zero_of_le hk]; simp

lemma Lf_of_le (k : ℕ) (hk : p + 1 ≤ k) : Lf p r k = 0 := by
  unfold Lf; rw [Nat.sub_eq_zero_of_le hk]; simp

/-- interior recursion, right half -/
lemma Rf_rec (k : ℕ) (hk : k + 1 ≤ r) : Rf p r (k + 1) = Ys * (Rf p r k + Rf p r (k + 2)) := by
  unfold Rf
  obtain ⟨j, hj⟩ : ∃ j, r + 1 = k + 2 + j := ⟨r + 1 - (k + 2), by omega⟩
  have e0 : r + 1 - k = j + 2 := by omega
  have e1 : r + 1 - (k + 1) = j + 1 := by omega
  have e2 : r + 1 - (k + 2) = j := by omega
  rw [e0, e1, e2]
  linear_combination (alp p r * X ^ k * (1 - (X ^ 2) ^ (j + 1))) * (-Ys_mul)

lemma Lf_rec (k : ℕ) (hk : k + 1 ≤ p) : Lf p r (k + 1) = Ys * (Lf p r k + Lf p r (k + 2)) := by
  unfold Lf
  obtain ⟨j, hj⟩ : ∃ j, p + 1 = k + 2 + j := ⟨p + 1 - (k + 2), by omega⟩
  have e0 : p + 1 - k = j + 2 := by omega
  have e1 : p + 1 - (k + 1) = j + 1 := by omega
  have e2 : p + 1 - (k + 2) = j := by omega
  rw [e0, e1, e2]
  linear_combination (bet p r * X ^ k * (1 - (X ^ 2) ^ (j + 1))) * (-Ys_mul)

lemma ring_key0 {R : Type*} [CommRing R] (Q u v Z D : R) (hZ : (1 + Q) * Z = 1)
    (hD : D * ((1 - Q) * (1 - Q * Q * u * v)) = 1) :
    (1 + Q) * (1 - Q * u) * D * (1 - Q * v) =
      1 + Q * Z * ((1 + Q) * (1 - Q * u) * D * (1 - v) + (1 + Q) * (1 - Q * v) * D * (1 - u)) := by
  linear_combination hD - Q * D * ((1 - Q * u) * (1 - v) + (1 - Q * v) * (1 - u)) * hZ

/-- the equation at the origin -/
lemma gh_zero_eq : Rf p r 0 = 1 + Ys * (Lf p r 1 + Rf p r 1) := by
  have hZ : (1 + X ^ 2 : ℚ⟦X⟧) * (1 + X ^ 2)⁻¹ = 1 := one_add_sq_inv
  have hD := Dn_mul p r
  have e : (X ^ 2 : ℚ⟦X⟧) ^ (p + r + 2) = X ^ 2 * X ^ 2 * (X ^ 2) ^ p * (X ^ 2) ^ r := by ring
  rw [e] at hD
  have h := ring_key0 (X ^ 2 : ℚ⟦X⟧) ((X ^ 2) ^ p) ((X ^ 2) ^ r) (1 + X ^ 2)⁻¹ (Dn p r) hZ hD
  have hY : Ys * X = X ^ 2 * (1 + X ^ 2)⁻¹ := by unfold Ys; ring
  unfold Rf Lf alp bet
  have e2 : r + 1 - 1 = r := by omega
  have e3 : p + 1 - 1 = p := by omega
  rw [Nat.sub_zero, e2, e3]
  simp only [pow_zero, mul_one, pow_one]
  linear_combination h - ((1 + X ^ 2) * (1 - (X ^ 2) ^ (r + 1)) * Dn p r * (1 - (X ^ 2) ^ p) +
    (1 + X ^ 2) * (1 - (X ^ 2) ^ (p + 1)) * Dn p r * (1 - (X ^ 2) ^ r)) * hY

lemma gh_pos (k : ℕ) : gh p r (k : ℤ) = Rf p r k := by simp [gh]

lemma gh_neg (k : ℕ) : gh p r (-(k : ℤ)) = Lf p r k := by
  by_cases hk : k = 0
  · subst hk; simp [gh, Rf_zero, Lf_zero]
  · have : ¬ (0 : ℤ) ≤ -(k : ℤ) := by omega
    simp [gh, this]
    intro h; exact absurd h hk

lemma gh_sys (K : ℤ) :
    gh p r K = (if K = 0 then 1 else 0) +
      Ys * ((if K - 1 ∈ Finset.Ico (-(p : ℤ)) r then gh p r (K - 1) else 0) +
        (if K ∈ Finset.Ico (-(p : ℤ)) r then gh p r (K + 1) else 0)) := by
  simp only [Finset.mem_Ico]
  rcases lt_trichotomy K 0 with hK | hK | hK
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, K = -((k : ℤ) + 1) := ⟨(-K - 1).toNat, by omega⟩
    have e0 : (-((k : ℤ) + 1) : ℤ) = -((k + 1 : ℕ) : ℤ) := by push_cast; ring
    have e1 : (-((k : ℤ) + 1) - 1 : ℤ) = -((k + 2 : ℕ) : ℤ) := by push_cast; ring
    have e2 : (-((k : ℤ) + 1) + 1 : ℤ) = -((k : ℕ) : ℤ) := by ring
    rw [e1, e2, e0, gh_neg, gh_neg, gh_neg]
    have hne : ¬ (-((k + 1 : ℕ) : ℤ)) = 0 := by omega
    rw [if_neg hne, zero_add]
    by_cases hkp : k + 1 ≤ p
    · rw [if_pos (show -(p : ℤ) ≤ -((k + 1 : ℕ) : ℤ) ∧ -((k + 1 : ℕ) : ℤ) < r by omega)]
      by_cases hk2 : k + 2 ≤ p
      · rw [if_pos (show -(p : ℤ) ≤ -((k + 2 : ℕ) : ℤ) ∧ -((k + 2 : ℕ) : ℤ) < r by omega)]
        rw [add_comm (Lf p r (k + 2))]
        exact Lf_rec p r k hkp
      · rw [if_neg (show ¬ (-(p : ℤ) ≤ -((k + 2 : ℕ) : ℤ) ∧ -((k + 2 : ℕ) : ℤ) < r) by omega), zero_add]
        have := Lf_rec p r k hkp
        rwa [Lf_of_le p r (k + 2) (by omega), add_zero] at this
    · rw [if_neg (show ¬ (-(p : ℤ) ≤ -((k + 1 : ℕ) : ℤ) ∧ -((k + 1 : ℕ) : ℤ) < r) by omega),
        if_neg (show ¬ (-(p : ℤ) ≤ -((k + 2 : ℕ) : ℤ) ∧ -((k + 2 : ℕ) : ℤ) < r) by omega)]
      rw [Lf_of_le p r (k + 1) (by omega)]
      simp
  · subst hK
    have e1 : ((0 : ℤ) - 1) = -((1 : ℕ) : ℤ) := by norm_num
    have e2 : ((0 : ℤ) + 1) = ((1 : ℕ) : ℤ) := by norm_num
    have e3 : gh p r 0 = Rf p r 0 := by simpa using gh_pos p r 0
    rw [e1, e2, e3, gh_neg, gh_pos, if_pos rfl]
    have hz := gh_zero_eq p r
    by_cases hp : 1 ≤ p <;> by_cases hr : 1 ≤ r
    · rw [if_pos (show -(p : ℤ) ≤ -((1 : ℕ) : ℤ) ∧ -((1 : ℕ) : ℤ) < r by omega),
        if_pos (show -(p : ℤ) ≤ 0 ∧ (0 : ℤ) < r by omega)]
      exact hz
    · rw [if_pos (show -(p : ℤ) ≤ -((1 : ℕ) : ℤ) ∧ -((1 : ℕ) : ℤ) < r by omega),
        if_neg (show ¬ (-(p : ℤ) ≤ 0 ∧ (0 : ℤ) < r) by omega)]
      rw [Rf_of_le p r 1 (by omega), add_zero] at hz
      simpa using hz
    · rw [if_neg (show ¬ (-(p : ℤ) ≤ -((1 : ℕ) : ℤ) ∧ -((1 : ℕ) : ℤ) < r) by omega),
        if_pos (show -(p : ℤ) ≤ 0 ∧ (0 : ℤ) < r by omega)]
      rw [Lf_of_le p r 1 (by omega), zero_add] at hz
      simpa using hz
    · rw [if_neg (show ¬ (-(p : ℤ) ≤ -((1 : ℕ) : ℤ) ∧ -((1 : ℕ) : ℤ) < r) by omega),
        if_neg (show ¬ (-(p : ℤ) ≤ 0 ∧ (0 : ℤ) < r) by omega)]
      rw [Lf_of_le p r 1 (by omega), Rf_of_le p r 1 (by omega), add_zero] at hz
      simpa using hz
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, K = (k : ℤ) + 1 := ⟨(K - 1).toNat, by omega⟩
    have e0 : ((k : ℤ) + 1 : ℤ) = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    have e1 : ((k : ℤ) + 1 - 1 : ℤ) = ((k : ℕ) : ℤ) := by ring
    have e2 : ((k : ℤ) + 1 + 1 : ℤ) = ((k + 2 : ℕ) : ℤ) := by push_cast; ring
    rw [e1, e2, e0, gh_pos, gh_pos, gh_pos]
    have hne : ¬ (((k + 1 : ℕ) : ℤ)) = 0 := by omega
    rw [if_neg hne, zero_add]
    by_cases hkr : k + 1 ≤ r
    · rw [if_pos (show -(p : ℤ) ≤ (k : ℤ) ∧ (k : ℤ) < r by omega)]
      by_cases hk2 : k + 2 ≤ r
      · rw [if_pos (show -(p : ℤ) ≤ ((k + 1 : ℕ) : ℤ) ∧ ((k + 1 : ℕ) : ℤ) < r by omega)]
        exact Rf_rec p r k hkr
      · rw [if_neg (show ¬ (-(p : ℤ) ≤ ((k + 1 : ℕ) : ℤ) ∧ ((k + 1 : ℕ) : ℤ) < r) by omega), add_zero]
        have := Rf_rec p r k hkr
        rwa [Rf_of_le p r (k + 2) (by omega), add_zero] at this
    · rw [if_neg (show ¬ (-(p : ℤ) ≤ (k : ℤ) ∧ (k : ℤ) < r) by omega),
        if_neg (show ¬ (-(p : ℤ) ≤ ((k + 1 : ℕ) : ℤ) ∧ ((k + 1 : ℕ) : ℤ) < r) by omega)]
      rw [Rf_of_le p r (k + 1) (by omega)]
      simp

end Strip

theorem strip_zero (p r : ℕ) : sg (Vs (Finset.Ico (-(p : ℤ)) r) 0) = gg p r := by
  have := congrFun (sys_unique (Finset.Ico (-(p : ℤ)) r) (fun K => sg (Vs (Finset.Ico (-(p : ℤ)) r) K))
    (gh p r) (Ws_rec _) (gh_sys p r)) 0
  rw [this]
  simpa using Rf_zero p r

/-- no edge at the origin: only the empty path -/
theorem triv_zero (I : Finset ℤ) (h0 : (0 : ℤ) ∉ I) (h1 : (-1 : ℤ) ∉ I) : sg (Vs I 0) = 1 := by
  have := congrFun (sys_unique I (fun K => sg (Vs I K)) (fun K => if K = 0 then 1 else 0) (Ws_rec _)
    (fun K => by
      have c1 : (if K - 1 ∈ I then (if K - 1 = 0 then (1 : ℚ⟦X⟧) else 0) else 0) = 0 := by
        by_cases a : K - 1 ∈ I
        · have : K - 1 ≠ 0 := fun h => h0 (h ▸ a)
          simp [a, this]
        · simp [a]
      have c2 : (if K ∈ I then (if K + 1 = 0 then (1 : ℚ⟦X⟧) else 0) else 0) = 0 := by
        by_cases a : K ∈ I
        · have : K + 1 ≠ 0 := by
            intro h
            have hK : K = -1 := by omega
            exact h1 (hK ▸ a)
          simp [a, this]
        · simp [a]
      show (if K = 0 then (1 : ℚ⟦X⟧) else 0) = _
      rw [c1, c2]
      simp)) 0
  simpa using this

end

end LL

#print axioms LL.strip_zero
#print axioms LL.triv_zero
