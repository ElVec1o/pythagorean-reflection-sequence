import HTLL1
import HKSLMulti
import Mathlib.Algebra.CharP.Two
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# LP2: the parity of the cogrowth of a symmetric multiset

`G` any group, `S` a finite multiset with `S⁻¹ = S`, `a(n)` the number of words of length `n` over `S` equal to 1.  Then

* `a(2m) ≡ |S| ^ m (mod 2)`, `a(2m+1) ≡ (multiplicity of 1 in S) * |S| ^ m (mod 2)`;
* `(1 - |S| z²) A(z) = 1 + (multiplicity of 1) z` in `𝔽₂[[z]]`: modulo 2 the cogrowth series is this rational function.

Proof: write a word of length `2m` as `u v'` with `v' = v⁻¹` letter by letter, so `a(2m)` counts the pairs `(u, v)` with
`u = v`; `(u, v) ↦ (v, u)` is an involution whose fixed points are the `|S| ^ m` pairs `(u, u)`.  With a middle letter `x` the
pairs `(u, u)` count when `x = 1`.  The set need not generate, and `G` is arbitrary.
-/

namespace LP2

open Finset

/-- Modulo 2 the sum of a symmetric matrix is its trace. -/
lemma sum_symm {κ : Type*} [Fintype κ] [DecidableEq κ] (f : κ → κ → ZMod 2) (h : ∀ i j, f i j = f j i) :
    ∑ i, ∑ j, f i j = ∑ i, f i i := by
  have h0 : ∑ p : κ × κ, (if p.1 = p.2 then 0 else f p.1 p.2) = 0 := by
    refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ (fun _ _ => mem_univ _) (fun _ _ => Prod.swap_swap _)
    · rintro ⟨i, j⟩ _
      by_cases hij : i = j
      · simp [hij]
      · simp only [Prod.swap, hij, Ne.symm hij, if_false]
        rw [h j i]; exact CharTwo.add_self_eq_zero _
    · rintro ⟨i, j⟩ _ hne heq
      have : i = j := (congrArg Prod.snd heq)
      simp [this] at hne
  rw [Fintype.sum_prod_type] at h0
  have h1 : ∀ i, ∑ j, f i j = ∑ j, (if i = j then 0 else f i j) + f i i := by
    intro i
    have : ∀ j, f i j = (if i = j then 0 else f i j) + (if i = j then f i j else 0) := by
      intro j; split_ifs <;> simp
    rw [sum_congr rfl fun j _ => this j, sum_add_distrib]
    simp
  rw [sum_congr rfl fun i _ => h1 i, sum_add_distrib]
  simpa using h0

section family

variable {G : Type*} [Group G] {ι : Type*}

/-- the element spelled by a word -/
def pr (v : ι → G) {n : ℕ} (w : Fin n → ι) : G := (List.ofFn fun i => v (w i)).prod

lemma pr_append (v : ι → G) {m n : ℕ} (a : Fin m → ι) (b : Fin n → ι) :
    pr v (Fin.append a b) = pr v a * pr v b := by
  have : (fun i => v (Fin.append a b i)) = Fin.append (fun i => v (a i)) (fun i => v (b i)) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  rw [pr, this, List.ofFn_fin_append, List.prod_append, pr, pr]

lemma pr_one (v : ι → G) (w : Fin 1 → ι) : pr v w = v (w 0) := by simp [pr]

/-- reverse the word and invert the letters -/
def flip (e : ι ≃ ι) (n : ℕ) : (Fin n → ι) ≃ (Fin n → ι) := Equiv.arrowCongr Fin.revPerm e

lemma pr_flip (v : ι → G) (e : ι ≃ ι) (he : ∀ i, v (e i) = (v i)⁻¹) {n : ℕ} (w : Fin n → ι) :
    pr v (flip e n w) = (pr v w)⁻¹ := by
  have : (List.ofFn fun i => v (flip e n w i)) = ((List.ofFn fun i => v (w i)).map (·⁻¹)).reverse := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.length_ofFn] at h1
      simp only [List.getElem_ofFn, List.getElem_reverse, List.getElem_map, List.length_map, List.length_ofFn]
      rw [← he]
      refine congrArg v ?_
      change e (w (Fin.rev ⟨i, h1⟩)) = e (w _)
      refine congrArg (fun j => e (w j)) (Fin.ext ?_)
      simp only [Fin.val_rev]
      omega
  rw [pr, this, ← List.prod_inv_reverse, pr]

variable [Fintype ι]

open scoped Classical in
/-- number of words of length `n` equal to 1, modulo 2 -/
noncomputable def ct (v : ι → G) (n : ℕ) : ZMod 2 := ∑ w : Fin n → ι, if pr v w = 1 then 1 else 0

variable (v : ι → G) (e : ι ≃ ι) (he : ∀ i, v (e i) = (v i)⁻¹)
include he

theorem ct_even (m : ℕ) : ct v (m + m) = (Fintype.card ι : ZMod 2) ^ m := by
  classical
  rw [ct, ← (Fin.appendEquiv m m).sum_comp, Fintype.sum_prod_type]
  have h1 : ∀ a : Fin m → ι, (∑ b : Fin m → ι, if pr v (Fin.appendEquiv m m (a, b)) = 1 then (1 : ZMod 2) else 0) =
      ∑ b : Fin m → ι, if pr v a = pr v b then 1 else 0 := by
    intro a
    rw [← (flip e m).sum_comp]
    refine sum_congr rfl fun b _ => if_congr ?_ rfl rfl
    change pr v (Fin.append a (flip e m b)) = 1 ↔ _
    rw [pr_append, pr_flip v e he, mul_inv_eq_one]
  rw [sum_congr rfl fun a _ => h1 a, sum_symm _ fun i j => if_congr eq_comm rfl rfl]
  simp

open scoped Classical in
theorem ct_odd (m : ℕ) :
    ct v (m + 1 + m) = (Fintype.card ι : ZMod 2) ^ m * ((univ.filter fun i => v i = 1).card : ZMod 2) := by
  rw [ct, ← (Fin.appendEquiv (m + 1) m).sum_comp, Fintype.sum_prod_type, ← (Fin.appendEquiv m 1).sum_comp,
    Fintype.sum_prod_type]
  let c : (Fin m → ι) → (Fin m → ι) → ZMod 2 := fun a b => ∑ i, if v i = (pr v a)⁻¹ * pr v b then 1 else 0
  have h1 : ∀ a : Fin m → ι, (∑ x : Fin 1 → ι, ∑ b : Fin m → ι,
      if pr v (Fin.appendEquiv (m + 1) m (Fin.appendEquiv m 1 (a, x), b)) = 1 then (1 : ZMod 2) else 0) =
      ∑ b, c a b := by
    intro a
    rw [sum_comm, ← (flip e m).sum_comp]
    refine sum_congr rfl fun b _ => ?_
    rw [← (Equiv.funUnique (Fin 1) ι).symm.sum_comp]
    refine sum_congr rfl fun i _ => if_congr ?_ rfl rfl
    change pr v (Fin.append (Fin.append a _) (flip e m b)) = 1 ↔ _
    rw [pr_append, pr_append, pr_flip v e he, pr_one, mul_inv_eq_one, ← eq_inv_mul_iff_mul_eq]
    rfl
  have h2 : ∀ a b, c a b = c b a := by
    intro a b
    change (∑ i, _) = ∑ i, _
    rw [← e.sum_comp]
    refine sum_congr rfl fun i _ => if_congr ?_ rfl rfl
    rw [he, inv_eq_iff_eq_inv, mul_inv_rev, inv_inv]
  rw [sum_congr rfl fun a _ => h1 a, sum_symm c h2]
  simp [c]

end family

/-! ### multisets and sets -/

section count

variable {G : Type*} [Group G] [DecidableEq G]

lemma card_eq_ct {ι : Type*} [Fintype ι] (v : ι → G) (n : ℕ)
    [Fintype {w : Fin n → ι // (List.ofFn fun i => v (w i)).prod = 1}] :
    (Fintype.card {w : Fin n → ι // (List.ofFn fun i => v (w i)).prod = 1} : ZMod 2) = ct v n := by
  classical
  rw [Fintype.card_subtype, card_filter, ct]
  push_cast
  refine sum_congr rfl fun w _ => ?_
  by_cases h : pr v w = 1
  · exact (if_pos h).trans (if_pos h).symm
  · exact (if_neg h).trans (if_neg h).symm

/-- inversion of the letters of a symmetric multiset -/
def invM (S : Multiset G) (h : ∀ x, S.count x = S.count x⁻¹) : S ≃ S :=
  Equiv.sigmaCongr (Equiv.inv G) fun x => finCongr (h x)

lemma count_inv {S : Multiset G} (hS : S.map (·⁻¹) = S) (x : G) : S.count x = S.count x⁻¹ := by
  conv_rhs => rw [← hS]
  exact (Multiset.count_map_eq_count' _ S inv_injective x).symm

lemma card_ones (S : Multiset G) [DecidablePred fun i : S => (i.1 : G) = 1] :
    (univ.filter fun i : S => (i.1 : G) = 1).card = S.count 1 := by
  have h : S.count 1 = ((univ : Finset S).val.map fun i : S => (i.1 : G)).count 1 := by
    rw [Multiset.map_univ_coe]
  rw [h, Multiset.count_map, card_def, filter_val]
  congr 1
  exact Multiset.filter_congr fun i _ => eq_comm

variable (S : Multiset G) (hS : S.map (·⁻¹) = S)
include hS

/-- **Parity, even length**: `a(2m) ≡ |S| ^ m`. -/
theorem cogrowthM_even (m : ℕ) : HS.cogrowthM S (2 * m) ≡ S.card ^ m [MOD 2] := by
  rw [← ZMod.natCast_eq_natCast_iff, two_mul, HS.cogrowthM, card_eq_ct (fun i : S => (i.1 : G)),
    ct_even _ (invM S (count_inv hS)) fun _ => rfl, Multiset.card_coe]
  push_cast; rfl

/-- **Parity, odd length**: `a(2m+1) ≡ |S| ^ m · (multiplicity of 1)`. -/
theorem cogrowthM_odd (m : ℕ) : HS.cogrowthM S (2 * m + 1) ≡ S.card ^ m * S.count 1 [MOD 2] := by
  classical
  rw [← ZMod.natCast_eq_natCast_iff, show 2 * m + 1 = m + 1 + m by ring, HS.cogrowthM,
    card_eq_ct (fun i : S => (i.1 : G)), ct_odd _ (invM S (count_inv hS)) fun _ => rfl, Multiset.card_coe, card_ones]
  push_cast; rfl

/-- **The cogrowth series modulo 2 is rational**: `(1 - |S| z²) A = 1 + (multiplicity of 1) z`. -/
theorem series_mod_two :
    (1 - PowerSeries.C (S.card : ZMod 2) * PowerSeries.X ^ 2) * PowerSeries.mk (fun n => (HS.cogrowthM S n : ZMod 2)) =
      1 + PowerSeries.C (S.count 1 : ZMod 2) * PowerSeries.X := by
  have h0 : ∀ m, (HS.cogrowthM S (2 * m) : ZMod 2) = (S.card : ZMod 2) ^ m := fun m => by
    have := (ZMod.natCast_eq_natCast_iff _ _ 2).2 (cogrowthM_even S hS m); push_cast at this; exact this
  have h1 : ∀ m, (HS.cogrowthM S (2 * m + 1) : ZMod 2) = (S.card : ZMod 2) ^ m * S.count 1 := fun m => by
    have := (ZMod.natCast_eq_natCast_iff _ _ 2).2 (cogrowthM_odd S hS m); push_cast at this; exact this
  ext n
  rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', map_add,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_one, PowerSeries.coeff_X, PowerSeries.coeff_mk]
  rcases n with _ | _ | n
  · simpa using h0 0
  · simpa using h1 0
  · simp only [Nat.le_add_left, if_true, PowerSeries.coeff_mk]
    rw [if_neg (by omega), if_neg (by omega)]
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, h0, show 2 * (k + 1) - 2 = 2 * k by omega, h0]; ring
    · rw [show 2 * k + 1 + 1 + 1 = 2 * (k + 1) + 1 by ring, h1, show 2 * (k + 1) + 1 - 2 = 2 * k + 1 by omega, h1]; ring

end count

lemma card_none {κ : Type*} [Fintype κ] (P : κ → Prop) (d : DecidablePred P) (h : ∀ i, ¬ P i) :
    (@Finset.filter κ P d univ).card = 0 := by simp [h]

/-- The same for a finite symmetric set, in terms of `LL.cogrowth`. -/
theorem cogrowth_even {G : Type*} [Group G] [DecidableEq G] (S : Finset G) (hS : ∀ x ∈ S, x⁻¹ ∈ S) (m : ℕ) :
    LL.cogrowth S (2 * m) ≡ S.card ^ m [MOD 2] := by
  let e : S ≃ S := ⟨fun x => ⟨x.1⁻¹, hS _ x.2⟩, fun x => ⟨x.1⁻¹, hS _ x.2⟩, fun x => by simp, fun x => by simp⟩
  rw [← ZMod.natCast_eq_natCast_iff, two_mul, LL.cogrowth, card_eq_ct (fun i : S => (i : G)), ct_even _ e fun _ => rfl,
    Fintype.card_coe]
  push_cast; rfl

theorem cogrowth_odd {G : Type*} [Group G] [DecidableEq G] (S : Finset G) (hS : ∀ x ∈ S, x⁻¹ ∈ S) (h1 : (1 : G) ∉ S)
    (m : ℕ) : Even (LL.cogrowth S (2 * m + 1)) := by
  classical
  let e : S ≃ S := ⟨fun x => ⟨x.1⁻¹, hS _ x.2⟩, fun x => ⟨x.1⁻¹, hS _ x.2⟩, fun x => by simp, fun x => by simp⟩
  rw [← ZMod.natCast_eq_zero_iff_even, show 2 * m + 1 = m + 1 + m by ring, LL.cogrowth,
    card_eq_ct (fun i : S => (i : G)), ct_odd _ e fun _ => rfl]
  refine mul_eq_zero_of_right _ ((congrArg (Nat.cast : ℕ → ZMod 2)
    (card_none _ _ ?_)).trans Nat.cast_zero)
  exact fun i hi => h1 ((show (i : G) = 1 from hi) ▸ i.2)

end LP2

#print axioms LP2.cogrowthM_even
#print axioms LP2.cogrowthM_odd
#print axioms LP2.series_mod_two
#print axioms LP2.cogrowth_even
#print axioms LP2.cogrowth_odd
