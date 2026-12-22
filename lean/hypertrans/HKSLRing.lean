import HKSLCount
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Adding letters without changing the count modulo a power of 2

In `ℤ[L]` the number of words of length `n` over a family `s` with product 1 is `tr ((el s) ^ n)`, `tr` the coefficient of 1.
`cogrowth_copies`: `M` copies of other letters change nothing modulo `M`. `cogrowth_cosets`: neither does, modulo `|K| ^ 2`,
the union of free double cosets of a finite group `K` that is normalised by the letters of `s`; this replaces the group
action on words of the hand proof.
-/

namespace HS

open Finset HK

noncomputable section

set_option linter.unusedSectionVars false

variable {L : Type*} [Group L] [DecidableEq L]

local notation "𝓡" => MonoidAlgebra ℤ L

/-- The coefficient of 1. -/
def tr : MonoidAlgebra ℤ L →+ ℤ where
  toFun f := f 1
  map_zero' := rfl
  map_add' _ _ := rfl

/-- A group element in the group ring. -/
def sg (g : L) : 𝓡 := MonoidAlgebra.single g 1

lemma sg_mul (g h : L) : sg g * sg h = sg (g * h) := by
  rw [sg, sg, MonoidAlgebra.single_mul_single, mul_one]; rfl
lemma sg_one : (sg 1 : 𝓡) = 1 := rfl
lemma tr_sg (g : L) : tr (sg g) = if g = 1 then 1 else 0 := by
  change (Finsupp.single g (1 : ℤ)) 1 = _
  rw [Finsupp.single_apply]

lemma sg_induction {P : 𝓡 → Prop} (f : 𝓡) (h0 : P 0) (h1 : ∀ g, P (sg g)) (ha : ∀ a b, P a → P b → P (a + b))
    (hn : ∀ a, P a → P (-a)) : P f := by
  induction f using MonoidAlgebra.induction_on with
  | hM g => exact h1 g
  | hadd a b ha' hb' => exact ha a b ha' hb'
  | hsmul r a h =>
    have h2 : ∀ n : ℕ, P (n • a) := by
      intro n
      induction n with
      | zero => rw [zero_smul]; exact h0
      | succ n ih => rw [succ_nsmul]; exact ha _ _ ih h
    have h3 : ∀ n : ℕ, P ((n : ℤ) • a) := fun n => by convert h2 n using 1
    rcases Int.eq_nat_or_neg r with ⟨n, rfl | rfl⟩
    · exact h3 n
    · convert hn _ (h3 n) using 1; ext m; exact neg_mul (n : ℤ) (a m)

lemma tr_comm (a b : 𝓡) : tr (a * b) = tr (b * a) := by
  refine sg_induction (P := fun a => tr (a * b) = tr (b * a)) a (by simp) (fun g => ?_)
    (fun a a' h h' => by beta_reduce at *; rw [add_mul, mul_add, map_add, map_add, h, h']) (fun a h => by
      beta_reduce at *; rw [neg_mul, mul_neg, map_neg, map_neg, h])
  refine sg_induction (P := fun b => tr (sg g * b) = tr (b * sg g)) b (by simp) (fun h => ?_)
    (fun a a' h h' => by beta_reduce at *; rw [add_mul, mul_add, map_add, map_add, h, h']) (fun a h => by
      beta_reduce at *; rw [neg_mul, mul_neg, map_neg, map_neg, h])
  beta_reduce; rw [sg_mul, sg_mul, tr_sg, tr_sg]
  exact if_congr mul_eq_one_comm rfl rfl

/-- The sum of a family. -/
def el {ι : Type*} [Fintype ι] (s : ι → L) : 𝓡 := ∑ i, sg (s i)

lemma el_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → L) (n : ℕ) :
    el s ^ n = ∑ w ∈ words ι n, sg (w.map s).prod := by
  induction n with
  | zero => rw [pow_zero, words, sum_singleton]; exact sg_one.symm
  | succ n ih =>
    rw [pow_succ', ih, sum_words_succ, el, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [sg_mul, List.map_cons, List.prod_cons]

theorem wc_eq_tr {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → L) (n : ℕ) : (wc s n : ℤ) = tr (el s ^ n) := by
  rw [el_pow, map_sum, wc, card_filter]
  push_cast
  exact sum_congr rfl fun w _ => (tr_sg _).symm

lemma modEq_of_tr {a b : ℕ} {M : ℕ} {z : ℤ} (h : (a : ℤ) = b + M * z) : a ≡ b [MOD M] :=
  ((Nat.modEq_iff_dvd).2 ⟨z, by rw [h]; ring⟩ : b ≡ a [MOD M]).symm

/-- Adding `M` copies of other letters. -/
theorem wc_copies {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (s : ι → L) (t : κ → L)
    (M n : ℕ) : wc (Sum.elim s fun x : κ × Fin M => t x.1) n ≡ wc s n [MOD M] := by
  have h1 : el (Sum.elim s fun x : κ × Fin M => t x.1) = el s + M • el t := by
    rw [el, Fintype.sum_sum_type]
    congr 1
    refine (Fintype.sum_prod_type _).trans ?_
    simp only [Sum.elim_inr, sum_const, card_univ, Fintype.card_fin, el, smul_sum]
  have h2 : ∀ n, ∃ R, el (Sum.elim s fun x : κ × Fin M => t x.1) ^ n = el s ^ n + M • R := by
    intro n
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨R, hR⟩ := ih
      refine ⟨el s * R + el t * (el s ^ n + M • R), ?_⟩
      rw [pow_succ', hR, h1, pow_succ']
      simp only [add_mul, mul_add, smul_add, smul_mul_assoc, mul_smul_comm]
      abel
  obtain ⟨R, hR⟩ := h2 n
  refine modEq_of_tr (z := tr R) ?_
  rw [wc_eq_tr, hR, map_add, ← wc_eq_tr, map_nsmul, nsmul_eq_mul]

/-! ### Double cosets -/

section cosets
variable {K : Type*} [Group K] [Fintype K] [DecidableEq K] (κ : K →* L)

/-- `∑ k`. -/
def ks : 𝓡 := ∑ k, sg (κ k)

lemma ks_sq : ks κ * ks κ = Fintype.card K • ks κ := by
  rw [ks, sum_mul]
  have : ∀ k ∈ (univ : Finset K), sg (κ k) * ∑ k, sg (κ k) = ∑ k, sg (κ k) := by
    intro k _
    rw [mul_sum]
    simp only [sg_mul, ← map_mul]
    exact Fintype.sum_equiv (Equiv.mulLeft k) _ _ fun _ => rfl
  rw [sum_congr rfl this, sum_const, card_univ]

lemma ks_conj {g : L} (e : K ≃ K) (h : ∀ k, g * κ k = κ (e k) * g) : sg g * ks κ = ks κ * sg g := by
  rw [ks, mul_sum, sum_mul]
  simp only [sg_mul, h]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

/-- `x` meets `K` freely. -/
def Free (x : L) : Prop := ∀ k l, x * κ k = κ l * x → k = 1

lemma Free.inv {x : L} (h : Free κ x) (hκ : Function.Injective κ) : Free κ x⁻¹ := by
  intro k l e
  have h1 : x * κ l = κ k * x := by
    calc x * κ l = x * (κ l * x⁻¹) * x := by group
      _ = x * (x⁻¹ * κ k) * x := by rw [e]
      _ = _ := by group
  have h2 := h _ _ h1
  rw [h2, map_one, mul_one] at h1
  have h3 : κ k = 1 := by
    have := mul_inv_eq_one.2 h1
    rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul, inv_eq_one] at this
    exact this
  exact hκ (by rw [h3, map_one])

lemma Free.mul {x : L} (h : Free κ x) (a b : K) : Free κ (κ a * x * κ b) := by
  intro k l e
  have h1 : x * κ (b * k * b⁻¹) = κ (a⁻¹ * l * a) * x := by
    simp only [map_mul, map_inv]
    calc x * (κ b * κ k * (κ b)⁻¹) = (κ a)⁻¹ * (κ a * x * κ b * κ k) * (κ b)⁻¹ := by group
      _ = (κ a)⁻¹ * (κ l * (κ a * x * κ b)) * (κ b)⁻¹ := by rw [e]
      _ = _ := by group
  have h2 := h _ _ h1
  have : b * k = b := mul_inv_eq_one.1 h2
  simpa using this

/-- The relation "in the same double coset". -/
def dc : Setoid L where
  r x y := ∃ k l, y = κ k * x * κ l
  iseqv := by
    refine ⟨fun x => ⟨1, 1, by simp⟩, ?_, ?_⟩
    · rintro x _ ⟨k, l, rfl⟩
      exact ⟨k⁻¹, l⁻¹, by simp only [map_inv]; group⟩
    · rintro x _ _ ⟨k, l, rfl⟩ ⟨k', l', rfl⟩
      exact ⟨k' * k, l * l', by simp only [map_mul]; group⟩

/-- A representative. -/
def rep (x : L) : L := (Quotient.mk (dc κ) x).out

lemma rep_rel (x : L) : ∃ k l, x = κ k * rep κ x * κ l := Quotient.mk_out (s := dc κ) x
lemma rep_eq {x y : L} (h : ∃ k l, y = κ k * x * κ l) : rep κ x = rep κ y :=
  congrArg Quotient.out (Quotient.sound (s := dc κ) h)
lemma rep_rep (x : L) : rep κ (rep κ x) = rep κ x := rep_eq κ (rep_rel κ x)

/-- The union of the double cosets of the elements of `X₀`. -/
def XX (X₀ : Finset L) : Finset L := ((univ : Finset K) ×ˢ X₀.image (rep κ) ×ˢ (univ : Finset K)).image
  fun t => κ t.1 * t.2.1 * κ t.2.2

variable {κ}

lemma mem_XX {X₀ : Finset L} {g : L} : g ∈ XX κ X₀ ↔ ∃ x ∈ X₀, ∃ k l, g = κ k * x * κ l := by
  rw [XX, mem_image]
  constructor
  · rintro ⟨⟨k, y, l⟩, h, rfl⟩
    simp only [mem_product, mem_univ, true_and, and_true, mem_image] at h
    obtain ⟨x, hx, rfl⟩ := h
    obtain ⟨a, b, h⟩ := rep_rel κ x
    refine ⟨x, hx, k * a⁻¹, b⁻¹ * l, ?_⟩
    simp only
    conv_rhs => rw [h]
    simp only [map_mul, map_inv]; group
  · rintro ⟨x, hx, k, l, rfl⟩
    obtain ⟨a, b, h⟩ := rep_rel κ x
    refine ⟨(k * a, rep κ x, b * l), ?_, ?_⟩
    · simp only [mem_product, mem_univ, true_and, and_true]; exact mem_image_of_mem _ hx
    · simp only
      conv_rhs => rw [h]
      simp only [map_mul]; group

lemma sum_XX {X₀ : Finset L} (hκ : Function.Injective κ) (hf : ∀ x ∈ X₀, Free κ x) :
    ∑ g ∈ XX κ X₀, sg g = ks κ * (∑ y ∈ X₀.image (rep κ), sg y) * ks κ := by
  have hy : ∀ y ∈ X₀.image (rep κ), Free κ y ∧ rep κ y = y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    refine ⟨?_, rep_rep κ x⟩
    obtain ⟨a, b, h⟩ := rep_rel κ x
    have : rep κ x = κ a⁻¹ * x * κ b⁻¹ := by
      conv_rhs => rw [h]
      simp only [map_inv]; group
    rw [this]; exact (hf x hx).mul κ _ _
  rw [XX, sum_image, sum_product]
  · simp only [sum_product, ks, sum_mul, mul_sum, sg_mul]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_comm
  · rintro ⟨k, y, l⟩ h ⟨k', y', l'⟩ h' e
    simp only [coe_product, Set.mem_prod, mem_coe, mem_univ, true_and, and_true] at h h'
    simp only at e
    have e1 : y = y' := by
      rw [← (hy y h).2, ← (hy y' h').2]
      refine rep_eq κ ⟨k'⁻¹ * k, l * l'⁻¹, ?_⟩
      simp only [map_mul, map_inv]
      calc y' = (κ k')⁻¹ * (κ k' * y' * κ l') * (κ l')⁻¹ := by group
        _ = (κ k')⁻¹ * (κ k * y * κ l) * (κ l')⁻¹ := by rw [e]
        _ = _ := by group
    subst e1
    have e2 : y * κ (l * l'⁻¹) = κ (k⁻¹ * k') * y := by
      simp only [map_mul, map_inv]
      calc y * (κ l * (κ l')⁻¹) = (κ k)⁻¹ * (κ k * y * κ l) * (κ l')⁻¹ := by group
        _ = (κ k)⁻¹ * (κ k' * y * κ l') * (κ l')⁻¹ := by rw [e]
        _ = _ := by group
    have e3 := (hy y h).1 _ _ e2
    have e4 : l = l' := mul_inv_eq_one.1 e3
    rw [e3, map_one, mul_one] at e2
    have e5 : κ (k⁻¹ * k') = 1 := by
      have := congrArg (· * y⁻¹) e2
      simpa using this.symm
    have e6 : k⁻¹ * k' = 1 := hκ (by rw [e5, map_one])
    have e7 : k = k' := inv_mul_eq_one.1 e6
    rw [e4, e7]

/-- Adding a union of free double cosets that misses a subgroup containing the letters and normalises. -/
theorem wc_cosets {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → L) (hκ : Function.Injective κ)
    (hs : ∀ i, ∃ e : K ≃ K, ∀ k, s i * κ k = κ (e k) * s i) (Z : Subgroup L) (hZ : ∀ i, s i ∈ Z)
    {X₀ : Finset L} (hf : ∀ x ∈ X₀, Free κ x) (hX : ∀ x ∈ XX κ X₀, x ∉ Z) (n : ℕ) :
    wc (Sum.elim s fun x : XX κ X₀ => (x : L)) n ≡ wc s n [MOD Fintype.card K ^ 2] := by
  set A := el s with hA
  set Y : 𝓡 := ∑ y ∈ X₀.image (rep κ), sg y
  set N := Fintype.card K
  set c := ks κ with hc
  set X : 𝓡 := ∑ g ∈ XX κ X₀, sg g with hXdef
  have h1 : el (Sum.elim s fun x : XX κ X₀ => (x : L)) = A + X := by
    rw [el, Fintype.sum_sum_type]
    congr 1
    exact sum_coe_sort (XX κ X₀) fun g => sg g
  have h2 : X = c * Y * c := sum_XX hκ hf
  have hAc : A * c = c * A := by
    rw [hA, el, sum_mul, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    obtain ⟨e, he⟩ := hs i
    exact ks_conj κ e he
  have hcc : c * c = N • c := ks_sq κ
  -- elements supported off `Z`
  let W : AddSubgroup 𝓡 := AddSubgroup.closure {f | ∃ g, g ∉ Z ∧ f = sg g}
  have hW1 : ∀ f ∈ W, A * f ∈ W := by
    intro f hf
    induction hf using AddSubgroup.closure_induction with
    | mem f hf =>
      obtain ⟨g, hg, rfl⟩ := hf
      rw [hA, el, sum_mul]
      refine sum_mem fun i _ => AddSubgroup.subset_closure ⟨s i * g, fun h => hg ?_, sg_mul _ _⟩
      exact (Z.mul_mem_cancel_left (hZ i)).1 h
    | zero => rw [mul_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
    | neg a _ ha => rw [mul_neg]; exact neg_mem ha
  have hW2 : ∀ n, X * A ^ n ∈ W := by
    intro n
    rw [hA, el_pow, hXdef, sum_mul]
    refine sum_mem fun g hg => ?_
    rw [mul_sum]
    refine sum_mem fun w _ => AddSubgroup.subset_closure ⟨g * (w.map s).prod, fun h => hX g hg ?_, sg_mul _ _⟩
    refine (Z.mul_mem_cancel_right (list_prod_mem fun x hx => ?_)).1 h
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
    exact hZ i
  have hW3 : ∀ f ∈ W, tr f = 0 := by
    intro f hf
    induction hf using AddSubgroup.closure_induction with
    | mem f hf =>
      obtain ⟨g, hg, rfl⟩ := hf
      rw [tr_sg, if_neg]; rintro rfl; exact hg (one_mem _)
    | zero => exact map_zero _
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | neg a _ ha => rw [map_neg, ha, neg_zero]
  have hAn : ∀ n, c * A ^ n = A ^ n * c := fun n => ((show Commute A c from hAc).pow_left n).symm.eq
  have h3 : ∀ n, ∃ z r, (A + X) ^ n = A ^ n + c * z * c + N • (c * r * c) ∧ c * z * c ∈ W := by
    intro n
    induction n with
    | zero => exact ⟨0, 0, by simp, by simp [zero_mem]⟩
    | succ n ih =>
      obtain ⟨z, r, h4, h5⟩ := ih
      have e1 : ∀ v, A * (c * v * c) = c * (A * v) * c := fun v => by
        rw [← mul_assoc, ← mul_assoc, hAc]; simp only [mul_assoc]
      have e2 : X * A ^ n = c * (Y * A ^ n) * c := by
        rw [h2, mul_assoc, hAn]; simp only [mul_assoc]
      have e3 : ∀ v, X * (c * v * c) = N • (c * (Y * c * v) * c) := fun v => by
        calc X * (c * v * c) = c * Y * (c * c) * v * c := by rw [h2]; simp only [mul_assoc]
          _ = _ := by rw [hcc]; simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
      refine ⟨A * z + Y * A ^ n, A * r + Y * c * z + N • (Y * c * r), ?_, ?_⟩
      · rw [pow_succ', h4, pow_succ', add_mul, mul_add, mul_add, mul_add, mul_add, e2, e1, e3, mul_smul_comm, e1,
          mul_smul_comm, e3]
        simp only [mul_add, add_mul, smul_add, mul_smul_comm, smul_mul_assoc]
        abel
      · rw [mul_add, add_mul, ← e1, ← e2]
        exact add_mem (hW1 _ h5) (hW2 n)
  obtain ⟨z, r, h4, h5⟩ := h3 n
  refine modEq_of_tr (z := tr (r * c)) ?_
  have h6 : tr (c * r * c) = N * tr (r * c) := by
    rw [mul_assoc, tr_comm, mul_assoc, hcc, mul_smul_comm, map_nsmul, nsmul_eq_mul]
  rw [wc_eq_tr, h1, h4, map_add, map_add, hW3 _ h5, ← wc_eq_tr, map_nsmul, h6, nsmul_eq_mul]
  push_cast; ring
end cosets

end

end HS

#print axioms HS.wc_copies
#print axioms HS.wc_cosets
