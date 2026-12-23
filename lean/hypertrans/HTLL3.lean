import HTLL1
import HTLL2

/-!
# HTLL3: the number of words of length `n` with product `(η, K)` in `F ≀ ℤ`

`cnt n h = m^n · PS n h.pos (E ↦ [supp h.lamp ⊆ E] ρ^|E|)`, `m = |F|`, `ρ = 1/m`  (valid for every group element `h`,
not only `h = 1`; the general target is what makes the induction on `n` go through).
-/

namespace LL

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {F : Type*} [Group F] [Fintype F] [DecidableEq F] [DecidableEq (Wr F)]

open scoped Classical

lemma prod_snoc (n : ℕ) (w : Fin n → Bool × F) (x : Bool × F) :
    (List.ofFn fun i => gen ((Fin.snoc w x : Fin (n + 1) → Bool × F) i)).prod =
      (List.ofFn fun i => gen (w i)).prod * gen x := by
  rw [List.ofFn_succ']
  simp [List.prod_concat]

lemma cnt_succ (n : ℕ) (h : Wr F) : cnt (n + 1) h = ∑ x : Bool × F, cnt n (h * (gen x)⁻¹) := by
  unfold cnt
  simp only [Finset.card_filter]
  rw [sum_snoc]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun w _ => ?_
  rw [prod_snoc]
  simp [eq_mul_inv_iff_mul_eq]

lemma cnt_zero (h : Wr F) : cnt 0 h = if h = 1 then 1 else 0 := by
  unfold cnt
  simp [eq_comm]
  split_ifs <;> simp

/-- the weight of an edge set against a lamp configuration -/
def wt (m : ℚ) (η : ℤ → F) (E : Finset ℤ) : ℚ :=
  if ∀ i, η i ≠ 1 → i ∈ E then (m⁻¹) ^ E.card else 0

variable (F) in
/-- `m = |F|` as a rational -/
def mQ : ℚ := (Fintype.card F : ℚ)

lemma mQ_pos [Nonempty F] : (0 : ℚ) < mQ F := by
  unfold mQ; exact_mod_cast Fintype.card_pos

/-- The pointwise identity behind the induction. `g` is a bijection of `F` (`f` or `f⁻¹`). -/
lemma wt_sum [Nonempty F] (η : ℤ → F) (e : ℤ) (g : F → F) (hg : Function.Bijective g) (E : Finset ℤ) :
    ∑ f : F, wt (mQ F) (fun i => if i = e then η i * g f else η i) E =
      mQ F * wt (mQ F) η (insert e E) := by
  have hm : mQ F * (mQ F)⁻¹ = 1 := mul_inv_cancel₀ (mQ_pos (F := F)).ne'
  unfold wt
  by_cases he : e ∈ E
  · rw [Finset.insert_eq_of_mem he]
    have key : ∀ f : F, (∀ i, (if i = e then η i * g f else η i) ≠ 1 → i ∈ E) ↔ ∀ i, η i ≠ 1 → i ∈ E := by
      intro f
      refine forall_congr' fun i => ?_
      by_cases hi : i = e
      · subst hi; simp [he]
      · simp [hi]
    rw [Finset.sum_congr rfl (fun f _ => if_congr (key f) rfl rfl)]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rfl
  · rw [Finset.card_insert_of_notMem he]
    obtain ⟨f₀, hf₀⟩ := hg.2 (η e)⁻¹
    have key : ∀ f : F, (∀ i, (if i = e then η i * g f else η i) ≠ 1 → i ∈ E) ↔
        (g f = (η e)⁻¹ ∧ ∀ i, i ≠ e → η i ≠ 1 → i ∈ E) := by
      intro f
      constructor
      · intro H
        refine ⟨?_, fun i hi h1 => H i (by simpa [hi] using h1)⟩
        by_contra hne
        have h1 : η e * g f ≠ 1 := fun h1 => hne (eq_inv_of_mul_eq_one_right h1)
        exact he (H e (by simpa using h1))
      · rintro ⟨h1, H⟩ i hi
        by_cases hie : i = e
        · subst hie
          exfalso; apply hi; simp [h1]
        · exact H i hie (by simpa [hie] using hi)
    rw [Finset.sum_congr rfl (fun f _ => if_congr (key f) rfl rfl)]
    by_cases hR : ∀ i, i ≠ e → η i ≠ 1 → i ∈ E
    · have hR' : (∀ i, η i ≠ 1 → i ∈ insert e E) := by
        intro i hi
        by_cases hie : i = e
        · simp [hie]
        · exact Finset.mem_insert_of_mem (hR i hie hi)
      rw [if_pos hR']
      have hc : ∀ f : F, (if g f = (η e)⁻¹ ∧ ∀ i, i ≠ e → η i ≠ 1 → i ∈ E then ((mQ F)⁻¹ ^ E.card) else 0)
          = if f = f₀ then ((mQ F)⁻¹ ^ E.card) else 0 := by
        intro f
        refine if_congr ?_ rfl rfl
        constructor
        · rintro ⟨h1, -⟩; exact hg.1 (h1.trans hf₀.symm)
        · rintro rfl; exact ⟨hf₀, hR⟩
      rw [Finset.sum_congr rfl (fun f _ => hc f), Finset.sum_ite_eq' Finset.univ f₀]
      rw [if_pos (Finset.mem_univ _), pow_succ]
      calc (mQ F)⁻¹ ^ E.card = mQ F * (mQ F)⁻¹ * (mQ F)⁻¹ ^ E.card := by rw [hm, one_mul]
        _ = _ := by ring
    · have hR' : ¬ (∀ i, η i ≠ 1 → i ∈ insert e E) := by
        intro H; apply hR
        intro i hie hi
        have := H i hi
        rcases Finset.mem_insert.1 this with h | h
        · exact absurd h hie
        · exact h
      rw [if_neg hR']
      refine (Finset.sum_eq_zero fun f _ => ?_).trans (mul_zero _).symm
      rw [if_neg]
      exact fun h => hR h.2

lemma PS_sum {ι : Type*} (s : Finset ι) (n : ℕ) (K : ℤ) (Φ : ι → Finset ℤ → ℚ) :
    ∑ i ∈ s, PS n K (Φ i) = PS n K (fun E => ∑ i ∈ s, Φ i E) := by
  unfold PS
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ => ?_
  split_ifs <;> simp

lemma PS_smul (c : ℚ) (n : ℕ) (K : ℤ) (Φ : Finset ℤ → ℚ) :
    PS n K (fun E => c * Φ E) = c * PS n K Φ := by
  unfold PS
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  split_ifs <;> simp

lemma PS_congr (n : ℕ) (K : ℤ) {Φ Ψ : Finset ℤ → ℚ} (h : ∀ E, Φ E = Ψ E) : PS n K Φ = PS n K Ψ := by
  have : Φ = Ψ := funext h
  rw [this]

/-- the group element after removing the last letter -/
lemma gen_true_inv (h : Wr F) (f : F) : h * (gen (true, f))⁻¹ = h * (up f)⁻¹ := by simp [gen]
lemma gen_false_inv (h : Wr F) (f : F) : h * (gen (false, f))⁻¹ = h * up f := by simp [gen]

theorem cnt_formula [Nonempty F] (n : ℕ) (h : Wr F) :
    (cnt n h : ℚ) = (mQ F) ^ n * PS n h.pos (wt (mQ F) h.lamp) := by
  induction n generalizing h with
  | zero =>
    rw [cnt_zero, PS_zero]
    simp only [pow_zero, one_mul]
    have : (∀ i, h.lamp i ≠ 1 → i ∈ (∅ : Finset ℤ)) ↔ h.lamp = fun _ => 1 := by
      constructor
      · intro H; funext i; by_contra hi; exact absurd (H i hi) (by simp)
      · intro H i hi; exact absurd (congrFun H i) hi
    by_cases h1 : h = 1
    · subst h1; simp [wt]
    · by_cases hp : h.pos = 0
      · have hl : ¬ h.lamp = fun _ => 1 := fun hl => h1 (Wr.ext hl hp)
        have hl' : ∃ x, ¬ h.lamp x = 1 := by
          by_contra H; push Not at H; exact hl (funext H)
        simp [wt, hp, h1, this, hl]
        exact hl'
      · simp [h1, hp]
  | succ n ih =>
    rw [cnt_succ, PS_succ]
    push_cast
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, mul_add]
    simp only [gen_true_inv, gen_false_inv]
    have hT : ∑ f : F, (cnt n (h * (up f)⁻¹) : ℚ) = (mQ F) ^ (n + 1) * PS n (h.pos - step true)
        (fun E => wt (mQ F) h.lamp (insert (edgOf (h.pos - step true) true) E)) := by
      have e1 : ∀ f : F, (cnt n (h * (up f)⁻¹) : ℚ) = (mQ F) ^ n * PS n (h.pos - step true)
          (wt (mQ F) (fun i => if i = h.pos - 1 then h.lamp i * f⁻¹ else h.lamp i)) := by
        intro f
        rw [ih, mul_up_inv_pos, mul_up_inv]
        simp [step]
      simp only [e1]
      rw [← Finset.mul_sum, PS_sum]
      have : ∀ E, ∑ f : F, wt (mQ F) (fun i => if i = h.pos - 1 then h.lamp i * f⁻¹ else h.lamp i) E =
          mQ F * wt (mQ F) h.lamp (insert (edgOf (h.pos - step true) true) E) := by
        intro E
        have := wt_sum h.lamp (h.pos - 1) (fun f => f⁻¹) inv_involutive.bijective E
        simpa [edgOf, step] using this
      rw [PS_congr n _ this, PS_smul, pow_succ]
      ring
    have hF : ∑ f : F, (cnt n (h * up f) : ℚ) = (mQ F) ^ (n + 1) * PS n (h.pos - step false)
        (fun E => wt (mQ F) h.lamp (insert (edgOf (h.pos - step false) false) E)) := by
      have e1 : ∀ f : F, (cnt n (h * up f) : ℚ) = (mQ F) ^ n * PS n (h.pos - step false)
          (wt (mQ F) (fun i => if i = h.pos then h.lamp i * f else h.lamp i)) := by
        intro f
        rw [ih, mul_up_pos, mul_up]
        simp [step]
      simp only [e1]
      rw [← Finset.mul_sum, PS_sum]
      have : ∀ E, ∑ f : F, wt (mQ F) (fun i => if i = h.pos then h.lamp i * f else h.lamp i) E =
          mQ F * wt (mQ F) h.lamp (insert (edgOf (h.pos - step false) false) E) := by
        intro E
        have := wt_sum h.lamp h.pos (fun f => f) Function.bijective_id E
        simpa [edgOf, step] using this
      rw [PS_congr n _ this, PS_smul, pow_succ]
      ring
    rw [hT, hF]

end

end LL

#print axioms LL.cnt_formula
