import HTLL15
import HTLL21
import HKSLRescale
import HTDAExpand
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-!
# LP1: the walk "switch, step, switch" on `F ≀ ℤ`

`swsSet F = S₁ S₂ S₁` with `S₁ = {(δ_f, 0) : f ∈ F}` and `S₂ = {t, t⁻¹}`, a symmetric generating set with `2 |F| ^ 2`
elements.  For `F = ℤ/2` it is the set `S` of the lamplighter example in Section 2.4 of I. Pak, *Complexity problems in
enumerative combinatorics*.

* `card_mul_cogrowth_sws`: `|F| * a'(n) = |F| ^ n * a(n)` for `n ≥ 1`, where `a'`, `a` are the numbers of words of length
  `n` equal to `1` over `swsSet F` and over `S F = {(f t)^{±1}}`.
* `sws_series`: `∑ a'(n) zⁿ = 1 + (A(|F| z) - 1) / |F|`, `A = ∑ a(n) zⁿ`.
* `cogrowth_sws_ht`, `return_sws_ht`, `cogrowth_sws_even_ht`, `return_sws_even_ht`: for `F ≠ 1` the generating functions of
  `a'(n)`, `a'(n) / |S|ⁿ`, `a'(2n)` and `a'(2n) / |S|²ⁿ` satisfy no algebraic differential equation.

The words are counted in the group.  The input is `LL.cogrowth_ht` (HTLL15); nothing is assumed.
-/

namespace LL

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open scoped Classical

/-! ### the letters -/

section letters

variable {F : Type*} [Group F]

/-- `(b, f, f') ↦ f t^{±1} f'`: switch, step, switch -/
def sws (x : Bool × F × F) : Wr F :=
  delta x.2.1 0 * (if x.1 then up 1 else (up 1)⁻¹) * delta x.2.2 0

lemma mul_delta_inv (h : Wr F) (f : F) :
    (h * (delta f 0)⁻¹).lamp = fun i => if i = h.pos then h.lamp i * f⁻¹ else h.lamp i := by
  funext i
  by_cases hi : i = h.pos
  · simp [delta, hi]
  · have : i - h.pos ≠ 0 := sub_ne_zero.2 hi
    simp [delta, hi, this]

lemma mul_delta_inv_pos (h : Wr F) (f : F) : (h * (delta f 0)⁻¹).pos = h.pos := by simp [delta]

lemma mul_t (h : Wr F) : (h * up 1).lamp = h.lamp := by rw [mul_up]; funext i; simp
lemma mul_t_inv (h : Wr F) : (h * (up 1)⁻¹).lamp = h.lamp := by rw [mul_up_inv]; funext i; simp

lemma mul_sws_inv (h : Wr F) (b : Bool) (f f' : F) :
    h * (sws (b, f, f'))⁻¹ = h * (delta f' 0)⁻¹ * (if b then (up 1)⁻¹ else up 1) * (delta f 0)⁻¹ := by
  cases b <;> simp [sws, mul_assoc]

lemma mul_sws_inv_pos (h : Wr F) (b : Bool) (f f' : F) :
    (h * (sws (b, f, f'))⁻¹).pos = h.pos - step b := by
  rw [mul_sws_inv, mul_delta_inv_pos]
  cases b
  · simp only [Bool.false_eq_true, if_false, step]
    rw [mul_up_pos, mul_delta_inv_pos]; ring
  · simp only [if_true, step]
    rw [mul_up_inv_pos, mul_delta_inv_pos]

lemma mul_sws_inv_lamp (h : Wr F) (b : Bool) (f f' : F) :
    (h * (sws (b, f, f'))⁻¹).lamp = fun i => if i = h.pos - step b then
      (if i = h.pos then h.lamp i * f'⁻¹ else h.lamp i) * f⁻¹
      else (if i = h.pos then h.lamp i * f'⁻¹ else h.lamp i) := by
  rw [mul_sws_inv, mul_delta_inv]
  cases b
  · simp only [Bool.false_eq_true, if_false, step]
    rw [mul_t, mul_delta_inv, mul_up_pos, mul_delta_inv_pos, sub_neg_eq_add]
  · simp only [if_true, step]
    rw [mul_t_inv, mul_delta_inv, mul_up_inv_pos, mul_delta_inv_pos]

lemma sws_injective : Function.Injective (sws : Bool × F × F → Wr F) := by
  rintro ⟨b, f, g⟩ ⟨b', f', g'⟩ h
  have hp : (sws (b, f, g)).pos = (sws (b', f', g')).pos := by rw [h]
  have hl : ∀ i, (sws (b, f, g)).lamp i = (sws (b', f', g')).lamp i := fun i => by rw [h]
  have h0 := hl 0
  have h1 := hl 1
  have h2 := hl (-1)
  cases b <;> cases b' <;> simp [sws, delta, up] at hp h0 h1 h2 ⊢
  · exact ⟨h0, h2⟩
  · exact ⟨h0, h1⟩

lemma sws_inv (b : Bool) (f g : F) : (sws (b, f, g))⁻¹ = sws (!b, g⁻¹, f⁻¹) := by
  have hd : ∀ f : F, (delta f 0)⁻¹ = delta f⁻¹ 0 := by
    intro f
    ext i
    · by_cases hi : i = 0 <;> simp [delta, hi]
    · simp [delta]
  cases b <;> simp [sws, mul_assoc, hd]

variable [Fintype F]

/-- `{f t^{±1} f'}` -/
def swsSet (F : Type*) [Group F] [Fintype F] [DecidableEq (Wr F)] : Finset (Wr F) := Finset.univ.image sws

variable [DecidableEq (Wr F)]

open scoped Pointwise in
/-- The set is the product `S₁ S₂ S₁` of the switches `S₁ = {(δ_f, 0)}` and the steps `S₂ = {t, t⁻¹}`. -/
theorem swsSet_eq_mul : swsSet F =
    (Finset.univ.image fun f : F => delta f 0) * {up 1, (up 1)⁻¹} * (Finset.univ.image fun f : F => delta f 0) := by
  ext x
  simp only [swsSet, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_mul, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨⟨b, f, g⟩, rfl⟩
    exact ⟨_, ⟨_, ⟨f, rfl⟩, (if b then up 1 else (up 1)⁻¹), by cases b <;> simp, rfl⟩, _, ⟨g, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨_, ⟨f, rfl⟩, s, hs, rfl⟩, _, ⟨g, rfl⟩, rfl⟩
    rcases hs with rfl | rfl
    · exact ⟨(true, f, g), by simp [sws]⟩
    · exact ⟨(false, f, g), by simp [sws]⟩

theorem card_swsSet : (swsSet F).card = 2 * Fintype.card F ^ 2 := by
  rw [swsSet, Finset.card_image_of_injective _ sws_injective, Finset.card_univ]
  simp [Fintype.card_prod, sq]

theorem swsSet_symm {x : Wr F} (hx : x ∈ swsSet F) : x⁻¹ ∈ swsSet F := by
  simp only [swsSet, Finset.mem_image, Finset.mem_univ, true_and] at hx ⊢
  obtain ⟨⟨b, f, g⟩, rfl⟩ := hx
  exact ⟨_, (sws_inv b f g).symm⟩

theorem swsSet_closure : Subgroup.closure (swsSet F : Set (Wr F)) = ⊤ := by
  rw [eq_top_iff, ← gen_subgroup_closure F, Subgroup.closure_le]
  have hu : ∀ f : F, up f ∈ Subgroup.closure (swsSet F : Set (Wr F)) := by
    intro f
    refine Subgroup.subset_closure ?_
    simp only [swsSet, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
    refine ⟨(true, f, 1), ?_⟩
    simp only [sws, if_true, delta_zero]
    group
  rintro _ ⟨⟨b, f⟩, rfl⟩
  cases b
  · simpa [gen] using hu f
  · simpa [gen] using hu f

end letters

/-! ### vertex sets of paths -/

/-- the set of endpoints of the steps of a path (empty for the empty path) -/
def vts : (n : ℕ) → (Fin n → Bool) → Finset ℤ
  | 0, _ => ∅
  | n + 1, γ => insert (endp n (Fin.init γ) + step (γ (Fin.last n))) (insert (endp n (Fin.init γ)) (vts n (Fin.init γ)))

lemma vts_snoc (n : ℕ) (γ : Fin n → Bool) (b : Bool) :
    vts (n + 1) (Fin.snoc γ b : Fin (n + 1) → Bool) =
      insert (endp n γ + step b) (insert (endp n γ) (vts n γ)) := by
  simp [vts]

/-- `∑` over the paths from `0` to `K` of `Φ` (vertex set) -/
def PV (n : ℕ) (K : ℤ) (Φ : Finset ℤ → ℚ) : ℚ :=
  ∑ γ : Fin n → Bool, if endp n γ = K then Φ (vts n γ) else 0

lemma PV_zero (K : ℤ) (Φ : Finset ℤ → ℚ) : PV 0 K Φ = if K = 0 then Φ ∅ else 0 := by
  simp [PV, endp, vts, eq_comm]

lemma PV_succ (n : ℕ) (K : ℤ) (Φ : Finset ℤ → ℚ) :
    PV (n + 1) K Φ = ∑ b : Bool, PV n (K - step b) (fun E => Φ (insert K (insert (K - step b) E))) := by
  unfold PV
  rw [sum_snoc]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun γ _ => ?_
  rw [endp_snoc, vts_snoc]
  by_cases h : endp n γ = K - step b
  · have : endp n γ + step b = K := by omega
    simp [h]
  · have : ¬ endp n γ + step b = K := by omega
    simp [h, this]

lemma PV_sum {ι : Type*} (s : Finset ι) (n : ℕ) (K : ℤ) (Φ : ι → Finset ℤ → ℚ) :
    ∑ i ∈ s, PV n K (Φ i) = PV n K (fun E => ∑ i ∈ s, Φ i E) := by
  unfold PV
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ => ?_
  split_ifs <;> simp

lemma PV_smul (c : ℚ) (n : ℕ) (K : ℤ) (Φ : Finset ℤ → ℚ) :
    PV n K (fun E => c * Φ E) = c * PV n K Φ := by
  unfold PV
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  split_ifs <;> simp

/-- the edges are an interval, and the vertices are the ends of these edges -/
lemma edgs_vts (n : ℕ) (γ : Fin n → Bool) :
    ∃ lo hi : ℤ, edgs n γ = Finset.Ico lo hi ∧ insert (endp n γ) (vts n γ) = Finset.Ico lo (hi + 1) ∧
      lo ≤ endp n γ ∧ endp n γ ≤ hi := by
  induction n with
  | zero =>
    refine ⟨0, 0, by simp [edgs], ?_, by simp [endp], by simp [endp]⟩
    ext i
    change i ∈ insert (0 : ℤ) (∅ : Finset ℤ) ↔ _
    simp only [Finset.mem_insert, Finset.notMem_empty, or_false, Finset.mem_Ico]; omega
  | succ n ih =>
    have hγ : γ = Fin.snoc (Fin.init γ) (γ (Fin.last n)) := (Fin.snoc_init_self γ).symm
    obtain ⟨lo, hi, hE, hV, hl, hh⟩ := ih (Fin.init γ)
    rw [hγ, edgs_snoc, endp_snoc, vts_snoc, hE, hV]
    generalize γ (Fin.last n) = b
    generalize endp n (Fin.init γ) = P at *
    cases b
    · simp only [edgOf, step, Bool.false_eq_true, if_false]
      refine ⟨min lo (P - 1), hi, insert_down lo hi P (by omega) (by omega), ?_, by omega, by omega⟩
      ext i; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
    · simp only [edgOf, step, if_true]
      refine ⟨lo, max hi (P + 1), insert_up lo hi P (by omega) (by omega), ?_, by omega, by omega⟩
      ext i; simp only [Finset.mem_insert, Finset.mem_Ico]; omega

/-- a nonempty path has one vertex more than edges -/
lemma card_vts (n : ℕ) (hn : 1 ≤ n) (γ : Fin n → Bool) : (vts n γ).card = (edgs n γ).card + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨lo, hi, hE, hV, hl, hh⟩ := edgs_vts (k + 1) γ
  have h : insert (endp (k + 1) γ) (vts (k + 1) γ) = vts (k + 1) γ := by
    refine Finset.insert_eq_of_mem ?_
    simp [vts, endp]
  rw [h] at hV
  rw [hV, hE, Int.card_Ico, Int.card_Ico]
  omega

/-- the endpoint has the parity of the length -/
lemma endp_parity (n : ℕ) (γ : Fin n → Bool) : ∃ k : ℤ, endp n γ = n + 2 * k := by
  induction n with
  | zero => exact ⟨0, by simp [endp]⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih (Fin.init γ)
    cases hb : γ (Fin.last n)
    · exact ⟨k - 1, by simp only [endp, hk, hb, step]; push_cast; ring_nf; try simp⟩
    · exact ⟨k, by simp only [endp, hk, hb, step]; push_cast; ring_nf; try simp⟩

/-! ### the count -/

section count

variable {F : Type*} [Group F] [Fintype F]

/-- number of words of length `n` in the letters `sws x` with product `h` -/
def cntV (n : ℕ) (h : Wr F) : ℕ :=
  (Finset.univ.filter fun w : Fin n → Bool × F × F => (List.ofFn fun i => sws (w i)).prod = h).card

lemma cogrowth_sws_eq [DecidableEq (Wr F)] (n : ℕ) : cogrowth (swsSet F) n = cntV n (1 : Wr F) := by
  unfold cogrowth cntV
  let e : (Bool × F × F) ≃ (swsSet F) :=
    Equiv.ofBijective (fun x => ⟨sws x, by simp [swsSet]⟩)
      ⟨fun x y h => sws_injective (by simpa using congrArg Subtype.val h),
       fun y => by
         obtain ⟨y, hy⟩ := y
         simp only [swsSet, Finset.mem_image, Finset.mem_univ, true_and] at hy
         obtain ⟨x, rfl⟩ := hy
         exact ⟨x, rfl⟩⟩
  rw [← Fintype.card_subtype]
  refine (Fintype.card_congr ?_).symm
  refine Equiv.subtypeEquiv (Equiv.arrowCongr (Equiv.refl (Fin n)) e) ?_
  intro w
  simp [e, Equiv.arrowCongr]

lemma cntV_succ (n : ℕ) (h : Wr F) : cntV (n + 1) h = ∑ x : Bool × F × F, cntV n (h * (sws x)⁻¹) := by
  unfold cntV
  simp only [Finset.card_filter]
  rw [sum_snoc]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun w _ => ?_
  have : (List.ofFn fun i => sws ((Fin.snoc w x : Fin (n + 1) → Bool × F × F) i)).prod =
      (List.ofFn fun i => sws (w i)).prod * sws x := by
    rw [List.ofFn_succ']
    simp [List.prod_concat]
  rw [this]
  simp [eq_mul_inv_iff_mul_eq]

lemma cntV_zero (h : Wr F) : cntV 0 h = if h = 1 then 1 else 0 := by
  unfold cntV
  simp [eq_comm]
  split_ifs <;> simp

/-- The words with product `h`: a path to the position of `h` whose vertices contain the support of the lamps. -/
theorem cntV_formula (n : ℕ) (h : Wr F) :
    (cntV n h : ℚ) = (mQ F) ^ (2 * n) * PV n h.pos (wt (mQ F) h.lamp) := by
  have : Nonempty F := ⟨1⟩
  induction n generalizing h with
  | zero =>
    have h0 := cnt_formula (F := F) 0 h
    rw [cnt_zero, PS_zero] at h0
    rw [cntV_zero, PV_zero, Nat.mul_zero]
    exact h0
  | succ n ih =>
    rw [cntV_succ, PV_succ, Finset.mul_sum]
    push_cast
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [ih, mul_sws_inv_pos, mul_sws_inv_lamp]
    simp only [← Finset.mul_sum, PV_sum]
    have key : ∀ E, (∑ f' : F, ∑ f : F, wt (mQ F) (fun i => if i = h.pos - step b then
        (if i = h.pos then h.lamp i * f'⁻¹ else h.lamp i) * f⁻¹
        else (if i = h.pos then h.lamp i * f'⁻¹ else h.lamp i)) E) =
        mQ F ^ 2 * wt (mQ F) h.lamp (insert h.pos (insert (h.pos - step b) E)) := by
      intro E
      have h1 : ∀ f' : F, (∑ f : F, wt (mQ F) (fun i => if i = h.pos - step b then
          (if i = h.pos then h.lamp i * f'⁻¹ else h.lamp i) * f⁻¹
          else (if i = h.pos then h.lamp i * f'⁻¹ else h.lamp i)) E) = _ := fun f' =>
        wt_sum (fun i => if i = h.pos then h.lamp i * f'⁻¹ else h.lamp i) (h.pos - step b) (fun f => f⁻¹)
          inv_involutive.bijective E
      rw [Finset.sum_congr rfl fun f' _ => h1 f', ← Finset.mul_sum,
        wt_sum h.lamp h.pos (fun f => f⁻¹) inv_involutive.bijective]
      ring
    rw [show (fun E => ∑ f' : F, ∑ f : F, wt (mQ F) (fun i => if i = h.pos - step b then
        (if i = h.pos then h.lamp i * f'⁻¹ else h.lamp i) * f⁻¹
        else (if i = h.pos then h.lamp i * f'⁻¹ else h.lamp i)) E) = _ from funext key, PV_smul]
    ring

variable [DecidableEq F] [DecidableEq (Wr F)]

/-- **The identity of the remark.**  `|F| a'(n) = |F|ⁿ a(n)` for `n ≥ 1`. -/
theorem card_mul_cogrowth_sws {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card F * cogrowth (swsSet F) n = Fintype.card F ^ n * cogrowth (S F) n := by
  have : Nonempty F := ⟨1⟩
  have hm : mQ F ≠ 0 := (mQ_pos (F := F)).ne'
  have h1 : (cogrowth (swsSet F) n : ℚ) = mQ F ^ (2 * n) * ((mQ F)⁻¹ * bN (mQ F) n) := by
    rw [cogrowth_sws_eq, cntV_formula, Wr.one_pos, bN, ← PS_smul]
    congr 1
    unfold PV PS
    refine Finset.sum_congr rfl fun γ _ => ?_
    split_ifs
    · simp [wt, card_vts n hn, pow_succ, mul_comm]
    · rfl
  have h2 : (cogrowth (S F) n : ℚ) = mQ F ^ n * bN (mQ F) n := by
    rw [cogrowth_eq, cnt_formula, Wr.one_pos, bN]
    congr 1
    refine PS_congr n 0 fun E => ?_
    simp [wt]
  have h3 : mQ F * (cogrowth (swsSet F) n : ℚ) = mQ F ^ n * (cogrowth (S F) n : ℚ) := by
    rw [h1, h2]
    field_simp
    ring
  unfold mQ at h3
  exact_mod_cast h3

/-- `a'(n) = |F|ⁿ⁻¹ a(n)` for `n ≥ 1`. -/
theorem cogrowth_sws {n : ℕ} (hn : 1 ≤ n) :
    cogrowth (swsSet F) n = Fintype.card F ^ (n - 1) * cogrowth (S F) n := by
  have : Nonempty F := ⟨1⟩
  refine Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α := F)) ?_
  rw [card_mul_cogrowth_sws hn, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hn]

lemma cogrowth_sws_zero : cogrowth (swsSet F) 0 = 1 := by
  rw [cogrowth_sws_eq, cntV_zero, if_pos rfl]

lemma cogrowth_S_zero : cogrowth (S F) 0 = 1 := by
  rw [cogrowth_eq, cnt_zero, if_pos rfl]

lemma cogrowth_sws_odd {n : ℕ} (hn : ¬ 2 ∣ n) : cogrowth (swsSet F) n = 0 := by
  have h : (cogrowth (swsSet F) n : ℚ) = 0 := by
    rw [cogrowth_sws_eq, cntV_formula, Wr.one_pos]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun γ _ => if_neg fun h0 => ?_)
    obtain ⟨k, hk⟩ := endp_parity n γ
    omega
  exact_mod_cast h

end count

/-! ### the series -/

section series

open PowerSeries

variable {F : Type*} [Group F] [Fintype F] [DecidableEq F] [DecidableEq (Wr F)]

/-- `∑ a'(n) zⁿ = 1 + (A(|F| z) - 1) / |F|` -/
theorem sws_series : (PowerSeries.mk fun n => ((cogrowth (swsSet F) n : ℕ) : ℂ)) =
    1 + C ((Fintype.card F : ℂ)⁻¹) *
      (PowerSeries.rescale (Fintype.card F : ℂ) (PowerSeries.mk fun n => ((cogrowth (S F) n : ℕ) : ℂ)) - 1) := by
  have : Nonempty F := ⟨1⟩
  have hm : (Fintype.card F : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := F)).ne'
  ext n
  rw [map_add, coeff_C_mul, map_sub, coeff_rescale, coeff_mk, coeff_mk, coeff_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [cogrowth_sws_zero, cogrowth_S_zero]
  · have h : (Fintype.card F : ℂ) * (cogrowth (swsSet F) n : ℂ) =
        (Fintype.card F : ℂ) ^ n * (cogrowth (S F) n : ℂ) := by
      exact_mod_cast card_mul_cogrowth_sws (F := F) hn
    rw [if_neg (by omega), ← h]
    field_simp
    ring

variable [Nontrivial F]

/-- **The cogrowth series of `F ≀ ℤ` for "switch, step, switch" satisfies no algebraic differential equation**, for every
finite group `F ≠ 1`. -/
theorem cogrowth_sws_ht :
    HT.Hypertranscendental (PowerSeries.mk fun n => ((cogrowth (swsSet F) n : ℕ) : ℂ)) := by
  have hm : (Fintype.card F : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := F)).ne'
  have h1 := HS.ht_rescale hm (cogrowth_ht (F := F))
  unfold HS.rs at h1
  by_contra hcon
  have hda : HT.UN.DA (PowerSeries.mk fun n => ((cogrowth (swsSet F) n : ℕ) : ℂ)) := hcon
  rw [sws_series] at hda
  have one : HT.UN.DA (1 : PowerSeries ℂ) := by simpa using HT.UN.DA.const (1 : ℂ)
  have h2 := hda.sub one
  rw [add_sub_cancel_left] at h2
  have h3 := (HT.UN.DA.of_C_mul (inv_ne_zero hm) h2).add one
  rw [sub_add_cancel] at h3
  exact h3 h1

/-- The same for the return probabilities `a'(n) / |S|ⁿ` of the simple random walk. -/
theorem return_sws_ht : HT.Hypertranscendental
    (PowerSeries.mk fun n => ((cogrowth (swsSet F) n : ℕ) : ℂ) / ((swsSet F).card : ℂ) ^ n) := by
  have hc : ((swsSet F).card : ℂ) ≠ 0 := by
    rw [card_swsSet]
    exact_mod_cast (Nat.mul_pos two_pos (pow_pos (Fintype.card_pos (α := F)) 2)).ne'
  have h := HS.ht_rescale (inv_ne_zero hc) (cogrowth_sws_ht (F := F))
  convert h using 1
  ext n
  rw [HS.coeff_rs, coeff_mk, coeff_mk, inv_pow, div_eq_inv_mul]

/-- if `f` is even and hypertranscendental, `∑ f_{2n} zⁿ` is hypertranscendental -/
lemma ht_even {u : ℕ → ℂ} (h0 : ∀ n, ¬ 2 ∣ n → u n = 0) (h : HT.Hypertranscendental (PowerSeries.mk u)) :
    HT.Hypertranscendental (PowerSeries.mk fun n => u (2 * n)) := by
  by_contra hcon
  have h1 := HT.UN.DA.expand 2 two_ne_zero hcon
  have e : PowerSeries.expand 2 two_ne_zero (PowerSeries.mk fun n => u (2 * n)) = PowerSeries.mk u := by
    ext n
    rw [coeff_expand, coeff_mk]
    split_ifs with hn
    · rw [coeff_mk, Nat.mul_div_cancel' hn]
    · rw [coeff_mk]; exact (h0 n hn).symm
  rw [e] at h1
  exact h1 h

/-- The series `∑ a'(2n) zⁿ` (the odd terms are `0`). -/
theorem cogrowth_sws_even_ht :
    HT.Hypertranscendental (PowerSeries.mk fun n => ((cogrowth (swsSet F) (2 * n) : ℕ) : ℂ)) :=
  ht_even (u := fun n => ((cogrowth (swsSet F) n : ℕ) : ℂ)) (fun n hn => by simp [cogrowth_sws_odd hn])
    cogrowth_sws_ht

/-- The series `∑ (a'(2n) / |S|²ⁿ) zⁿ`. -/
theorem return_sws_even_ht : HT.Hypertranscendental
    (PowerSeries.mk fun n => ((cogrowth (swsSet F) (2 * n) : ℕ) : ℂ) / ((swsSet F).card : ℂ) ^ (2 * n)) :=
  ht_even (u := fun n => ((cogrowth (swsSet F) n : ℕ) : ℂ) / ((swsSet F).card : ℂ) ^ n)
    (fun n hn => by simp [cogrowth_sws_odd hn]) return_sws_ht

end series

/-- **Pak's lamplighter walk** (`F = ℤ/2`): `S = S₁ S₂ S₁` is a symmetric generating set with 8 elements, and its cogrowth
series satisfies no algebraic differential equation. -/
theorem pak_lamplighter [DecidableEq (Wr (Multiplicative (ZMod 2)))] :
    (swsSet (Multiplicative (ZMod 2))).card = 8 ∧
    (∀ x ∈ swsSet (Multiplicative (ZMod 2)), x⁻¹ ∈ swsSet (Multiplicative (ZMod 2))) ∧
    Subgroup.closure (swsSet (Multiplicative (ZMod 2)) : Set (Wr (Multiplicative (ZMod 2)))) = ⊤ ∧
    HT.Hypertranscendental
      (PowerSeries.mk fun n => ((cogrowth (swsSet (Multiplicative (ZMod 2))) n : ℕ) : ℂ)) :=
  ⟨by rw [card_swsSet]; simp [ZMod.card], fun _ => swsSet_symm, swsSet_closure, cogrowth_sws_ht⟩

end

end LL

#print axioms LL.swsSet_eq_mul
#print axioms LL.card_mul_cogrowth_sws
#print axioms LL.sws_series
#print axioms LL.cogrowth_sws_ht
#print axioms LL.return_sws_ht
#print axioms LL.cogrowth_sws_even_ht
#print axioms LL.return_sws_even_ht
#print axioms LL.pak_lamplighter
