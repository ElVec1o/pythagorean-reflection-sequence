import HTLL2
import HTLL21
import HKSLMulti
import Mathlib.Algebra.Ring.NegOnePow

/-!
# LP3: the switch-or-walk cogrowth of `ℤ/2 ≀ ℤ` as an average over sign patterns

`s` switches the lamp at the position of the lamplighter, `t` is the unit step, `Δ` is the adjacency operator of `ℤ`
(`(Δ f) x = f (x-1) + f (x+1)`), `ε : ℤ → {1, -1}` acts by multiplication, and
`ent w ε n = ⟨0| (Δ + w ε) ^ n |0⟩`.  The multiset `sw w` consists of `t`, `t⁻¹` and `w` copies of `s`.

* `ent_window`: for `n ≤ 2 N + 2` the number `ent w ε n` depends only on the signs at the `2 N + 1` sites `|x| ≤ N`.
* `reduction`: for `n ≤ 2 N + 2` and any signs `η` outside the window,
  `2 ^ (2 N + 1) * a(n) = ∑ ent w ε n`, the sum over the `2 ^ (2 N + 1)` sign patterns on `|x| ≤ N`.
* `reduction_st3`, `reduction_st4`: the cases `{s, t, t⁻¹}` (`w = 1`, a set) and `{s, s⁻¹, t, t⁻¹}` (`w = 2`, a multiset of
  4 letters), as averages in `ℚ`.
* `st3_odd`, `st4_odd`: `a(n) = 0` for odd `n`.
-/

namespace LP3

open Finset LL

noncomputable section

/-- the lamp group `ℤ/2`, written multiplicatively -/
abbrev Z2 := Multiplicative (ZMod 2)

/-- the nontrivial lamp state -/
def on : Z2 := Multiplicative.ofAdd 1

/-- the lamplighter group -/
abbrev G := Wr Z2

/-- switch the lamp at the current position -/
def s : G := delta on 0
/-- step to the right -/
def t : G := up 1

lemma z2_cases (a : Z2) : a = 1 ∨ a = on := by revert a; decide
lemma on_ne : on ≠ 1 := by decide
lemma on_mul : on * on = 1 := by decide

lemma s_inv : s⁻¹ = s := by
  ext i
  · by_cases h : i = 0
    · subst h; simp [s, delta]; try decide
    · simp [s, delta, h]
  · simp [s, delta]

/-! ### the operator -/

/-- adjacency operator of `ℤ` -/
def Adj : Module.End ℤ (ℤ → ℤ) where
  toFun f x := f (x - 1) + f (x + 1)
  map_add' f g := by funext x; simp only [Pi.add_apply]; ring
  map_smul' c f := by funext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- multiplication by the signs `ε` -/
def Sgn (ε : ℤ → ℤˣ) : Module.End ℤ (ℤ → ℤ) where
  toFun f x := (ε x : ℤ) * f x
  map_add' f g := by funext x; simp only [Pi.add_apply]; ring
  map_smul' c f := by funext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- `⟨0| (Δ + w ε) ^ n |0⟩` -/
def ent (w : ℕ) (ε : ℤ → ℤˣ) (n : ℕ) : ℤ := ((Adj + (w : ℤ) • Sgn ε) ^ n) (Pi.single 0 1) 0

/-! ### the character of the lamps -/

/-- the product of the signs over the lamps that are on -/
def chi (ε : ℤ → ℤˣ) (h : G) : ℤˣ := ∏ᶠ i, if h.lamp i = 1 then 1 else ε i

lemma chi_fin (ε : ℤ → ℤˣ) (h : G) : (Function.mulSupport fun i => if h.lamp i = 1 then 1 else ε i).Finite :=
  h.fin.subset fun i hi hc => hi (by simp [hc])

lemma lamp_t (h : G) : (h * t).lamp = h.lamp := by rw [t, mul_up]; funext i; simp
lemma lamp_t_inv (h : G) : (h * t⁻¹).lamp = h.lamp := by rw [t, mul_up_inv]; funext i; simp
lemma pos_t (h : G) : (h * t).pos = h.pos + 1 := rfl
lemma pos_t_inv (h : G) : (h * t⁻¹).pos = h.pos - 1 := mul_up_inv_pos h 1
lemma pos_s (h : G) : (h * s).pos = h.pos := by simp [s, delta]
lemma lamp_s (h : G) (i : ℤ) : (h * s).lamp i = if i = h.pos then h.lamp i * on else h.lamp i := by
  by_cases hi : i = h.pos
  · simp [s, delta, hi]
  · have : i - h.pos ≠ 0 := sub_ne_zero.2 hi
    simp [s, delta, hi, this]

lemma chi_one (ε : ℤ → ℤˣ) : chi ε 1 = 1 := by simp [chi]
lemma chi_t (ε : ℤ → ℤˣ) (h : G) : chi ε (h * t) = chi ε h := by simp only [chi, lamp_t]
lemma chi_t_inv (ε : ℤ → ℤˣ) (h : G) : chi ε (h * t⁻¹) = chi ε h := by simp only [chi, lamp_t_inv]

lemma chi_s (ε : ℤ → ℤˣ) (h : G) : chi ε (h * s) = chi ε h * ε h.pos := by
  have h1 : ε h.pos = ∏ᶠ i, if i = h.pos then ε i else 1 := by
    rw [finprod_eq_single _ h.pos fun i hi => if_neg hi, if_pos rfl]
  rw [h1, chi, chi, ← finprod_mul_distrib (chi_fin ε h)
    ((Set.finite_singleton h.pos).subset fun i hi => by by_contra hc; exact hi (if_neg hc))]
  refine finprod_congr fun i => ?_
  rw [lamp_s]
  by_cases hi : i = h.pos
  · rcases z2_cases (h.lamp i) with h2 | h2
    · simp [← hi, h2, on_ne]
    · simp [← hi, h2, on_ne, on_mul, Int.units_mul_self]
  · simp [hi]

/-! ### words -/

section words

variable {ι : Type*}

/-- the element spelled by a word -/
def pr (v : ι → G) {n : ℕ} (u : Fin n → ι) : G := (List.ofFn fun i => v (u i)).prod

lemma pr_zero (v : ι → G) (u : Fin 0 → ι) : pr v u = 1 := by simp [pr]

lemma pr_succ (v : ι → G) {n : ℕ} (u : Fin (n + 1) → ι) :
    pr v u = pr v (Fin.init u) * v (u (Fin.last n)) := by
  rw [pr, List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
  rfl

variable {v : ι → G} (hv : ∀ a, v a = t ∨ v a = t⁻¹ ∨ v a = s)
include hv

/-- to switch the lamp at `i` and end at the position `p` takes `|i| + 1 + |i - p|` letters -/
lemma lamp_near (n : ℕ) (u : Fin n → ι) :
    |(pr v u).pos| ≤ n ∧ ∀ i, (pr v u).lamp i ≠ 1 → |i| + |i - (pr v u).pos| + 1 ≤ n := by
  induction n with
  | zero => simp [pr_zero]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (Fin.init u)
    rw [pr_succ]
    generalize pr v (Fin.init u) = g at *
    push_cast
    rcases hv (u (Fin.last n)) with h | h | h <;> rw [h]
    · rw [lamp_t, pos_t]
      refine ⟨by rw [abs_le] at *; omega, fun i hi => ?_⟩
      have := h2 i hi
      have h3 : |i - (g.pos + 1)| ≤ |i - g.pos| + 1 := by
        rw [abs_le]; constructor <;> cases abs_cases (i - g.pos) <;> omega
      omega
    · rw [lamp_t_inv, pos_t_inv]
      refine ⟨by rw [abs_le] at *; omega, fun i hi => ?_⟩
      have := h2 i hi
      have h3 : |i - (g.pos - 1)| ≤ |i - g.pos| + 1 := by
        rw [abs_le]; constructor <;> cases abs_cases (i - g.pos) <;> omega
      omega
    · rw [pos_s]
      refine ⟨by omega, fun i hi => ?_⟩
      rw [lamp_s] at hi
      by_cases h3 : i = g.pos
      · subst h3; simp; omega
      · rw [if_neg h3] at hi
        have := h2 i hi
        omega

/-- a word that ends at `0` switches only lamps at the sites `|x| ≤ N`, `n ≤ 2 N + 2` -/
lemma lamp_window {n N : ℕ} (hn : n ≤ 2 * N + 2) (u : Fin n → ι) (h0 : (pr v u).pos = 0) (i : ℤ)
    (hi : (pr v u).lamp i ≠ 1) : i ∈ Icc (-(N : ℤ)) N := by
  have := (lamp_near hv n u).2 i hi
  rw [h0, sub_zero] at this
  rw [mem_Icc, ← abs_le]
  omega

/-- each letter changes the parity of (position + number of lamps that are on) -/
lemma parity (n : ℕ) (u : Fin n → ι) :
    chi (fun _ => -1) (pr v u) * (pr v u).pos.negOnePow = (n : ℤ).negOnePow := by
  induction n with
  | zero => simp [pr_zero, chi_one]
  | succ n ih =>
    have h1 := ih (Fin.init u)
    rw [pr_succ, Nat.cast_succ, Int.negOnePow_succ, ← h1]
    rcases hv (u (Fin.last n)) with h | h | h <;> rw [h]
    · rw [chi_t, pos_t, Int.negOnePow_succ, mul_neg]
    · rw [chi_t_inv, pos_t_inv, Int.negOnePow_sub, Int.negOnePow_one, mul_neg_one, mul_neg]
    · rw [chi_s, pos_s, mul_neg_one, neg_mul]

lemma even_of_one {n : ℕ} (u : Fin n → ι) (h : pr v u = 1) : Even n := by
  have h1 := parity hv n u
  rw [h, chi_one, Wr.one_pos, Int.negOnePow_zero, mul_one] at h1
  exact_mod_cast (Int.negOnePow_eq_one_iff _).1 h1.symm

omit hv
variable [Fintype ι] {w : ℕ} (hs : ∀ φ : G → ℤ, ∑ a, φ (v a) = φ t + φ t⁻¹ + w * φ s)
include hs

/-- **Expansion over walks.** -/
theorem walk (ε : ℤ → ℤˣ) (n : ℕ) (x : ℤ) :
    ((Adj + (w : ℤ) • Sgn ε) ^ n) (Pi.single 0 1) x =
      ∑ u : Fin n → ι, if (pr v u).pos = x then (chi ε (pr v u) : ℤ) else 0 := by
  induction n generalizing x with
  | zero => simp [pr_zero, chi_one, Pi.single_apply, eq_comm]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (_ + _) + (w : ℤ) * ((ε x : ℤ) * _) = _
    rw [ih, ih, ih, sum_snoc, sum_comm, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    have h1 : ∀ a, pr v (Fin.snoc u a : Fin (n + 1) → ι) = pr v u * v a := fun a => by
      rw [pr_succ, Fin.init_snoc, Fin.snoc_last]
    simp only [h1]
    rw [hs fun g => if (pr v u * g).pos = x then (chi ε (pr v u * g) : ℤ) else 0]
    simp only [chi_t, chi_t_inv, chi_s, pos_t, pos_t_inv, pos_s]
    have e1 : (pr v u).pos = x - 1 ↔ (pr v u).pos + 1 = x := by omega
    have e2 : (pr v u).pos = x + 1 ↔ (pr v u).pos - 1 = x := by omega
    simp only [e1, e2]
    congr 2
    split_ifs with h
    · rw [h]; push_cast; ring
    · simp

end words

/-! ### the average over the signs in a window -/

/-- the signs `σ` at the sites `|x| ≤ N` and `η` elsewhere -/
def patch (N : ℕ) (η : ℤ → ℤˣ) (σ : Icc (-(N : ℤ)) N → ℤˣ) (i : ℤ) : ℤˣ :=
  if h : i ∈ Icc (-(N : ℤ)) N then σ ⟨i, h⟩ else η i

/-- `chi` as a product over the window -/
lemma chi_eq (N : ℕ) (ε : ℤ → ℤˣ) (h : G) (hw : ∀ i, h.lamp i ≠ 1 → i ∈ Icc (-(N : ℤ)) N) :
    chi ε h = ∏ i : Icc (-(N : ℤ)) N, if h.lamp i = 1 then 1 else ε i := by
  rw [chi, finprod_eq_prod_of_mulSupport_subset (s := Icc (-(N : ℤ)) N) _ fun i hi =>
    mem_coe.2 (hw i fun hc => hi (by simp [hc]))]
  exact (prod_coe_sort _ fun i => if h.lamp i = 1 then 1 else ε i).symm

open scoped Classical in
/-- orthogonality: the signs average to `0` unless all lamps are off -/
lemma chi_sum (N : ℕ) (η : ℤ → ℤˣ) (h : G) (hw : ∀ i, h.lamp i ≠ 1 → i ∈ Icc (-(N : ℤ)) N) :
    ∑ σ, (chi (patch N η σ) h : ℤ) = if (∀ i, h.lamp i = 1) then 2 ^ (2 * N + 1) else 0 := by
  have h1 : ∀ σ, (chi (patch N η σ) h : ℤ) =
      ∏ i : Icc (-(N : ℤ)) N, if h.lamp i = 1 then (1 : ℤ) else (σ i : ℤ) := fun σ => by
    rw [chi_eq N _ h hw]
    push_cast
    refine prod_congr rfl fun i _ => ?_
    have : patch N η σ i = σ i := by rw [patch, dif_pos i.2]
    rw [this]; split_ifs <;> simp
  have h2 := prod_univ_sum (fun _ : Icc (-(N : ℤ)) N => (univ : Finset ℤˣ))
    (fun i a => if h.lamp i = 1 then (1 : ℤ) else (a : ℤ))
  rw [Fintype.piFinset_univ] at h2
  rw [sum_congr rfl fun σ _ => h1 σ, ← h2]
  have h3 : ∀ i : Icc (-(N : ℤ)) N, (∑ a : ℤˣ, if h.lamp i = 1 then (1 : ℤ) else (a : ℤ)) =
      if h.lamp i = 1 then 2 else 0 := fun i => by
    split_ifs
    · simp
    · decide
  rw [prod_congr rfl fun i _ => h3 i]
  split_ifs with hall
  · simp only [hall, if_true]
    rw [prod_const, card_univ, Fintype.card_coe, Int.card_Icc]
    congr 1; omega
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    exact prod_eq_zero (mem_univ ⟨i, hw i hi⟩) (if_neg hi)

section average

variable {ι : Type*} [Fintype ι] {v : ι → G} (hv : ∀ a, v a = t ∨ v a = t⁻¹ ∨ v a = s) {w : ℕ}
  (hs : ∀ φ : G → ℤ, ∑ a, φ (v a) = φ t + φ t⁻¹ + w * φ s)
include hv hs

lemma window_aux {n N : ℕ} (hn : n ≤ 2 * N + 2) {ε ε' : ℤ → ℤˣ} (h : ∀ x : ℤ, |x| ≤ N → ε x = ε' x) :
    ent w ε n = ent w ε' n := by
  rw [ent, ent, walk hs, walk hs]
  refine sum_congr rfl fun u _ => ?_
  split_ifs with h0
  · have hw := lamp_window hv hn u h0
    rw [chi_eq N _ _ hw, chi_eq N _ _ hw]
    congr 1
    exact prod_congr rfl fun i _ => by rw [h i (abs_le.2 (mem_Icc.1 i.2))]
  · rfl

lemma average_aux [DecidableEq G] {n N : ℕ} (hn : n ≤ 2 * N + 2) (η : ℤ → ℤˣ) :
    ∑ σ, ent w (patch N η σ) n = 2 ^ (2 * N + 1) * (Fintype.card {u : Fin n → ι // pr v u = 1} : ℤ) := by
  simp only [ent, walk hs]
  rw [sum_comm, Fintype.card_subtype, card_filter]
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun u _ => ?_
  by_cases h0 : (pr v u).pos = 0
  · simp only [h0, if_true]
    rw [chi_sum N η _ (lamp_window hv hn u h0)]
    have : (∀ i, (pr v u).lamp i = 1) ↔ pr v u = 1 :=
      ⟨fun h => Wr.ext (funext h) h0, fun h i => by rw [h]; rfl⟩
    simp [this]
  · have : pr v u ≠ 1 := fun h => h0 (by rw [h]; rfl)
    simp [h0, this]

end average

/-! ### the generating multisets -/

/-- `t`, `t⁻¹` and `w` copies of `s` -/
def sw (w : ℕ) : Multiset G := t ::ₘ t⁻¹ ::ₘ Multiset.replicate w s

variable [DecidableEq G]

lemma sw_mem (w : ℕ) (a : sw w) : a.1 = t ∨ a.1 = t⁻¹ ∨ a.1 = s := by
  have h : ∀ g ∈ sw w, g = t ∨ g = t⁻¹ ∨ g = s := fun g hg => by
    rw [sw, Multiset.mem_cons, Multiset.mem_cons] at hg
    exact hg.imp_right (Or.imp_right Multiset.eq_of_mem_replicate)
  exact h _ Multiset.coe_mem

lemma sw_sum (w : ℕ) (φ : G → ℤ) : ∑ a : sw w, φ a.1 = φ t + φ t⁻¹ + w * φ s := by
  have : ∑ a : sw w, φ a.1 = ((sw w).map φ).sum := congrArg Multiset.sum (Multiset.map_univ (sw w) φ)
  rw [this]
  simp [sw, add_assoc]

/-- The matrix element depends only on the signs at the sites `|x| ≤ N`, if `n ≤ 2 N + 2`. -/
theorem ent_window (w : ℕ) {n N : ℕ} (hn : n ≤ 2 * N + 2) {ε ε' : ℤ → ℤˣ} (h : ∀ x : ℤ, |x| ≤ N → ε x = ε' x) :
    ent w ε n = ent w ε' n := by
  classical
  exact window_aux (sw_mem w) (sw_sum w) hn h

/-- **The reduction identity**, for `w` spellings of the switch. -/
theorem reduction (w : ℕ) {n N : ℕ} (hn : n ≤ 2 * N + 2) (η : ℤ → ℤˣ) :
    2 ^ (2 * N + 1) * (HS.cogrowthM (sw w) n : ℤ) = ∑ σ : Icc (-(N : ℤ)) N → ℤˣ, ent w (patch N η σ) n := by
  rw [average_aux (sw_mem w) (sw_sum w) hn η, HS.cogrowthM]
  rfl

theorem sw_odd (w : ℕ) {n : ℕ} (hn : Odd n) : HS.cogrowthM (sw w) n = 0 := by
  rw [HS.cogrowthM, Fintype.card_eq_zero_iff]
  exact ⟨fun u => Nat.not_even_iff_odd.2 hn (even_of_one (v := fun a : sw w => a.1) (sw_mem w) u.1 u.2)⟩

/-- `{s, t, t⁻¹}`, a set of 3 elements -/
def st3 : Finset G := {s, t, t⁻¹}
/-- `{s, s⁻¹, t, t⁻¹}`, a multiset of 4 letters (`s⁻¹ = s`) -/
def st4 : Multiset G := {s, s⁻¹, t, t⁻¹}

omit [DecidableEq G] in
lemma s_ne_t : s ≠ t := fun h => by simpa [s, t, delta, up] using congrArg Wr.pos h
omit [DecidableEq G] in
lemma s_ne_t_inv : s ≠ t⁻¹ := fun h => by simpa [s, t, delta, up] using congrArg Wr.pos h
omit [DecidableEq G] in
lemma t_ne_t_inv : t ≠ t⁻¹ := fun h => by
  have := congrArg Wr.pos h
  simp [t, up] at this

theorem card_st3 : st3.card = 3 := by
  rw [st3, card_insert_of_notMem (by simp [s_ne_t, s_ne_t_inv]), card_pair t_ne_t_inv]
omit [DecidableEq G] in
theorem card_st4 : Multiset.card st4 = 4 := rfl

lemma st4_eq : st4 = sw 2 := by
  rw [st4, s_inv]
  ext g
  simp only [sw, Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton, Multiset.count_replicate,
    eq_comm (a := s)]
  split_ifs <;> omega

lemma st3_mem (a : st3) : a.1 = t ∨ a.1 = t⁻¹ ∨ a.1 = s := by
  have h := a.2
  simp only [st3, mem_insert, mem_singleton] at h
  tauto

lemma st3_sum (φ : G → ℤ) : ∑ a : st3, φ a.1 = φ t + φ t⁻¹ + (1 : ℕ) * φ s := by
  rw [sum_coe_sort st3 φ, st3, sum_insert (by simp [s_ne_t, s_ne_t_inv]), sum_pair t_ne_t_inv]
  push_cast; ring

/-- **The reduction lemma of the note, st3.**  `a(n)` is the average of `⟨0|(Δ + ε)ⁿ|0⟩` over the signs at the sites `|x| ≤ N`, for every
`N ≥ (n - 2) / 2` and every choice `η` of the other signs. -/
theorem reduction_st3 {n N : ℕ} (hn : n ≤ 2 * N + 2) (η : ℤ → ℤˣ) :
    (cogrowth st3 n : ℚ) =
      (∑ σ : Icc (-(N : ℤ)) N → ℤˣ, (ent 1 (patch N η σ) n : ℚ)) / 2 ^ (2 * N + 1) := by
  have h : ∑ σ, ent 1 (patch N η σ) n = 2 ^ (2 * N + 1) * (cogrowth st3 n : ℤ) := by
    rw [average_aux st3_mem st3_sum hn η, cogrowth]
    rfl
  rw [eq_div_iff (by positivity), mul_comm]
  exact_mod_cast h.symm

/-- **The reduction lemma of the note, st4.**  The same with `Δ + 2 ε`. -/
theorem reduction_st4 {n N : ℕ} (hn : n ≤ 2 * N + 2) (η : ℤ → ℤˣ) :
    (HS.cogrowthM st4 n : ℚ) =
      (∑ σ : Icc (-(N : ℤ)) N → ℤˣ, (ent 2 (patch N η σ) n : ℚ)) / 2 ^ (2 * N + 1) := by
  rw [eq_div_iff (by positivity), mul_comm, st4_eq]
  exact_mod_cast reduction 2 hn η

theorem st3_odd {n : ℕ} (hn : Odd n) : cogrowth st3 n = 0 := by
  rw [cogrowth, Fintype.card_eq_zero_iff]
  exact ⟨fun u => Nat.not_even_iff_odd.2 hn (even_of_one (v := fun a : st3 => a.1) st3_mem u.1 u.2)⟩

theorem st4_odd {n : ℕ} (hn : Odd n) : HS.cogrowthM st4 n = 0 := by rw [st4_eq]; exact sw_odd 2 hn

end

end LP3

#print axioms LP3.ent_window
#print axioms LP3.reduction
#print axioms LP3.reduction_st3
#print axioms LP3.reduction_st4
#print axioms LP3.st3_odd
#print axioms LP3.st4_odd
#print axioms LP3.card_st3
#print axioms LP3.card_st4
