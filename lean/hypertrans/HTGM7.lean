import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# HTGM7: locally finite sums of power series over an arbitrary index type

`psum t = ∑_i t_i` for a family `t : ι → R⟦X⟧` in which every coefficient is nonzero for finitely many `i` only
(`LF t`); defined coefficientwise with `finsum`.  No topology.  Rules: linearity, reindexing along a bijection or an
injection, Fubini, a single term, finite index types, counting (`coeff_psum_pow`), sums over `ℤ` folded to `ℕ`
(`coeff_psum_int`), and the local equation of the kernel `K = [x^{|p-a|}]` (`Kloc`):
`x (K v)_{p+1} + x (K v)_{p-1} + (1 - x²) v_p = (1 + x²) (K v)_p`.
-/

namespace HTGM

open PowerSeries

noncomputable section

variable {R : Type*} [CommRing R] {ι ι' : Type*}

/-- locally finite: every coefficient vanishes for all but finitely many indices -/
def LF (t : ι → R⟦X⟧) : Prop := ∀ n, {i | coeff n (t i) ≠ 0}.Finite

/-- the sum of a locally finite family -/
def psum (t : ι → R⟦X⟧) : R⟦X⟧ := PowerSeries.mk fun n => ∑ᶠ i, coeff n (t i)

lemma coeff_psum (t : ι → R⟦X⟧) (n : ℕ) : coeff n (psum t) = ∑ᶠ i, coeff n (t i) := coeff_mk _ _

lemma psum_congr {t u : ι → R⟦X⟧} (h : ∀ i, t i = u i) : psum t = psum u := congrArg psum (funext h)

lemma LF.add {t u : ι → R⟦X⟧} (ht : LF t) (hu : LF u) : LF fun i => t i + u i := fun n =>
  ((ht n).union (hu n)).subset (fun i hi => by
    by_contra hcon
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hcon
    exact hi (by rw [map_add, hcon.1, hcon.2, add_zero]))

lemma psum_add {t u : ι → R⟦X⟧} (ht : LF t) (hu : LF u) : psum (fun i => t i + u i) = psum t + psum u := by
  ext n
  simp only [coeff_psum, map_add]
  exact finsum_add_distrib (ht n) (hu n)

lemma LF.mul_left {t : ι → R⟦X⟧} (ht : LF t) (c : R⟦X⟧) : LF fun i => c * t i := fun n =>
  ((Finset.range (n + 1)).finite_toSet.biUnion (fun b _ => ht b)).subset (fun i hi => by
    by_contra hcon
    apply hi
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp' := Finset.antidiagonal.fst_le hp
    have : coeff p.2 (t i) = 0 := by
      by_contra h
      apply hcon
      simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_range, Set.mem_setOf_eq]
      exact ⟨p.2, by have := Finset.mem_antidiagonal.1 hp; omega, h⟩
    rw [this, mul_zero])

lemma psum_mul_left {t : ι → R⟦X⟧} (ht : LF t) (c : R⟦X⟧) : psum (fun i => c * t i) = c * psum t := by
  ext n
  simp only [coeff_psum, coeff_mul]
  rw [finsum_sum_comm (Finset.antidiagonal n) (fun i p => coeff p.1 c * coeff p.2 (t i))
    (fun p _ => (ht p.2).subset (fun i hi => right_ne_zero_of_mul (Function.mem_support.1 hi)))]
  exact Finset.sum_congr rfl fun p _ => (mul_finsum' _ _ (ht p.2)).symm

lemma psum_mul_right {t : ι → R⟦X⟧} (ht : LF t) (c : R⟦X⟧) : psum (fun i => t i * c) = psum t * c := by
  rw [mul_comm, ← psum_mul_left ht]
  exact psum_congr fun i => mul_comm _ _

lemma psum_equiv (e : ι ≃ ι') (t : ι' → R⟦X⟧) : psum (fun i => t (e i)) = psum t := by
  ext n
  simp only [coeff_psum]
  exact finsum_comp_equiv e (f := fun i => coeff n (t i))

/-- reindexing along an injection whose range contains the support -/
lemma psum_emb {t : ι → R⟦X⟧} (e : ι' → ι) (he : Function.Injective e)
    (h0 : ∀ i, i ∉ Set.range e → t i = 0) : psum (fun j => t (e j)) = psum t := by
  ext n
  simp only [coeff_psum]
  calc ∑ᶠ j, coeff n (t (e j)) = ∑ᶠ i ∈ Set.range e, coeff n (t i) :=
        (finsum_mem_range (f := fun i => coeff n (t i)) he).symm
    _ = ∑ᶠ i ∈ Set.univ, coeff n (t i) := finsum_mem_inter_support_eq' _ _ _ (fun x hx =>
        ⟨fun _ => trivial, fun _ => by
          by_contra hne
          exact hx (by show coeff n (t x) = 0; rw [h0 x hne, map_zero])⟩)
    _ = ∑ᶠ i, coeff n (t i) := finsum_mem_univ _

lemma LF.comp_injective {t : ι → R⟦X⟧} (ht : LF t) (e : ι' → ι) (he : Function.Injective e) :
    LF fun j => t (e j) := fun n => (ht n).preimage he.injOn

lemma LF.curry {t : ι × ι' → R⟦X⟧} (ht : LF t) (i : ι) : LF fun j => t (i, j) :=
  ht.comp_injective (fun j => (i, j)) (fun _ _ h => (Prod.mk.inj h).2)

lemma LF.curry_outer {t : ι × ι' → R⟦X⟧} (ht : LF t) : LF fun i => psum fun j => t (i, j) := fun n =>
  ((ht n).image Prod.fst).subset (fun i hi => by
    by_contra hcon
    apply hi
    rw [coeff_psum]
    exact finsum_eq_zero_of_forall_eq_zero (fun j => by
      by_contra h
      exact hcon ⟨(i, j), h, rfl⟩))

/-- Fubini -/
lemma psum_curry {t : ι × ι' → R⟦X⟧} (ht : LF t) : psum t = psum fun i => psum fun j => t (i, j) := by
  ext n
  simp only [coeff_psum]
  exact finsum_curry (fun ab => coeff n (t ab)) (ht n)

lemma psum_single {t : ι → R⟦X⟧} (i0 : ι) (h : ∀ i, i ≠ i0 → t i = 0) : psum t = t i0 := by
  ext n
  rw [coeff_psum]
  exact finsum_eq_single _ i0 (fun i hi => by rw [h i hi, map_zero])

lemma LF.single {t : ι → R⟦X⟧} (i0 : ι) (h : ∀ i, i ≠ i0 → t i = 0) : LF t := fun n =>
  (Set.finite_singleton i0).subset (fun i hi => by
    by_contra hne
    exact hi (by rw [h i hne, map_zero]))

lemma LF.of_finite [Finite ι] (t : ι → R⟦X⟧) : LF t := fun _ => Set.toFinite _

lemma psum_fintype [Fintype ι] (t : ι → R⟦X⟧) : psum t = ∑ i, t i := by
  ext n
  rw [coeff_psum, finsum_eq_sum_of_fintype, map_sum]

/-! ### Families `x^{d_i} c_i` -/

/-- sublevel sets are finite -/
def FB (d : ι → ℕ) : Prop := ∀ n, {i | d i ≤ n}.Finite

lemma LF_of_FB {d : ι → ℕ} (hd : FB d) (c : ι → R⟦X⟧) : LF fun i => X ^ d i * c i := fun n =>
  (hd n).subset (fun i hi => by
    by_contra hcon
    apply hi
    show coeff n (X ^ d i * c i) = 0
    rw [coeff_X_pow_mul', if_neg (show ¬ d i ≤ n from hcon)])

lemma LF_pow {d : ι → ℕ} (hd : FB d) : LF fun i => (X : R⟦X⟧) ^ d i := fun n =>
  (hd n).subset (fun i hi => by
    by_contra hcon
    apply hi
    rw [coeff_X_pow, if_neg (fun e => hcon (le_of_eq e.symm))])

lemma FB.of_le {d : ι → ℕ} {d' : ι' → ℕ} (hd : FB d) (f : ι' → ι) (hf : Function.Injective f) (c : ℕ)
    (h : ∀ j, d (f j) ≤ d' j + c) : FB d' := fun n =>
  ((hd (n + c)).preimage hf.injOn).subset (fun j hj => by
    have := h j
    have hj' : d' j ≤ n := hj
    show d (f j) ≤ n + c
    omega)

lemma FB_int (p : ℤ) : FB fun a : ℤ => (p - a).natAbs := fun n =>
  (Finset.Icc (p - n) (p + n)).finite_toSet.subset (fun a ha => by
    have ha' : (p - a).natAbs ≤ n := ha
    simp only [Finset.coe_Icc, Set.mem_Icc]
    omega)

/-- counting: the coefficients of `∑_i x^{d_i}` are the sizes of the fibres of `d` -/
lemma coeff_psum_pow {d : ι → ℕ} (hd : FB d) (n : ℕ) :
    coeff n (psum fun i => (X : R⟦X⟧) ^ d i) = (Nat.card {i // d i = n} : R) := by
  have hs : {i | d i = n}.Finite := (hd n).subset (fun i hi => le_of_eq hi)
  have hsub : (Function.support fun i => coeff n ((X : R⟦X⟧) ^ d i)) ⊆ ↑hs.toFinset := by
    intro i hi
    rw [Function.mem_support, coeff_X_pow] at hi
    have : d i = n := by
      by_contra h
      exact hi (if_neg (fun e => h e.symm))
    exact Finset.mem_coe.2 (hs.mem_toFinset.2 this)
  rw [coeff_psum, finsum_eq_sum_of_support_subset _ hsub,
    Finset.sum_congr rfl (fun i hi => by rw [coeff_X_pow, if_pos (hs.mem_toFinset.1 hi).symm]),
    Finset.sum_const, nsmul_one]
  show _ = ((Nat.card ↥{i | d i = n} : ℕ) : R)
  rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hs]

/-! ### Sums over `ℤ` -/

lemma sum_Icc_int (f : ℤ → R) (m : ℕ) : ∑ a ∈ Finset.Icc (-(m : ℤ)) m, f a =
    f 0 + ∑ k ∈ Finset.range m, (f ((k : ℤ) + 1) + f (-((k : ℤ) + 1))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) =
        insert ((m : ℤ) + 1) (insert (-((m : ℤ) + 1)) (Finset.Icc (-(m : ℤ)) m)) := by
      ext a
      simp only [Finset.mem_Icc, Finset.mem_insert]
      push_cast
      omega
    have h1 : (m : ℤ) + 1 ∉ insert (-((m : ℤ) + 1)) (Finset.Icc (-(m : ℤ)) m) := by
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h2 : -((m : ℤ) + 1) ∉ Finset.Icc (-(m : ℤ)) m := by
      simp only [Finset.mem_Icc]
      omega
    rw [e, Finset.sum_insert h1, Finset.sum_insert h2, ih, Finset.sum_range_succ]
    ring

/-- a sum over `ℤ` of terms divisible by `x^{|a|}`, folded to `ℕ` -/
lemma coeff_psum_int {t : ℤ → R⟦X⟧} (ht : ∀ a, X ^ a.natAbs ∣ t a) (n : ℕ) :
    coeff n (psum t) = coeff n (t 0) +
      ∑ k ∈ Finset.range (n + 1), (coeff n (t ((k : ℤ) + 1)) + coeff n (t (-((k : ℤ) + 1)))) := by
  have hsub : (Function.support fun a => coeff n (t a)) ⊆
      ↑(Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ)) := by
    intro a ha
    rw [Function.mem_support] at ha
    have : a.natAbs ≤ n := by
      by_contra h
      exact ha (X_pow_dvd_iff.1 (ht a) n (by omega))
    simp only [Finset.coe_Icc, Set.mem_Icc]
    push_cast
    omega
  rw [coeff_psum, finsum_eq_sum_of_support_subset _ hsub, sum_Icc_int]

/-! ### The kernel `K = [x^{|p - a|}]` -/

/-- `(K v)_p = ∑_a x^{|p-a|} v_a` -/
def Kc (v : ℤ → R⟦X⟧) (p : ℤ) : R⟦X⟧ := psum fun a => X ^ (p - a).natAbs * v a

lemma LF_Kc (v : ℤ → R⟦X⟧) (p : ℤ) : LF fun a => X ^ (p - a).natAbs * v a := LF_of_FB (FB_int p) v

/-- `K⁻¹ = (1-q)⁻¹ tridiag(-x, 1+q, -x)`, as a local equation -/
theorem Kloc (v : ℤ → R⟦X⟧) (p : ℤ) :
    X * (Kc v (p + 1) + Kc v (p - 1)) + (1 - X ^ 2) * v p = (1 + X ^ 2) * Kc v p := by
  have hterm : ∀ a : ℤ, (X * (X ^ (p + 1 - a).natAbs * v a) + X * (X ^ (p - 1 - a).natAbs * v a)) +
      (1 - X ^ 2) * (if a = p then v a else 0) = (1 + X ^ 2) * (X ^ (p - a).natAbs * v a) := by
    intro a
    rcases lt_trichotomy a p with h | h | h
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, (p - a).natAbs = m + 1 := ⟨(p - a).natAbs - 1, by omega⟩
      rw [if_neg (by omega), show (p + 1 - a).natAbs = m + 2 by omega,
        show (p - 1 - a).natAbs = m by omega, hm]
      ring
    · subst h
      rw [if_pos rfl, show (a + 1 - a).natAbs = 1 by omega, show (a - 1 - a).natAbs = 1 by omega,
        show (a - a).natAbs = 0 by omega]
      ring
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, (p - a).natAbs = m + 1 := ⟨(p - a).natAbs - 1, by omega⟩
      rw [if_neg (by omega), show (p + 1 - a).natAbs = m by omega,
        show (p - 1 - a).natAbs = m + 2 by omega, hm]
      ring
  have h1 := LF_Kc v (p + 1)
  have h2 := LF_Kc v (p - 1)
  have h3 : LF fun a : ℤ => (1 - X ^ 2) * (if a = p then v a else 0) :=
    LF.single p (fun a ha => by rw [if_neg ha, mul_zero])
  have e3 : psum (fun a : ℤ => (1 - X ^ 2) * (if a = p then v a else 0)) = (1 - X ^ 2) * v p := by
    rw [psum_single p (fun a ha => by rw [if_neg ha, mul_zero]), if_pos rfl]
  have := psum_congr hterm
  rw [psum_add ((h1.mul_left X).add (h2.mul_left X)) h3, psum_add (h1.mul_left X) (h2.mul_left X),
    psum_mul_left h1, psum_mul_left h2, e3, psum_mul_left (LF_Kc v p)] at this
  unfold Kc
  linear_combination this

end

end HTGM

#print axioms HTGM.psum_mul_left
#print axioms HTGM.psum_curry
#print axioms HTGM.psum_emb
#print axioms HTGM.coeff_psum_pow
#print axioms HTGM.coeff_psum_int
#print axioms HTGM.Kloc
