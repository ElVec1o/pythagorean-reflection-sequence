import HTUN4
import HTParity
import HTProd

/-!
# HTUN5: differentially algebraic series, the closed system at `a`, products and Lambert series

`DA f` is `¬ Hypertranscendental f`.  A finite set `s` of series with `dq x` algebraic over
`K[x][s]` for every `x ∈ s` is *closed*; everything algebraic over a closed set is `DA`.
-/

namespace HT.UN

open PowerSeries Finset

noncomputable section

section DA

variable {K : Type} [Field K] [CharZero K]

local notation "𝔸" => PowerSeries K

def DA (f : 𝔸) : Prop := ¬ HT.Hypertranscendental f

theorem DA.of_closed {s : Set 𝔸} (hs : s.Finite) (hd : ∀ x ∈ s, HT.Cl s (HT.dq x)) {f : 𝔸}
    (hf : HT.Cl s f) : DA f := by
  intro h
  exact HT.not_indep hs (fun j => HT.Cl.dq_iter hd hf j) ((HT.ht_iff f).1 h)

theorem DA.exists_closed {f : 𝔸} (h : DA f) :
    ∃ s : Set 𝔸, s.Finite ∧ (∀ x ∈ s, HT.Cl s (HT.dq x)) ∧ HT.Cl s f := by
  unfold DA at h
  exact HT.exists_finite_closed h

theorem Cl.sub {s : Set 𝔸} {y z : 𝔸} (h : HT.Cl s y) (h' : HT.Cl s z) : HT.Cl s (y - z) :=
  IsAlgebraic.sub h h'

theorem Cl.of_X_mul {s : Set 𝔸} {f : 𝔸} (h : HT.Cl s (X * f)) : HT.Cl s f := by
  refine IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero PowerSeries.X_ne_zero) ?_ h
  have := HT.Cl.poly s (Polynomial.X : Polynomial K)
  rwa [Polynomial.coe_X] at this

theorem Cl.ofNat (s : Set 𝔸) (n : ℕ) [n.AtLeastTwo] : HT.Cl s (OfNat.ofNat n : 𝔸) := by
  have := HT.Cl.of_adjoin (s := s) (y := ((OfNat.ofNat n : ℕ) : 𝔸)) (natCast_mem _ _)
  rwa [Nat.cast_ofNat] at this

theorem Cl.of_ofNat_mul {s : Set 𝔸} (n : ℕ) [n.AtLeastTwo] {f : 𝔸}
    (h : HT.Cl s ((OfNat.ofNat n : 𝔸) * f)) : HT.Cl s f := by
  refine IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero ?_) (Cl.ofNat s n) h
  exact Nat.cast_ne_zero.2 (by have := Nat.AtLeastTwo.prop (n := n); omega)

theorem DA.pair {f g : 𝔸} (hf : DA f) (hg : DA g) :
    ∃ s : Set 𝔸, s.Finite ∧ (∀ x ∈ s, HT.Cl s (HT.dq x)) ∧ HT.Cl s f ∧ HT.Cl s g := by
  obtain ⟨s, hs, hd, hfs⟩ := hf.exists_closed
  obtain ⟨t, ht, hdt, hgt⟩ := hg.exists_closed
  refine ⟨s ∪ t, hs.union ht, ?_, HT.Cl.mono Set.subset_union_left hfs,
    HT.Cl.mono Set.subset_union_right hgt⟩
  rintro x (hx | hx)
  · exact HT.Cl.mono Set.subset_union_left (hd x hx)
  · exact HT.Cl.mono Set.subset_union_right (hdt x hx)

theorem DA.sub {f g : 𝔸} (hf : DA f) (hg : DA g) : DA (f - g) := by
  obtain ⟨s, hs, hd, h1, h2⟩ := hf.pair hg
  exact DA.of_closed hs hd (h1.sub h2)

theorem DA.of_mul_left {f g : 𝔸} (hf : DA f) (h0 : f ≠ 0) (hfg : DA (f * g)) : DA g := by
  obtain ⟨s, hs, hd, h1, h2⟩ := hf.pair hfg
  exact DA.of_closed hs hd (IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero h0) h1 h2)

theorem DA.of_sq {f : 𝔸} (h : DA (f ^ 2)) : DA f := by
  obtain ⟨s, hs, hd, h1⟩ := h.exists_closed
  exact DA.of_closed hs hd (IsAlgebraic.of_pow (by norm_num) h1)

theorem DA.one : DA (1 : 𝔸) := by
  refine DA.of_closed (s := ∅) Set.finite_empty (by simp) ?_
  have := HT.Cl.poly (∅ : Set 𝔸) (1 : Polynomial K)
  simpa using this

theorem DA.of_logDeriv {f x : 𝔸} (h0 : f ≠ 0) (hx : DA x) (h : X * HT.dq f = x * f) : DA f := by
  obtain ⟨s, hs, hd, hxs⟩ := hx.exists_closed
  have hs' : (insert f s).Finite := hs.insert f
  have hsub : s ⊆ insert f s := Set.subset_insert f s
  refine DA.of_closed hs' ?_ (HT.Cl.of_mem (Set.mem_insert f s))
  intro y hy
  rcases hy with rfl | hy
  · refine Cl.of_X_mul ?_
    rw [h]
    exact (HT.Cl.mono hsub hxs).mul (HT.Cl.of_mem (Set.mem_insert _ s))
  · exact HT.Cl.mono hsub (hd y hy)

theorem DA.inv {f : 𝔸} (hf : DA f) (h0 : constantCoeff f ≠ 0) : DA f⁻¹ := by
  refine DA.of_mul_left hf (fun h => h0 (by rw [h]; simp)) ?_
  rw [PowerSeries.mul_inv_cancel _ h0]
  exact DA.one

theorem Cl.one (s : Set 𝔸) : HT.Cl s (1 : 𝔸) := by
  have := HT.Cl.poly s (1 : Polynomial K)
  simpa using this

theorem Cl.C (s : Set 𝔸) (c : K) : HT.Cl s (PowerSeries.C c : 𝔸) := by
  have := HT.Cl.poly s (Polynomial.C c)
  rwa [Polynomial.coe_C] at this

theorem Cl.dq_of_Dq {s : Set 𝔸} {x : 𝔸} (h : HT.Cl s (Dq x)) : HT.Cl s (HT.dq x) :=
  Cl.of_X_mul h

end DA

attribute [local irreducible] Ss Cs Gs Hs Xs C2k

/-! ### the closed set at `a` -/

section S5

variable {K : Type} [Field K] [CharZero K] (a : K) (h0 : a ≠ 0) (h1 : a ≠ 1)

local notation "𝔸" => PowerSeries K

/-- the five series -/
def S5 : Set 𝔸 := {Ss (pK a h0 h1), Cs (pK a h0 h1), C2k a h0 h1, Gs K, Hs K}

theorem S5_finite : (S5 a h0 h1).Finite := by
  unfold S5
  exact Set.toFinite _

macro "cl_tac" : tactic =>
  `(tactic| repeat' first
    | with_reducible apply Cl.sub
    | with_reducible apply HT.Cl.add
    | with_reducible apply HT.Cl.mul
    | with_reducible apply HT.Cl.pow
    | with_reducible apply Cl.ofNat
    | with_reducible apply Cl.one
    | with_reducible apply Cl.C
    | (apply HT.Cl.of_mem; simp [S5]))

theorem S5_closed : ∀ x ∈ S5 a h0 h1, HT.Cl (S5 a h0 h1) (HT.dq x) := by
  intro x hx
  simp only [S5, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · refine Cl.dq_of_Dq (Cl.of_ofNat_mul 2 ?_)
    rw [D1k]; cl_tac
  · refine Cl.dq_of_Dq (Cl.of_ofNat_mul 2 ?_)
    rw [D2k]; cl_tac
  · refine Cl.dq_of_Dq (Cl.of_ofNat_mul 2 ?_)
    rw [D3k]; cl_tac
  · refine Cl.dq_of_Dq ?_
    rw [D4k]; cl_tac
  · refine Cl.dq_of_Dq (Cl.of_ofNat_mul 4 ?_)
    rw [D5k (a := a) (h0 := h0) (h1 := h1)]; cl_tac

theorem DA.of_S5 {f : 𝔸} (h : HT.Cl (S5 a h0 h1) f) : DA f :=
  DA.of_closed (S5_finite a h0 h1) (S5_closed a h0 h1) h

theorem DA_Ss : DA (Ss (pK a h0 h1)) := DA.of_S5 a h0 h1 (by cl_tac)

theorem DA_Xs : DA (Xs (pK a h0 h1)) := by
  refine DA.of_S5 a h0 h1 (Cl.of_ofNat_mul 2 ?_)
  have h := I1 (pK a h0 h1)
  have : 2 * Xs (pK a h0 h1) = PowerSeries.C ((pK a h0 h1).c0 ^ 2)
      + (Cs (pK a h0 h1) - PowerSeries.C (pK a h0 h1).c1) - Ss (pK a h0 h1) ^ 2 - 2 * Gs K := by
    linear_combination h
  rw [this]; cl_tac

end S5

end

end HT.UN
