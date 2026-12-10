/-
M3Port/PowerSeries.lean
=======================
thm:M3prime (paper2b app:M3prime) as an identity of Mathlib power series in `ℤ[y][[x]]`
(`PowerSeries (Polynomial ℤ)`), and its specialisation `U = W(x, x²)` in `ℤ[[x]]`.

* `count n m` : the number of group elements (`SameElt`-classes of `EltBridge.Elt`) with
  `CorrectedSpan.lRTrue = n`, `CorrectedSpan.cTrue = m`, as `Nat.card` of a quotient type.
* `elementSeries` : `Σ_n (Σ_m count n m · y^m) x^n`.  Each `x^n`-coefficient is a polynomial
  because `cTrue ≤ lRTrue + 1` (`M3.Elt.conv_a`, `../M3Conv.lean`, transported by `ofE`);
  `coeff_elementSeries` certifies that its `[x^n y^m]` is `count n m` for EVERY `m`.
* `m3Series` : the same construction from M3's `W_+ + W_- + W_0 : ℕ → ℕ → ℤ`;
  `coeff_m3Series` certifies `[x^n y^m] = (W_+ + W_- + W_0) n m` for every `m`.
* `elementSeries_eq_m3Series` : the two power series are equal.
* `U = W(x, x²)` is in `M3Port/PowerSeriesU.lean`.

No sorry, no native_decide, no axioms.
-/
import M3Port.Transport
import M3Conv
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Polynomial.Coeff

namespace M3Port

open EltBridge

/-! ### Counting `SameElt`-classes -/

/-- `SameElt` on the elements satisfying `P`. -/
def sameSetoid (P : Elt → Prop) : Setoid {g : Elt // P g} where
  r a b := Elt.SameElt a.1 b.1
  iseqv := ⟨fun a => Elt.SameElt.refl a.1, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

/-- The group elements satisfying `P`: `SameElt`-classes of `Elt` terms satisfying `P`. -/
abbrev Cls (P : Elt → Prop) : Type := Quotient (sameSetoid P)

/-- A list of pairwise distinct representatives covering every element satisfying `P` has
length the number of such elements. -/
theorem card_cls (P : Elt → Prop) (gs : List Elt) (hval : ∀ g, g ∈ gs → P g)
    (hcov : ∀ g, P g → ∃ g', g' ∈ gs ∧ Elt.SameElt g' g)
    (hpw : gs.Pairwise (fun a b => ¬ Elt.SameElt a b)) :
    Nat.card (Cls P) = gs.length := by
  let f : Fin gs.length → Cls P := fun i =>
    Quotient.mk (sameSetoid P) ⟨gs.get i, hval _ (List.get_mem gs i)⟩
  have hinj : Function.Injective f := by
    intro i j hij
    have hs : Elt.SameElt (gs.get i) (gs.get j) := Quotient.exact hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact (List.pairwise_iff_get.1 hpw i j h) hs
    · exact (List.pairwise_iff_get.1 hpw j i h) hs.symm
  have hsurj : Function.Surjective f := by
    intro q
    induction q using Quotient.inductionOn with
    | h a =>
      obtain ⟨g', hg', hs⟩ := hcov a.1 a.2
      obtain ⟨i, rfl⟩ := List.get_of_mem hg'
      exact ⟨i, Quotient.sound hs⟩
  rw [← Nat.card_eq_of_bijective f ⟨hinj, hsurj⟩, Nat.card_eq_fintype_card, Fintype.card_fin]

/-! ### The weight-`(n, m)` count -/

/-- M3's coefficient array `W_+ + W_- + W_0`. -/
noncomputable def W : ℕ → ℕ → ℤ :=
  M3.add (M3.add (M3.Wp M3.Pc) (M3.Wm M3.Pc)) (M3.W0 M3.Pc)

/-- The number of group elements with corrected length `n` and corrected defect `m`. -/
noncomputable def count (n m : ℕ) : ℕ :=
  Nat.card (Cls (fun g => CorrectedSpan.lRTrue g = n ∧ CorrectedSpan.cTrue g = m))

/-- lem:conv(a), transported: `cTrue ≤ lRTrue + 1`. -/
theorem cTrue_le (g : Elt) : CorrectedSpan.cTrue g ≤ CorrectedSpan.lRTrue g + 1 := by
  have h := (M3.Elt.conv_a (ofE g)).2.2.2.2
  rwa [lRTrue_ofE, cTrue_ofE] at h

/-- thm:M3prime, counting form. -/
theorem count_eq (n m : ℕ) : (count n m : ℤ) = W n m := by
  obtain ⟨gs, hlen, hval, hcov, hpw⟩ := M3prime_exists_correctedSpan n m
  unfold count W
  rw [card_cls _ gs (fun g hg => hval g hg) (fun g hg => hcov g hg.1 hg.2) hpw]
  exact hlen

theorem count_eq_zero {n m : ℕ} (h : n + 2 ≤ m) : count n m = 0 := by
  unfold count
  rw [card_cls _ [] (fun _ hg => by simp at hg) ?_ List.Pairwise.nil]
  · rfl
  · intro g hg
    have := cTrue_le g
    omega

theorem W_eq_zero {n m : ℕ} (h : n + 2 ≤ m) : W n m = 0 := by
  rw [← count_eq, count_eq_zero h]; rfl

/-! ### The power series -/

open Polynomial in
/-- `Σ_{m < n+2} f n m · y^m`. -/
noncomputable def ySum (f : ℕ → ℕ → ℤ) (n : ℕ) : Polynomial ℤ :=
  ∑ m ∈ Finset.range (n + 2), C (f n m) * X ^ m

theorem ySum_coeff (f : ℕ → ℕ → ℤ) (hf : ∀ n m, n + 2 ≤ m → f n m = 0) (n m : ℕ) :
    (ySum f n).coeff m = f n m := by
  unfold ySum
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [hf n m (by simp at h; omega)]

/-- **The element series** `Σ_{n,m} #{g : lRTrue g = n, cTrue g = m} x^n y^m ∈ ℤ[y][[x]]`. -/
noncomputable def elementSeries : PowerSeries (Polynomial ℤ) :=
  PowerSeries.mk (ySum (fun n m => (count n m : ℤ)))

/-- **M3's series** `W_+ + W_- + W_0 ∈ ℤ[y][[x]]`. -/
noncomputable def m3Series : PowerSeries (Polynomial ℤ) :=
  PowerSeries.mk (ySum W)

theorem coeff_elementSeries (n m : ℕ) :
    (PowerSeries.coeff n elementSeries).coeff m = (count n m : ℤ) := by
  unfold elementSeries
  rw [PowerSeries.coeff_mk]
  exact ySum_coeff _ (fun n m h => by rw [count_eq_zero h]; rfl) n m

theorem coeff_m3Series (n m : ℕ) :
    (PowerSeries.coeff n m3Series).coeff m = W n m := by
  unfold m3Series
  rw [PowerSeries.coeff_mk]
  exact ySum_coeff _ (fun _ _ h => W_eq_zero h) n m

/-- **thm:M3prime as a power-series identity in `ℤ[y][[x]]`.** -/
theorem elementSeries_eq_m3Series : elementSeries = m3Series := by
  ext n m
  rw [coeff_elementSeries, coeff_m3Series, count_eq]

end M3Port

#print axioms M3Port.card_cls
#print axioms M3Port.cTrue_le
#print axioms M3Port.count_eq
#print axioms M3Port.elementSeries_eq_m3Series
#print axioms M3Port.coeff_elementSeries
#print axioms M3Port.coeff_m3Series
