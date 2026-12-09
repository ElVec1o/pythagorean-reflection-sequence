/-
BodartAutoSeries.lean  --  Mathlib-free (Lean core v4.13.0).  Imports BodartRatAlg.

The transfer-matrix step of Theorem thm:B (ii) of lamplighter_q35.tex, in the generality
needed there: a finite list of states S = [s_0, …, s_{k-1}], a transition function δ on
letters b ∈ {0,1} with letter weights wt(b) ≥ 1, and series F_s (s ∈ S) satisfying

    F_{s_i} = E_{s_i} + Σ_{b} Σ_{j<k, δ(s_j,b) = s_i} x^{wt b} F_{s_j}       (i < k)

with E_s rational.  Then every F_{s_i} is rational (`auto_rat`), with the explicit degree
bound `bnd k (DE + wt 0 + wt 1)`.  This is the statement "the weighted series of a finite
automaton is rational": F_s(n) counts weighted paths ending in s, and the system above is
the "last letter" recursion.  It is reduced to `BodartRatAlg.linsys`.
-/
import BodartRatAlg

namespace BodartAuto
open BodartRational BodartRatAlg

theorem conv_zero_left (f : Nat → Int) (n : Nat) : conv (fun _ => 0) f n = 0 := by
  rw [conv_comm]; exact conv_zero_right f n

/-- one transition term: x^{wt b} F_{s_j} if δ(s_j, b) = t -/
def trm {σ : Type} [DecidableEq σ] (S : List σ) (d : σ) (delta : σ → Bool → σ) (wt : Bool → Nat)
    (F : σ → Nat → Int) (t : σ) (b : Bool) (j n : Nat) : Int :=
  if delta (S.getD j d) b = t ∧ wt b ≤ n then F (S.getD j d) (n - wt b) else 0

theorem auto_rat {σ : Type} [DecidableEq σ] (S : List σ) (d : σ) (delta : σ → Bool → σ)
    (wt : Bool → Nat) (hwt : ∀ b, 1 ≤ wt b) (F E : σ → Nat → Int) (DE : Nat)
    (hE : ∀ i, i < S.length → IsRatDeg (E (S.getD i d)) DE)
    (hrec : ∀ i, i < S.length → ∀ n, F (S.getD i d) n = E (S.getD i d) n +
      fsum (fun j => trm S d delta wt F (S.getD i d) false j n +
        trm S d delta wt F (S.getD i d) true j n) S.length) :
    ∀ i, i < S.length → IsRatDeg (F (S.getD i d)) (bnd S.length (DE + (wt false + wt true))) := by
  let k := S.length
  let tr : Nat → Nat → Bool → Nat → Int := fun i j b n =>
    if delta (S.getD j d) b = S.getD i d then mono (wt b) n else 0
  let A : Nat → Nat → Nat → Int := fun i j n =>
    (if i = j then mono 0 n else 0) - (tr i j false n + tr i j true n)
  have hconv_tr : ∀ i j b n, conv (tr i j b) (F (S.getD j d)) n = trm S d delta wt F (S.getD i d) b j n := by
    intro i j b n
    unfold trm
    by_cases h : delta (S.getD j d) b = S.getD i d
    · have e : ∀ m, tr i j b m = mono (wt b) m := fun m => by simp only [tr, if_pos h]
      rw [conv_congr_left _ e, conv_mono_left]
      by_cases hw : wt b ≤ n
      · rw [if_pos hw, if_pos ⟨h, hw⟩]
      · rw [if_neg hw, if_neg (fun hh => hw hh.2)]
    · have e : ∀ m, tr i j b m = 0 := fun m => by simp only [tr, if_neg h]
      rw [conv_congr_left _ e, conv_zero_left, if_neg (fun hh => h hh.1)]
  have hconvA : ∀ i j n, conv (A i j) (F (S.getD j d)) n =
      (if i = j then F (S.getD j d) n else 0) -
      (trm S d delta wt F (S.getD i d) false j n + trm S d delta wt F (S.getD i d) true j n) := by
    intro i j n
    show conv (fun n => (if i = j then mono 0 n else 0) - (tr i j false n + tr i j true n)) _ n = _
    rw [conv_sub_left, conv_add_left, hconv_tr, hconv_tr]
    congr 1
    by_cases h : i = j
    · rw [if_pos h, conv_congr_left _ (fun m => if_pos h), conv_one_left]
    · rw [if_neg h, conv_congr_left _ (fun m => if_neg h), conv_zero_left]
  have hA : ∀ i j, i < k → j < k → IsRatDeg (A i j) (DE + (wt false + wt true)) := by
    intro i j _ _
    apply isRatDeg_poly
    intro m hm
    simp only [A, tr, mono]
    have h1 : m ≠ wt false := by omega
    have h2 : m ≠ wt true := by omega
    have h3 : m ≠ 0 := by omega
    simp [h1, h2, h3]
  have hE' : ∀ i, i < k → IsRatDeg (E (S.getD i d)) (DE + (wt false + wt true)) :=
    fun i hi => isRatDeg_le (hE i hi) (by omega)
  have h0 : ∀ i j b, tr i j b 0 = 0 := by
    intro i j b
    simp only [tr, mono]
    have := hwt b
    split
    · rw [if_neg (by omega)]
    · rfl
  have hoff : ∀ i j, i < k → j < k → i ≠ j → A i j 0 = 0 := by
    intro i j _ _ hij
    show (if i = j then mono 0 0 else 0) - (tr i j false 0 + tr i j true 0) = 0
    rw [if_neg hij, h0, h0]; rfl
  have hdiag : ∀ i, i < k → A i i 0 ≠ 0 := by
    intro i _
    show (if i = i then mono 0 0 else 0) - (tr i i false 0 + tr i i true 0) ≠ 0
    rw [if_pos rfl, h0, h0]; decide
  have hsys : ∀ i, i < k → ∀ n, fsum (fun j => conv (A i j) (F (S.getD j d)) n) k = E (S.getD i d) n := by
    intro i hi n
    rw [fsum_congr (fun j _ => hconvA i j n), fsum_sub]
    have hs : fsum (fun j => if i = j then F (S.getD j d) n else 0) k = F (S.getD i d) n := by
      rw [fsum_congr (g := fun j => if i = j then F (S.getD j d) n else 0)
        (h := fun j => if j = i then F (S.getD i d) n else 0) (fun j _ => by
          by_cases h : j = i
          · subst h; simp
          · show (if i = j then _ else _) = (if j = i then _ else _)
            rw [if_neg (Ne.symm h), if_neg h]), fsum_single, if_pos hi]
    rw [hs, hrec i hi n]
    exact Int.add_sub_cancel _ _
  exact linsys k (DE + (wt false + wt true)) A (fun i => E (S.getD i d)) (fun j => F (S.getD j d))
    hA hE' hoff hdiag hsys

end BodartAuto
