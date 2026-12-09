/-
BodartThmC.lean  --  Mathlib-free (Lean core v4.13.0).

lamplighter_q35.tex: Theorem thm:C, Corollary cor:sparse, and the "in particular" clause of
Corollary cor:ball.  All three are CONDITIONAL; the hypotheses are explicit arguments:

  * `thmC`: the paper's hypothesis "J eventually periodic" is used only through Theorem thm:B
    (R_J rational).  Here it is replaced by the hypothesis `hJ : IsRatDeg (R_J) DJ`.
    Everything else (Lemma lem:local, injectivity, the uniqueness of rational series) is proved.
  * `cor_sparse`: the paper's Φ ≥ F, with F defined via Theorem thm:B, is the hypothesis
    `hΦ : ∀ k, IsRatDeg (R_{I ∩ [-k,k]}) (Φ k)` (only needed for the truncations of I).
    Conclusion: R_I is not rational.
  * `ball_rat_iff`: Γ_G rational ⟺ R_I rational, given `hL`: the lamplighter ball series is
    rational (Johnson [J]; not formalised).
  * `cor_sparse_ball`: combining the two: the ball series of G_I is not rational.

Series are coefficient sequences Nat → Int; `IsRat` / `IsRatDeg` from BodartRationalSeries.
-/
import BodartLocal
import BodartBall
import BodartRationalSeries

namespace BodartThmC
open BodartQ35 BodartBox BodartLocal BodartBall BodartRational

/-- R_I as an integer sequence -/
def RI (I : Int → Bool) : Nat → Int := fun n => (r I n : Int)

/-- **Theorem thm:C** (conditional on thm:B for J, via `hJ`). -/
theorem thmC (I J : Int → Bool) (DI DJ N : Nat)
    (hI : IsRatDeg (RI I) DI) (hJ : IsRatDeg (RI J) DJ)
    (hagree : ∀ d : Int, 1 ≤ d → d ≤ N → I d = J d)
    (hN : DI + DJ < 2 * N + 4) :
    ∀ d : Nat, 1 ≤ d → I d = J d := by
  apply injective
  have hloc : ∀ n, n < 2 * N + 4 → RI I n = RI J n := by
    intro n hn
    unfold RI
    rw [lemma_local_lt I J (N + 1) (fun k h1 h2 => hagree k h1 (by omega)) n (by omega)]
  have := rat_uniq (RI I) (RI J) DI DJ (2 * N + 4) hI hJ hloc hN
  intro n
  have h := this n
  unfold RI at h
  omega

/-- I ∩ [-k, k] -/
def trunc (I : Int → Bool) (k : Nat) : Int → Bool := fun x => I x && decide (x.natAbs ≤ k)

theorem mono_of_strict (d : Nat → Nat) (hd : ∀ k, d k < d (k + 1)) :
    ∀ i j, i ≤ j → d i ≤ d j := by
  intro i j hij
  induction j with
  | zero => rw [Nat.le_zero.1 hij]; exact Nat.le_refl _
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le hij with h | h
    · exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt (hd j))
    · rw [h]; exact Nat.le_refl _

/-- **Corollary cor:sparse** (conditional on thm:B for the truncations, via `hΦ`).
    I ∩ Z_{≥1} = {d_0 < d_1 < ...} (indexing from 0), and 2 d_{k+1} - Φ(d_k) is unbounded. -/
theorem cor_sparse (I : Int → Bool) (d : Nat → Nat) (Φ : Nat → Nat)
    (hd : ∀ k, d k < d (k + 1)) (hd0 : 1 ≤ d 0)
    (hI : ∀ x : Nat, 1 ≤ x → (I x = true ↔ ∃ k, x = d k))
    (hΦ : ∀ k, IsRatDeg (RI (trunc I k)) (Φ k))
    (hlim : ∀ M : Nat, ∃ k, M + Φ (d k) < 2 * d (k + 1)) :
    ¬ IsRat (RI I) := by
  intro ⟨D, hD⟩
  obtain ⟨k, hk⟩ := hlim D
  have hmono := mono_of_strict d hd
  have hpos : ∀ j, 1 ≤ d j := fun j => Nat.le_trans hd0 (hmono 0 j (Nat.zero_le _))
  have key := thmC I (trunc I (d k)) D (Φ (d k)) (d (k + 1) - 1) hD (hΦ (d k))
    (by
      intro x h1 h2
      unfold trunc
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : Int) ≤ x)
      rw [Int.natAbs_ofNat]
      cases hIx : I (n : Int)
      · rfl
      · obtain ⟨j, hj⟩ := (hI n (by omega)).1 hIx
        have hjk : j ≤ k := by
          apply Classical.byContradiction
          intro hn
          have := hmono (k + 1) j (by omega)
          have := hpos (k + 1)
          omega
        have hn : n ≤ d k := by rw [hj]; exact hmono j k hjk
        simp [hn])
    (by have := hd k; have := hpos (k + 1); omega)
  have h1 := key (d (k + 1)) (hpos (k + 1))
  have hIt : I (d (k + 1) : Int) = true := (hI _ (hpos (k + 1))).2 ⟨k + 1, rfl⟩
  unfold trunc at h1
  rw [hIt] at h1
  have hlt := hd k
  have : decide (((d (k + 1) : Nat) : Int).natAbs ≤ d k) = false :=
    decide_eq_false (by rw [Int.natAbs_ofNat]; omega)
  rw [this] at h1
  exact Bool.noConfusion h1

/-- the ball counts of G_I and of the lamplighter, as integer sequences -/
noncomputable def ballGI (I : Int → Bool) : Nat → Int := fun n => (ballG I n : Int)
def ballLI : Nat → Int := fun n => (ballL n : Int)

/-- **Corollary cor:ball, "in particular"** (conditional on Johnson [J] via `hL`). -/
theorem ball_rat_iff (I : Int → Bool) (hL : IsRat ballLI) : IsRat (ballGI I) ↔ IsRat (RI I) := by
  have h2L := isRat_smul 2 ballLI hL
  constructor
  · intro hG
    have := isRat_sub _ _ h2L hG
    obtain ⟨D, U, V, h0, hU, hV, e⟩ := this
    refine ⟨D, U, V, h0, hU, hV, fun n => ?_⟩
    rw [← e n]
    apply conv_congr_right
    intro m
    unfold RI ballGI ballLI
    have := cor_ball I m
    omega
  · intro hR
    have := isRat_sub _ _ h2L hR
    obtain ⟨D, U, V, h0, hU, hV, e⟩ := this
    refine ⟨D, U, V, h0, hU, hV, fun n => ?_⟩
    rw [← e n]
    apply conv_congr_right
    intro m
    unfold RI ballGI ballLI
    have := cor_ball I m
    omega

/-- **Corollary cor:sparse, final form**: the ball series of G_I is not rational
    (conditional on thm:B via `hΦ` and on Johnson [J] via `hL`). -/
theorem cor_sparse_ball (I : Int → Bool) (d : Nat → Nat) (Φ : Nat → Nat)
    (hd : ∀ k, d k < d (k + 1)) (hd0 : 1 ≤ d 0)
    (hI : ∀ x : Nat, 1 ≤ x → (I x = true ↔ ∃ k, x = d k))
    (hΦ : ∀ k, IsRatDeg (RI (trunc I k)) (Φ k))
    (hlim : ∀ M : Nat, ∃ k, M + Φ (d k) < 2 * d (k + 1))
    (hL : IsRat ballLI) :
    ¬ IsRat (ballGI I) := fun h =>
  cor_sparse I d Φ hd hd0 hI hΦ hlim ((ball_rat_iff I hL).1 h)

end BodartThmC
