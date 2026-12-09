/-
BodartThmCU.lean  --  Mathlib-free (Lean core v4.13.0).  Imports BodartThmB.

Unconditional forms of Theorem thm:C and Corollary cor:sparse of lamplighter_q35.tex: the
hypotheses `hJ` / `hΦ` / `hL` of BodartThmC are discharged by Theorem thm:B (`BodartThmB.thmB_R`)
and Johnson's theorem (`BodartThmB.johnson`).

  * `thmC_uncond`  : J eventually periodic (parameters K, P), R_I rational of degree ≤ D_I,
                     I = J on [1,N], D_I + degB K P < 2N + 4  ⇒  I = J (on d ≥ 1).
                     (degB K P is the explicit bound of thm:B; the paper's deg R_J ≤ degB K P,
                     and `BodartThmC.thmC` already gives the statement with the true degree.)
  * `Phi k = degB k 1` is a computable function with Φ ≥ F: R_J has degree ≤ Φ(k) for every
                     J ⊂ [−k,k] (`trunc_rat`).
  * `cor_sparse_uncond`, `cor_sparse_ball_uncond`: the corollary with this Φ.
  * `example_irrational`: the explicit example d₀ = 1, d_{k+1} = Φ(d_k) + d_k + (k+1)
                     (the paper's d_{k+1} = Φ(d_k) + d_k + k, indexed from 1), I = {±d_k}:
                     Γ_{G_I,S'} is not rational.  `Iex` is a plain (computable) Lean function.
-/
import BodartThmB

namespace BodartThmCU
open BodartQ35 BodartBox BodartRegular BodartRational BodartThmC BodartThmB

/-- **Theorem thm:C**, unconditional. -/
theorem thmC_uncond (I J : Int → Bool) (K P : Nat) (hP : 0 < P)
    (hper : ∀ d : Int, (K : Int) < d → J (d + P) = J d) (DI N : Nat) (hI : IsRatDeg (RI I) DI)
    (hagree : ∀ d : Int, 1 ≤ d → d ≤ N → I d = J d) (hN : DI + degB K P < 2 * N + 4) :
    ∀ d : Nat, 1 ≤ d → I d = J d :=
  thmC I J DI (degB K P) N hI (thmB_R J K P hP hper) hagree hN

/-- the computable bound Φ ≥ F of cor:sparse -/
def Phi (k : Nat) : Nat := degB k 1

theorem trunc_rat (I : Int → Bool) (k : Nat) : IsRatDeg (RI (trunc I k)) (Phi k) := by
  apply thmB_R (trunc I k) k 1 (by decide)
  intro d hd
  unfold trunc
  rw [decide_eq_false (show ¬ (d + ((1 : Nat) : Int)).natAbs ≤ k by omega),
    decide_eq_false (show ¬ d.natAbs ≤ k by omega)]
  simp

/-- **Corollary cor:sparse** (R_I form), unconditional. -/
theorem cor_sparse_uncond (I : Int → Bool) (d : Nat → Nat)
    (hd : ∀ k, d k < d (k + 1)) (hd0 : 1 ≤ d 0)
    (hI : ∀ x : Nat, 1 ≤ x → (I x = true ↔ ∃ k, x = d k))
    (hlim : ∀ M : Nat, ∃ k, M + Phi (d k) < 2 * d (k + 1)) :
    ¬ IsRat (RI I) :=
  cor_sparse I d Phi hd hd0 hI (fun k => trunc_rat I k) hlim

/-- **Corollary cor:sparse** (Γ form), unconditional. -/
theorem cor_sparse_ball_uncond (I : Int → Bool) (d : Nat → Nat)
    (hd : ∀ k, d k < d (k + 1)) (hd0 : 1 ≤ d 0)
    (hI : ∀ x : Nat, 1 ≤ x → (I x = true ↔ ∃ k, x = d k))
    (hlim : ∀ M : Nat, ∃ k, M + Phi (d k) < 2 * d (k + 1)) :
    ¬ IsRat (ballGI I) :=
  cor_sparse_ball I d Phi hd hd0 hI (fun k => trunc_rat I k) hlim johnson

/-! ## The explicit recursive example -/

def dEx : Nat → Nat
  | 0 => 1
  | k + 1 => Phi (dEx k) + dEx k + (k + 1)

theorem dEx_ge (k : Nat) : k + 1 ≤ dEx k := by
  induction k with
  | zero => decide
  | succ k ih => show k + 1 + 1 ≤ Phi (dEx k) + dEx k + (k + 1); omega

/-- I = {±d_k} -/
def Iex (x : Int) : Bool := decide (∃ k, k < x.natAbs + 1 ∧ dEx k = x.natAbs)

theorem Iex_symm (x : Int) : Iex (-x) = Iex x := by unfold Iex; rw [Int.natAbs_neg]

theorem Iex_mem (x : Nat) (_ : 1 ≤ x) : Iex x = true ↔ ∃ k, x = dEx k := by
  unfold Iex
  rw [decide_eq_true_iff, Int.natAbs_ofNat]
  constructor
  · rintro ⟨k, _, h⟩; exact ⟨k, h.symm⟩
  · rintro ⟨k, h⟩
    have := dEx_ge k
    exact ⟨k, by omega, h.symm⟩

/-- the explicit recursive I of cor:sparse has irrational growth series -/
theorem example_irrational : ¬ IsRat (ballGI Iex) := by
  apply cor_sparse_ball_uncond Iex dEx (fun k => by show dEx k < Phi (dEx k) + dEx k + (k + 1); omega)
    (by decide) Iex_mem
  intro M
  refine ⟨M, ?_⟩
  show M + Phi (dEx M) < 2 * (Phi (dEx M) + dEx M + (M + 1))
  omega

end BodartThmCU
