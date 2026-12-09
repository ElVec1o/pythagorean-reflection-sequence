/-
M3Neumann.lean  --  Mathlib-free (Lean core v4.13.0).  Imports M3BulkEq.

paper2b app:M3prime, Lemma M3:lem:conv(c), first half: the transfer matrix
  T(s,t) = e_s K(s,t) = 2 q^{1+s} q^{max(s,t)} = 2 x^{2+2s+2max(s,t)}   (s,t ≥ 0)
has a convergent Neumann series, and it is the resolvent:
  * `tMul_eq`   (T·M)(s,t) = Σ_u T(s,u) M(u,t)  (a summable sum; `tMul_summable`);
  * `tpow_ord`  ord (T^n)(s,t) ≥ 2n;
  * `Res`       := Σ_{n≥0} T^n  entrywise (summable, `res_summable`);
  * `neumann`   Res = I + T·Res;
  * `res_unique` any M with M = I + T·M equals Res.
So (I - T)^{-1} = Σ T^n is well defined (unique solution of M = I + T M).
Not covered here: the summability of the outer pairings ⟨μ, ·⟩, ⟨E, ·⟩ (needs μ, E).

Remark on the printed proof: it says ord (T^n)(s,t) ≥ 2n + 2t; this fails for n = 0
((T^0)(t,t) = 1).  It holds for n ≥ 1, and the bound actually used for convergence,
ord ≥ 2n, holds for all n (`tpow_ord`).  The conclusion is unaffected.
-/
import M3BulkEq

namespace M3

def tA (s u : Nat) : Nat := 2 + 2 * s + 2 * max s u

/-- the transfer matrix entry -/
def Tm (s t : Nat) : PS := mono (tA s t) 0 2

/-- left multiplication by T, entrywise as an x-adic sum over the middle index -/
def tMul (M : Nat → Nat → PS) : Nat → Nat → PS :=
  fun s t => tsum (fun u => mulMono (tA s u) 0 2 (M u t))

theorem tMul_eq (M : Nat → Nat → PS) (s t : Nat) :
    tMul M s t = tsum (fun u => mul (Tm s u) (M u t)) := by
  simp only [tMul, Tm, mul_mono]

theorem ord_mono {f : PS} {N K : Nat} (h : OrdGe f N) (hK : K ≤ N) : OrdGe f K :=
  fun n m hn => h n m (by omega)

theorem tMul_summable (M : Nat → Nat → PS) (s t : Nat) :
    Summable (fun u => mulMono (tA s u) 0 2 (M u t)) := fun u =>
  ord_mono (mulMono_ord _ _ _ _ 0 (fun _ _ h => absurd h (by omega))) (by simp only [tA]; omega)

def Iden (s t : Nat) : PS := if s = t then mono 0 0 1 else zeroPS

def Tpow : Nat → Nat → Nat → PS
  | 0 => Iden
  | n + 1 => tMul (Tpow n)

theorem tpow_ord : ∀ n s t, OrdGe (Tpow n s t) (2 * n)
  | 0, _, _ => fun _ _ h => absurd h (by omega)
  | n + 1, s, t => by
    simp only [Tpow, tMul]
    apply tsum_ord; intro u
    exact ord_mono (mulMono_ord _ _ _ _ _ (tpow_ord n u t)) (by simp only [tA]; omega)

/-- the Neumann series -/
def Res (s t : Nat) : PS := tsum (fun n => Tpow n s t)

theorem res_summable (s t : Nat) : Summable (fun n => Tpow n s t) :=
  fun n => ord_mono (tpow_ord n s t) (by omega)

theorem fsum_shift0 (G : Nat → Int) : ∀ n, fsum G (n + 1) = G 0 + fsum (fun a => G (a + 1)) n
  | 0 => by simp [fsum]
  | n + 1 => by rw [fsum_succ, fsum_shift0 G n, fsum_succ]; omega

theorem fsum_comm (G : Nat → Nat → Int) (n : Nat) : ∀ k,
    fsum (fun u => fsum (G u) n) k = fsum (fun i => fsum (fun u => G u i) k) n
  | 0 => (fsum_zero_of (fun _ _ => rfl)).symm
  | k + 1 => by
    rw [fsum_succ, fsum_comm G n k, ← fsum_add]
    rfl

/-- one coefficient of T·M as a sum over the middle index -/
theorem tMul_coef (M : Nat → Nat → PS) (s t N m : Nat) :
    tMul M s t N m = fsum (fun u => if tA s u ≤ N then 2 * M u t (N - tA s u) m else 0) (N + 1) := by
  simp only [tMul, tsum, mulMono]
  apply fsum_congr; intro u _
  by_cases g : tA s u ≤ N
  · rw [if_pos ⟨g, Nat.zero_le _⟩, if_pos g, Nat.sub_zero]
  · rw [if_neg (fun h => g h.1), if_neg g]

/-- **Neumann**: Res = I + T·Res -/
theorem neumann (s t : Nat) : Res s t = add (Iden s t) (tMul Res s t) := by
  funext N m
  simp only [Res, add, tsum]
  rw [fsum_shift0]
  simp only [Tpow]
  congr 1
  rw [tMul_coef]
  -- left: Σ_{n<N} (T·T^n)(s,t) ; right: Σ_u [a_u ≤ N] 2 Σ_{n ≤ N - a_u} T^n(u,t)
  have hR : ∀ u, (if tA s u ≤ N then 2 * fsum (fun k => Tpow k u t (N - tA s u) m) (N - tA s u + 1) else 0)
      = fsum (fun n => if tA s u ≤ N then 2 * Tpow n u t (N - tA s u) m else 0) N := by
    intro u
    by_cases g : tA s u ≤ N
    · rw [if_pos g]
      have e := tsum_eq (res_summable u t) (N - tA s u) m (N - 1) (by simp only [tA] at g ⊢; omega)
      simp only [tsum] at e
      rw [e, show N - 1 + 1 = N by simp only [tA] at g; omega, ← fsum_mul_left]
      apply fsum_congr; intro n _; rw [if_pos g]
    · rw [if_neg g]; exact (fsum_zero_of (fun n _ => by rw [if_neg g])).symm
  simp only [Res, tsum]
  rw [fsum_congr (fun u _ => hR u), fsum_comm]
  apply fsum_congr; intro n _
  rw [tMul_coef]

/-- **uniqueness of the resolvent** -/
theorem res_unique (M M' : Nat → Nat → PS)
    (hM : ∀ s t, M s t = add (Iden s t) (tMul M s t))
    (hM' : ∀ s t, M' s t = add (Iden s t) (tMul M' s t)) : ∀ s t, M s t = M' s t := by
  have key : ∀ N, ∀ s t m, M s t N m = M' s t N m := by
    intro N
    induction N using Nat.strongRecOn with
    | _ N ih =>
      intro s t m
      rw [hM, hM']
      simp only [add]
      rw [tMul_coef, tMul_coef]
      congr 1
      apply fsum_congr; intro u _
      by_cases g : tA s u ≤ N
      · rw [if_pos g, if_pos g, ih (N - tA s u) (by simp only [tA] at g ⊢; omega)]
      · rw [if_neg g, if_neg g]
  intro s t; funext N m; exact key N s t m

/-- hence Res is the unique solution of M = I + T M -/
theorem res_is_resolvent : (∀ s t, Res s t = add (Iden s t) (tMul Res s t)) ∧
    ∀ M : Nat → Nat → PS, (∀ s t, M s t = add (Iden s t) (tMul M s t)) → ∀ s t, M s t = Res s t :=
  ⟨neumann, fun M hM => res_unique M Res hM neumann⟩

end M3
