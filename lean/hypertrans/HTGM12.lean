import HTGM6
import HTLL1
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.SplitIfs

/-!
# HTGM12: `P_F` and the wreath product `(ℤ × F) ≀ ℤ` (coordinates of Lemma 6.9, `lem:evengroup`)

`W = LL.Wr (Multiplicative ℤ × F)` is the restricted wreath product `(ℤ × F) ≀ ℤ`.
`Φ : P_F → W` sends `(s, k, φ, h)` to the element with marker `k` and lamps `(n_j, h_j)`, where
`n_j = τ_j - φ_j` for even `j` and `n_j = φ_j` for odd `j`.  It does not depend on the mode `s`, and
`hat p = (Φ p, s)` is a bijection `P_F → W × Bool` (`hat_inj`, `hat_surj`).

The generators of `S_lab` act on `W` by right multiplication (`Φ_up`, `Φ_dn`, `Φ_nu`): with
`ε = (k + [s = -1]) mod 2` and `σ(e, f) = ((e, f) at the origin, marker 1)`,

  `Φ (p · (a, f b)) = Φ p · σ(ε, f)`,   `Φ (p · (a, f b)⁻¹) = Φ p · σ(1 - ε, f)⁻¹`,   `Φ (p · ν) = Φ p`.
-/

namespace HTGM12

open HTGM1 HTGM6 LL

variable {F : Type} [Group F]

/-- the lamp group `ℤ × F` -/
abbrev Zl (F : Type) [Group F] : Type := Multiplicative ℤ × F

def mkZ (n : ℤ) (f : F) : Zl F := (Multiplicative.ofAdd n, f)

theorem mkZ_mul (n m : ℤ) (f g : F) : mkZ n f * mkZ m g = mkZ (n + m) (f * g) := rfl
theorem mkZ_one : mkZ 0 (1 : F) = 1 := rfl
theorem mkZ_inv (n : ℤ) (f : F) : (mkZ n f)⁻¹ = mkZ (-n) f⁻¹ := rfl
theorem mkZ_inj {n m : ℤ} {f g : F} (h : mkZ n f = mkZ m g) : n = m ∧ f = g :=
  ⟨congrArg (fun z : Zl F => Multiplicative.toAdd z.1) h, congrArg Prod.snd h⟩

/-- `n_j`: `τ_j - φ_j` for even `j`, `φ_j` for odd `j` -/
def nn (g : G) (j : ℤ) : ℤ := if j % 2 = 0 then tau g.k j - g.φ j else g.φ j

def lam (p : PL F) (j : ℤ) : Zl F := mkZ (nn p.g j) (p.h j)

/-- the element of `(ℤ × F) ≀ ℤ` -/
def Φ (p : PL F) : Wr (Zl F) := ⟨lam p, p.g.k, by
  obtain ⟨N, hN⟩ := p.g.fin
  obtain ⟨M, hM⟩ := p.fin
  refine (Finset.Icc (-((N + M + p.g.k.natAbs + 1 : ℕ) : ℤ))
    ((N + M + p.g.k.natAbs + 1 : ℕ) : ℤ)).finite_toSet.subset (fun j hj => ?_)
  by_contra hcon
  simp only [Finset.coe_Icc, Set.mem_Icc, not_and_or, not_le] at hcon
  apply hj
  have h1 : p.g.φ j = 0 := hN j (by omega)
  have h2 : tau p.g.k j = 0 := by unfold tau; split_ifs <;> omega
  have h3 : p.h j = 1 := hM j (by omega)
  show mkZ (nn p.g j) (p.h j) = 1
  unfold nn
  rw [h1, h2, h3]
  split_ifs <;> rfl⟩

/-- `ε = (k + [s = -1]) mod 2`; the elements of even length are those with `ε = 0` -/
def epsZ (k : ℤ) (s : Bool) : ℤ := (k + (bif s then 0 else 1)) % 2

/-- `σ(e, f)`: lamp `(e, f)` at the origin, marker `1`.  `σ(0, f) = f b` and `σ(1, f) = z f b`. -/
def sg (e : ℤ) (f : F) : Wr (Zl F) := ⟨fun i => if i = 0 then mkZ e f else 1, 1, by
  refine (Set.finite_singleton (0 : ℤ)).subset ?_
  intro i hi
  by_contra h
  simp only [Set.mem_singleton_iff] at h
  exact hi (by simp [h])⟩

theorem nn_up (g : G) : nn (actA g) g.k = nn g g.k + epsZ g.k g.s := by
  obtain ⟨s, k, φ, hfin⟩ := g
  show (if k % 2 = 0 then tau (k + 1) k - (φ k + (if k = k then (bif s then 1 else 0) else 0))
    else φ k + (if k = k then (bif s then 1 else 0) else 0)) =
    (if k % 2 = 0 then tau k k - φ k else φ k) + (k + (bif s then 0 else 1)) % 2
  unfold tau
  cases s <;> simp only [cond_true, cond_false] <;> split_ifs <;> omega

theorem nn_up_ne (g : G) (j : ℤ) (hj : j ≠ g.k) : nn (actA g) j = nn g j := by
  obtain ⟨s, k, φ, hfin⟩ := g
  show (if j % 2 = 0 then tau (k + 1) j - (φ j + (if j = k then (bif s then 1 else 0) else 0))
    else φ j + (if j = k then (bif s then 1 else 0) else 0)) =
    (if j % 2 = 0 then tau k j - φ j else φ j)
  have hj' : j ≠ k := hj
  unfold tau
  split_ifs <;> omega

theorem nn_dn (g : G) : nn (actAi g) (g.k - 1) = nn g (g.k - 1) + -(1 - epsZ g.k g.s) := by
  obtain ⟨s, k, φ, hfin⟩ := g
  show (if (k - 1) % 2 = 0 then
      tau (k - 1) (k - 1) - (φ (k - 1) - (if k - 1 = k - 1 then (bif s then 1 else 0) else 0))
    else φ (k - 1) - (if k - 1 = k - 1 then (bif s then 1 else 0) else 0)) =
    (if (k - 1) % 2 = 0 then tau k (k - 1) - φ (k - 1) else φ (k - 1)) +
      -(1 - (k + (bif s then 0 else 1)) % 2)
  unfold tau
  cases s <;> simp only [cond_true, cond_false] <;> split_ifs <;> omega

theorem nn_dn_ne (g : G) (j : ℤ) (hj : j ≠ g.k - 1) : nn (actAi g) j = nn g j := by
  obtain ⟨s, k, φ, hfin⟩ := g
  show (if j % 2 = 0 then tau (k - 1) j - (φ j - (if j = k - 1 then (bif s then 1 else 0) else 0))
    else φ j - (if j = k - 1 then (bif s then 1 else 0) else 0)) =
    (if j % 2 = 0 then tau k j - φ j else φ j)
  have hj' : j ≠ k - 1 := hj
  unfold tau
  split_ifs <;> omega

/-- `(a, f b)` acts as right multiplication by `σ(ε, f)` -/
theorem Φ_up (p : PL F) (f : F) : Φ (actL p (.up f)) = Φ p * sg (epsZ p.g.k p.g.s) f := by
  refine Wr.ext (funext fun j => ?_) rfl
  show lam (actL p (.up f)) j =
    lam p j * (if j - p.g.k = 0 then mkZ (epsZ p.g.k p.g.s) f else 1)
  by_cases hj : j = p.g.k
  · subst hj
    rw [if_pos (show p.g.k - p.g.k = 0 by omega)]
    show mkZ (nn (actA p.g) p.g.k) (if p.g.k = p.g.k then p.h p.g.k * f else p.h p.g.k) =
      mkZ (nn p.g p.g.k) (p.h p.g.k) * mkZ (epsZ p.g.k p.g.s) f
    rw [if_pos rfl, mkZ_mul, nn_up]
  · rw [if_neg (show ¬ (j - p.g.k = 0) by omega), mul_one]
    show mkZ (nn (actA p.g) j) (if j = p.g.k then p.h j * f else p.h j) = mkZ (nn p.g j) (p.h j)
    rw [if_neg hj, nn_up_ne _ _ hj]

/-- `(a, f b)⁻¹` acts as right multiplication by `σ(1 - ε, f)⁻¹` -/
theorem Φ_dn (p : PL F) (f : F) :
    Φ (actL p (.dn f)) = Φ p * (sg (1 - epsZ p.g.k p.g.s) f)⁻¹ := by
  refine Wr.ext (funext fun j => ?_) ?_
  · show lam (actL p (.dn f)) j =
      lam p j * (if j - p.g.k + 1 = 0 then mkZ (1 - epsZ p.g.k p.g.s) f else 1)⁻¹
    by_cases hj : j = p.g.k - 1
    · subst hj
      rw [if_pos (show p.g.k - 1 - p.g.k + 1 = 0 by omega), mkZ_inv]
      show mkZ (nn (actAi p.g) (p.g.k - 1))
          (if p.g.k - 1 = p.g.k - 1 then p.h (p.g.k - 1) * f⁻¹ else p.h (p.g.k - 1)) =
        mkZ (nn p.g (p.g.k - 1)) (p.h (p.g.k - 1)) * mkZ (-(1 - epsZ p.g.k p.g.s)) f⁻¹
      rw [if_pos rfl, mkZ_mul, nn_dn]
    · rw [if_neg (show ¬ (j - p.g.k + 1 = 0) by omega), inv_one, mul_one]
      show mkZ (nn (actAi p.g) j) (if j = p.g.k - 1 then p.h j * f⁻¹ else p.h j) =
        mkZ (nn p.g j) (p.h j)
      rw [if_neg hj, nn_dn_ne _ _ hj]
  · show p.g.k - 1 = p.g.k + -1
    omega

/-- `ν` does not change the image in `W` -/
theorem Φ_nu (p : PL F) : Φ (actL p .nu) = Φ p := Wr.ext rfl rfl

theorem Φ_one : Φ (oneL : PL F) = 1 := by
  refine Wr.ext (funext fun j => ?_) rfl
  have h2 : tau 0 j = 0 := by unfold tau; split_ifs <;> omega
  show mkZ (if j % 2 = 0 then tau 0 j - 0 else 0) (1 : F) = 1
  rw [h2]
  split_ifs <;> rfl

/-- image in `W` together with the mode -/
def hat (p : PL F) : Wr (Zl F) × Bool := (Φ p, p.g.s)

theorem hat_inj {p q : PL F} (h : hat p = hat q) : p = q := by
  have h1 : Φ p = Φ q := congrArg Prod.fst h
  have hs : p.g.s = q.g.s := congrArg Prod.snd h
  have hk : p.g.k = q.g.k := congrArg Wr.pos h1
  have hl : ∀ j, lam p j = lam q j := fun j => congrFun (congrArg Wr.lamp h1) j
  refine PL.ext' (G.ext' hs hk (fun j => ?_)) (fun j => (mkZ_inj (hl j)).2)
  have := (mkZ_inj (hl j)).1
  unfold nn at this
  rw [hk] at this
  split_ifs at this <;> omega

theorem hat_surj (w : Wr (Zl F)) (s : Bool) : ∃ p : PL F, hat p = (w, s) := by
  obtain ⟨a, ha⟩ := w.fin.bddAbove
  obtain ⟨b, hb⟩ := w.fin.bddBelow
  have hN : ∀ j : ℤ, (((a.natAbs + b.natAbs + 1 : ℕ) : ℤ) ≤ j ∨ j < -((a.natAbs + b.natAbs + 1 : ℕ) : ℤ)) →
      w.lamp j = 1 := by
    intro j hj
    by_contra hne
    have h1 := ha (show j ∈ Function.mulSupport w.lamp from hne)
    have h2 := hb (show j ∈ Function.mulSupport w.lamp from hne)
    omega
  refine ⟨⟨⟨s, w.pos, fun j => if j % 2 = 0 then tau w.pos j - Multiplicative.toAdd (w.lamp j).1
      else Multiplicative.toAdd (w.lamp j).1, ⟨a.natAbs + b.natAbs + w.pos.natAbs + 1, fun j hj => ?_⟩⟩,
    fun j => (w.lamp j).2, ⟨a.natAbs + b.natAbs + 1, fun j hj => ?_⟩⟩, ?_⟩
  · have h1 : w.lamp j = 1 := hN j (by omega)
    have h2 : tau w.pos j = 0 := by unfold tau; split_ifs <;> omega
    show (if j % 2 = 0 then tau w.pos j - Multiplicative.toAdd (w.lamp j).1
      else Multiplicative.toAdd (w.lamp j).1) = 0
    rw [h1, h2]
    split_ifs <;> rfl
  · show (w.lamp j).2 = 1
    rw [hN j hj]
    rfl
  · refine Prod.ext (Wr.ext (funext fun j => ?_) rfl) rfl
    have e : (if j % 2 = 0 then tau w.pos j - (if j % 2 = 0 then
          tau w.pos j - Multiplicative.toAdd (w.lamp j).1 else Multiplicative.toAdd (w.lamp j).1)
        else (if j % 2 = 0 then tau w.pos j - Multiplicative.toAdd (w.lamp j).1
          else Multiplicative.toAdd (w.lamp j).1)) = Multiplicative.toAdd (w.lamp j).1 := by
      split_ifs
      · omega
      · rfl
    show mkZ (if j % 2 = 0 then tau w.pos j - (if j % 2 = 0 then
          tau w.pos j - Multiplicative.toAdd (w.lamp j).1 else Multiplicative.toAdd (w.lamp j).1)
        else (if j % 2 = 0 then tau w.pos j - Multiplicative.toAdd (w.lamp j).1
          else Multiplicative.toAdd (w.lamp j).1)) (w.lamp j).2 = w.lamp j
    rw [e]
    rfl

end HTGM12

#print axioms HTGM12.Φ_up
#print axioms HTGM12.Φ_dn
#print axioms HTGM12.hat_inj
#print axioms HTGM12.hat_surj
