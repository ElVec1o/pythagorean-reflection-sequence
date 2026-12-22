import HTWM3d

/-!
# HTWM3e: Theorem 2.4 in Lean terms, for the formal metric `lRTrue + 2 cTrue` (L19, pure part)
-/
namespace HTWM

open M3

namespace St
variable (X : St)

theorem least_costs (hX : ¬ (X.k = 0 ∧ ∀ j, X.y j = 0)) :
    IsLeast X.costs (∑ᶠ v, X.tauv v + X.kappa) := by
  by_cases hk : X.k = 0
  · exact X.least_k0 hk hX
  · by_cases hp : 0 < X.k
    · have hR0 : X.y 0 % 2 = 1 := by have := X.hpar 0; omega
      have hL0 : X.y (-1) % 2 = 0 := by have := X.hpar (-1); omega
      have hRk : X.y X.k % 2 = 0 := by have := X.hpar X.k; omega
      have hLk : X.y (X.k - 1) % 2 = 1 := by have := X.hpar (X.k - 1); omega
      have LS := least_s_pos (X.y 0) (X.y (-1)) (X.wt 0) (X.wt (-1)) hR0 hL0
        (X.Wt_wt 0) (X.Wt_wt (-1))
      have LE := least_e_pos X.d X.e (X.y X.k) (X.y (X.k - 1)) (X.wt X.k) (X.wt (X.k - 1))
        hRk hLk (X.Wt_wt _) (X.Wt_wt _) X.hd X.he
      have := X.least_kne hk _ _ LS LE
      have hkap : X.kappa = ksPos (X.y 0) (X.wt (-1)) +
          kePos X.d X.e (X.y X.k) (X.wt X.k) (X.y (X.k - 1)) := by
        unfold kappa; rw [if_pos hp]
      rw [hkap]; exact this
    · have hn : X.k < 0 := by omega
      have hR0 : X.y 0 % 2 = 0 := by have := X.hpar 0; omega
      have hL0 : X.y (-1) % 2 = 1 := by have := X.hpar (-1); omega
      have hRk : X.y X.k % 2 = 1 := by have := X.hpar X.k; omega
      have hLk : X.y (X.k - 1) % 2 = 0 := by have := X.hpar (X.k - 1); omega
      have LS := least_s_neg (X.y 0) (X.y (-1)) (X.wt 0) (X.wt (-1)) hR0 hL0
        (X.Wt_wt 0) (X.Wt_wt (-1))
      have LE := least_e_neg X.d X.e (X.y X.k) (X.y (X.k - 1)) (X.wt X.k) (X.wt (X.k - 1))
        hRk hLk (X.Wt_wt _) (X.Wt_wt _) X.hd X.he
      have := X.least_kne hk _ _ LS LE
      have hkap : X.kappa = ksNeg (X.y 0) (X.wt 0) (X.y (-1)) +
          keNeg X.d X.e (X.y X.k) (X.y (X.k - 1)) (X.wt (X.k - 1)) := by
        unfold kappa; rw [if_neg hp, if_pos hn]
      rw [hkap]; exact this

theorem word_metric_formal (hX : ¬ (X.k = 0 ∧ ∀ j, X.y j = 0)) :
    ∃ n, IsLeast X.costs n ∧
      X.gM.lRTrue + 2 * X.gM.cTrue + (if X.d = -1 then 1 else 0) = 2 * (∑ᶠ j, X.wt j + n) :=
  ⟨_, X.least_costs hX, by rw [← Nat.add_assoc]; exact X.weight_form hX⟩

end St
end HTWM

#print axioms HTWM.St.word_metric_formal
