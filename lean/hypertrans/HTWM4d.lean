import HTWM4c

/-!
# HTWM4d: the sectors (L23, L24) and the displayed transfer formula (L25, first statement)
-/

namespace HT

open PowerSeries

noncomputable section

variable {A : Type*} [CommRing A]

/-- the weight of the kind `i`: `1` (empty chain), `g S` (kind Z), `P_b/2` -/
def kG (D : Disp A) (i : ℕ) : PowerSeries A :=
  if i = 0 then 1 else if i = 1 then D.g * SD D.P else D.h (i / 2)

/-- the sector `k = 0` of the printed formula -/
def W0D (D : Disp A) : PowerSeries A :=
  ∑ x ∈ ({(1, false), (1, true), (-1, false), (-1, true)} : Finset (ℤ × Bool)),
    qsum fun i => qsum fun i' => X ^ M3.j0 x.1 x.2 (M3.kHead i) (M3.kHead i') *
      Q A ^ M3.chi0 x.1 x.2 i i' * (kG D i * kG D i')

theorem pair_disp [IsDomain A] [CharZero A] :
    2 * X * ((diagTr A).φ (M3.Wp M3.Pc) + (diagTr A).φ (M3.Wm M3.Pc)) =
      qsum fun s => lamD (dispM3 A).P (dispM3 A).g s * (dispM3 A).v s := by
  rw [(diagTr A).pair_eq M3.Pc, M3.pairLam, (diagTr A).tsum (M3.pair_summable M3.Pc).2.2]
  refine qsum_congr fun s => ?_
  rw [(diagTr A).mul, lam_eq]
  rfl

theorem phi_kGF [IsDomain A] [CharZero A] (i : ℕ) :
    (diagTr A).φ (M3.kGF M3.Pc i) = kG (dispM3 A) i := by
  unfold M3.kGF kG
  by_cases h0 : i = 0
  · simp only [h0, if_true]; exact (diagTr A).one
  · by_cases h1 : i = 1
    · simp only [h0, h1, if_true, if_false]
      exact (diagTr A).φ_gS M3.Pc
    · simp only [h0, h1, if_false]
      rfl

theorem phi_W0e [IsDomain A] [CharZero A] (ε : ℤ) (δ : Bool) :
    (diagTr A).φ (M3.W0e M3.Pc ε δ) = qsum fun i => qsum fun i' =>
      X ^ M3.j0 ε δ (M3.kHead i) (M3.kHead i') * Q A ^ M3.chi0 ε δ i i' *
        (kG (dispM3 A) i * kG (dispM3 A) i') := by
  have hP := M3.bulk_exists
  have hs2 : ∀ i, M3.Summable fun i' => M3.mulMono (M3.j0 ε δ (M3.kHead i) (M3.kHead i')) (M3.chi0 ε δ i i') 1
      (M3.mul (M3.kGF M3.Pc i) (M3.kGF M3.Pc i')) := fun i i' =>
    M3.ord_mono (M3.mulMono_ord _ _ _ _ _ (M3.mul_ord (M3.kGF_ord M3.Pc hP i) (M3.kGF_ord M3.Pc hP i'))) (by omega)
  have hs1 : M3.Summable fun i => M3.tsum fun i' =>
      M3.mulMono (M3.j0 ε δ (M3.kHead i) (M3.kHead i')) (M3.chi0 ε δ i i') 1
        (M3.mul (M3.kGF M3.Pc i) (M3.kGF M3.Pc i')) := fun i => M3.tsum_ord fun i' =>
    M3.ord_mono (M3.mulMono_ord _ _ _ _ _ (M3.mul_ord (M3.kGF_ord M3.Pc hP i) (M3.kGF_ord M3.Pc hP i'))) (by omega)
  rw [M3.W0e, (diagTr A).tsum hs1]
  refine qsum_congr fun i => ?_
  rw [(diagTr A).tsum (hs2 i)]
  refine qsum_congr fun i' => ?_
  rw [(diagTr A).mulMono, (diagTr A).mul, phi_kGF, phi_kGF]
  have hy : (diagTr A).y = Q A := rfl
  rw [hy]
  push_cast; ring

theorem W0_disp [IsDomain A] [CharZero A] : (diagTr A).φ (M3.W0 M3.Pc) = W0D (dispM3 A) := by
  rw [M3.W0, (diagTr A).add, (diagTr A).add, (diagTr A).add, phi_W0e, phi_W0e, phi_W0e, phi_W0e]
  unfold W0D
  simp [Finset.sum_insert]
  ring

end

end HT
