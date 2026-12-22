import HTWM4d

/-!
# HTWM4e: the displayed transfer formula for every `Disp` (L25, first statement)
-/

namespace HT

open PowerSeries

noncomputable section

variable {A : Type*} [CommRing A] [IsDomain A] [CharZero A]

theorem kG_congr (D E : Disp A) (i : ℕ) : kG D i = kG E i := by
  obtain ⟨hg, hP, -⟩ := D.unique E
  have hS : SD D.P = SD E.P := by
    unfold SD
    exact qsum_congr fun a => by rw [(hP (a + 1) (by omega)).1]
  unfold kG
  by_cases h0 : i = 0
  · simp [h0]
  · by_cases h1 : i = 1
    · simp [h1, hg, hS]
    · simp only [h0, h1, if_false]
      exact (hP (i / 2) (by omega)).2

theorem W0D_congr (D E : Disp A) : W0D D = W0D E := by
  unfold W0D
  exact Finset.sum_congr rfl fun x _ => qsum_congr fun i => qsum_congr fun i' => by
    rw [kG_congr D E i, kG_congr D E i']

theorem transfer_disp (D : Disp A) :
    2 * X * diagφ A Warr = (qsum fun s => lamD D.P D.g s * D.v s) + 2 * X * W0D D := by
  obtain ⟨hg, hP, hv⟩ := D.unique (dispM3 A)
  have h1 : (qsum fun s => lamD D.P D.g s * D.v s) =
      qsum fun s => lamD (dispM3 A).P (dispM3 A).g s * (dispM3 A).v s :=
    qsum_congr fun s => by
      rw [Disp.lamD_congr (fun b => (hP (b + 1) (by omega)).1) hg, hv s]
  have h2 : diagφ A Warr = (diagTr A).φ (M3.Wp M3.Pc) + (diagTr A).φ (M3.Wm M3.Pc) +
      (diagTr A).φ (M3.W0 M3.Pc) := by
    show (diagTr A).φ (M3.add (M3.add (M3.Wp M3.Pc) (M3.Wm M3.Pc)) (M3.W0 M3.Pc)) = _
    rw [(diagTr A).add, (diagTr A).add]
  rw [h1, h2, ← pair_disp, W0_disp, W0D_congr D (dispM3 A)]
  ring

end

end HT
