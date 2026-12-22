import HTWM3c
import HTWM2f

/-!
# HTWM3d: the least element of `costs` (core of L19)
-/
namespace HTWM

open M3

theorem e1_one : e1 1 = 0 := by simp [e1]
theorem e1_neg : e1 (-1) = -1 := by simp [e1]

namespace St
variable (X : St)

theorem em_one : X.em 1 = X.k - 1 := by simp [em]
theorem em_neg : X.em (-1) = X.k := by simp [em]

theorem tv_zero_eq (hk : X.k = 0) (d1 dm : ℤ) :
    X.tv d1 dm 0 = tt (X.wt 0) (X.wt (-1)) (-d1 + dm) := by
  unfold tv tt
  have h : (0:ℤ) - 1 = -1 := rfl
  rw [h, if_pos rfl, if_pos hk.symm]
  congr 2; omega

theorem tv_zero_ne (hk : X.k ≠ 0) (d1 dm : ℤ) :
    X.tv d1 dm 0 = tt (X.wt 0) (X.wt (-1)) (-d1) := by
  unfold tv tt
  have h : (0:ℤ) - 1 = -1 := rfl
  rw [h, if_pos rfl, if_neg (fun h => hk h.symm)]
  congr 2; omega

theorem tv_k_ne (hk : X.k ≠ 0) (d1 dm : ℤ) :
    X.tv d1 dm X.k = tt (X.wt X.k) (X.wt (X.k - 1)) dm := by
  unfold tv tt
  rw [if_neg hk, if_pos rfl]
  congr 2; omega

theorem hne0 (hk : X.k = 0) (hX : ¬ (X.k = 0 ∧ ∀ j, X.y j = 0)) :
    ¬ (X.wt 0 = 0 ∧ X.wt (-1) = 0) := by
  have : ∃ j, X.y j ≠ 0 :=
    Classical.byContradiction fun h => hX ⟨hk, fun j => Classical.byContradiction fun hj => h ⟨j, hj⟩⟩
  obtain ⟨j, hj⟩ := this
  rintro ⟨h0, h1⟩
  by_cases hj0 : 0 ≤ j
  · unfold wt at h0
    by_cases hy : X.y 0 ≠ 0
    · rw [if_pos hy] at h0; omega
    · rw [if_neg hy] at h0
      have hh : X.InHull 0 := ⟨⟨0, le_refl _, Or.inl rfl⟩,
        ⟨j + 1, by omega, Or.inr (Or.inr (Or.inr (by simpa using hj)))⟩⟩
      rw [if_pos hh] at h0; omega
  · unfold wt at h1
    by_cases hy : X.y (-1) ≠ 0
    · rw [if_pos hy] at h1; omega
    · rw [if_neg hy] at h1
      have hh : X.InHull (-1) := ⟨⟨j, by omega, Or.inr (Or.inr (Or.inl hj))⟩,
        ⟨0, by omega, Or.inl rfl⟩⟩
      rw [if_pos hh] at h1; omega

theorem least_k0 (hk : X.k = 0) (hX : ¬ (X.k = 0 ∧ ∀ j, X.y j = 0)) :
    IsLeast X.costs (∑ᶠ v, X.tauv v + X.kappa) := by
  have hne := X.hne0 hk hX
  have hR : X.y 0 % 2 = 0 := by have := X.hpar 0; rw [hk] at this; omega
  have hL : X.y (-1) % 2 = 0 := by have := X.hpar (-1); rw [hk] at this; omega
  have L := least_zero X.d X.e (X.y 0) (X.y (-1)) (X.wt 0) (X.wt (-1)) hR hL
    (X.Wt_wt 0) (X.Wt_wt (-1)) X.hd X.he hne
  have hkap : X.kappa = kZero X.d X.e (X.y 0) (X.wt 0) (X.y (-1)) (X.wt (-1)) := by
    unfold kappa; rw [if_neg (by omega), if_neg (by omega)]
  have hs : ∀ d1 dm, pm d1 → pm dm →
      ∑ᶠ v, X.tv d1 dm v = ∑ᶠ v, X.tauv v + tt (X.wt 0) (X.wt (-1)) (-d1 + dm) :=
    fun d1 dm p1 p2 => by
      rw [X.sum_tv_zero d1 dm p1 p2 hk (by omega), X.tv_zero_eq hk]
  rw [hkap]
  constructor
  · obtain ⟨d1, dm, i1, im, p1, p2, c1, c2, c3, c4, c5, c6, hn⟩ := L.1
    refine ⟨d1, dm, i1, im, p1, p2, ?_⟩
    have := (X.k0_iff hk d1 dm i1 im p1 p2).2 ⟨c1, c2, c3, c4, c5, c6⟩
    refine ⟨this.1, this.2, ?_⟩
    rw [hs d1 dm p1 p2]; omega
  · rintro n ⟨d1, dm, i1, im, p1, p2, hA, hI, rfl⟩
    have := (X.k0_iff hk d1 dm i1 im p1 p2).1 ⟨hA, hI⟩
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := this
    have hm := L.2 (show (tt (X.wt 0) (X.wt (-1)) (-d1 + dm) + Ps d1 i1 + Pe X.d X.e dm im) ∈
      cost0 X.d X.e (X.y 0) (X.y (-1)) (X.wt 0) (X.wt (-1)) from
      ⟨d1, dm, i1, im, p1, p2, c1, c2, c3, c4, c5, c6, rfl⟩)
    rw [hs d1 dm p1 p2]; omega

theorem least_kne (hk : X.k ≠ 0) (ks ke : ℕ)
    (LS : IsLeast (costS (X.y 0) (X.y (-1)) (X.wt 0) (X.wt (-1))) ks)
    (LE : IsLeast (costE X.d X.e (X.y X.k) (X.y (X.k - 1)) (X.wt X.k) (X.wt (X.k - 1))) ke) :
    IsLeast X.costs (∑ᶠ v, X.tauv v + (ks + ke)) := by
  have hs : ∀ d1 dm, pm d1 → pm dm →
      ∑ᶠ v, X.tv d1 dm v = ∑ᶠ v, X.tauv v + tt (X.wt 0) (X.wt (-1)) (-d1) +
        tt (X.wt X.k) (X.wt (X.k - 1)) dm :=
    fun d1 dm p1 p2 => by
      rw [X.sum_tv_nz d1 dm p1 p2 hk, X.tv_zero_ne hk, X.tv_k_ne hk]
  constructor
  · obtain ⟨d1, i1, p1, hS, hsn⟩ := LS.1
    obtain ⟨dm, im, p2, hE, hen⟩ := LE.1
    refine ⟨d1, dm, i1, im, p1, p2, ?_, ?_, ?_⟩
    · have a1 := (X.k_ne_iff_s hk d1 p1).2 (by
        rcases hS with ⟨h, h2, _⟩ | ⟨h, h2, _⟩
        · exact Or.inl ⟨h, h2⟩
        · exact Or.inr ⟨h, h2⟩)
      have a2 := (X.k_ne_iff_e hk dm p2).2 (by
        rcases hE with ⟨h, h2, _⟩ | ⟨h, h2, _⟩
        · exact Or.inl ⟨h, h2⟩
        · exact Or.inr ⟨h, h2⟩)
      exact ⟨a1.1, a2.1, fun h => a1.2 ⟨h.2.1, h.2.2⟩, fun h => a2.2 ⟨h.2.1, h.2.2⟩,
        fun h => hk h.1⟩
    · refine ⟨?_, ?_, ?_⟩
      · rcases hS with ⟨rfl, _, h⟩ | ⟨rfl, _, h⟩
        · rw [e1_one]; exact h
        · rw [e1_neg]; exact h
      · rcases hE with ⟨rfl, _, h⟩ | ⟨rfl, _, h⟩
        · rw [X.em_neg]; exact h
        · rw [X.em_one]; exact h
      · intro heq hy0
        have hp := X.hpar (e1 d1)
        rcases p1 with rfl | rfl <;> rcases p2 with rfl | rfl <;>
          simp only [e1_one, e1_neg, X.em_one, X.em_neg] at heq hy0 hp <;> omega
    · rw [hs d1 dm p1 p2]; omega
  · rintro n ⟨d1, dm, i1, im, p1, p2, hA, hI, rfl⟩
    obtain ⟨A1, A2, A3, A4, A5⟩ := hA
    obtain ⟨I1, I2, I3⟩ := hI
    have a1 := (X.k_ne_iff_s hk d1 p1).1 ⟨A1, fun h => A3 ⟨hk, h.1, h.2⟩⟩
    have a2 := (X.k_ne_iff_e hk dm p2).1 ⟨A2, fun h => A4 ⟨hk, h.1, h.2⟩⟩
    have mS : (tt (X.wt 0) (X.wt (-1)) (-d1) + Ps d1 i1) ∈
        costS (X.y 0) (X.y (-1)) (X.wt 0) (X.wt (-1)) := by
      refine ⟨d1, i1, p1, ?_, rfl⟩
      rcases a1 with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · rw [e1_one] at I1; exact Or.inl ⟨rfl, h, I1⟩
      · rw [e1_neg] at I1; exact Or.inr ⟨rfl, h, I1⟩
    have mE : (tt (X.wt X.k) (X.wt (X.k - 1)) dm + Pe X.d X.e dm im) ∈
        costE X.d X.e (X.y X.k) (X.y (X.k - 1)) (X.wt X.k) (X.wt (X.k - 1)) := by
      refine ⟨dm, im, p2, ?_, rfl⟩
      rcases a2 with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · rw [X.em_neg] at I2; exact Or.inl ⟨rfl, h, I2⟩
      · rw [X.em_one] at I2; exact Or.inr ⟨rfl, h, I2⟩
    have h1 := LS.2 mS
    have h2 := LE.2 mE
    rw [hs d1 dm p1 p2]; omega

end St
end HTWM
