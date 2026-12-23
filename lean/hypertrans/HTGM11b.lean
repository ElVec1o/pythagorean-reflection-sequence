import HTGM10
import HTGM11

/-!
# HTGM11b: the closed vectors, and the sum (S) in closed form

Power series only.  Let `G, U : ℤ → R⟦X⟧` satisfy the two local equations (E1), (E2) of the growth problem
(`HTGM9` proves them for the generating vectors of the half sequences).  Then, by `x`-adic uniqueness
(`HTGM10.local_unique`), `G_p = C g_{|p|}` and `U_p = C ũ_{idx p}`, and the sum
`∑_{a ∈ ℤ} P_a (2 U_{a+1} - G_{a+1} - G_a)` telescopes to `UUcl κ`, the closed form of Theorem 6.4 (`thm:closed`).
The sum over `ℤ` is written `t 0 + ∑_{n ≥ 0} (t (n+1) + t (-(n+1)))`.
-/

namespace HTGM

open PowerSeries HT

noncomputable section

variable {R : Type*} [CommRing R] (k : R)

/-- the exponent of `D_B`: `2` at `0`, `2|a|` elsewhere -/
def dBz (a : ℤ) : ℕ := if a = 0 then 2 else 2 * a.natAbs

lemma dBz_ne (a : ℤ) : dBz a ≠ 0 := by unfold dBz; split_ifs <;> omega

/-- `Δ_0 = (1 + q - (1-q) κ q) g_0 - 2 x g_1` -/
def Dl0 : PowerSeries R := (1 + X ^ 2 - (1 - X ^ 2) * C k * X ^ 2) * g k 0 - 2 * X * g k 1

/-- `C = (1-q)² / Δ_0` -/
def Cc : PowerSeries R := (1 - X ^ 2) ^ 2 * invOfUnit (Dl0 k) 1

/-- `α = ((x + (1+x) κ) g_0 - g_1) / (h_0 - h_1)` -/
def al : PowerSeries R := ((X + (1 + X) * C k) * g k 0 - g k 1) * invOfUnit (h k 0 - h k 1) 1

lemma Cc_spec : Cc k * ((1 + X ^ 2 - (1 - X ^ 2) * C k * X ^ 2) * g k 0 - 2 * X * g k 1) = (1 - X ^ 2) ^ 2 := by
  have h1 : Dl0 k * invOfUnit (Dl0 k) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ _ (by simp [Dl0, const_g0])
  unfold Cc
  unfold Dl0 at h1 ⊢
  linear_combination (1 - X ^ 2) ^ 2 * h1

lemma al_spec : al k * (h k 0 - h k 1) = (X + (1 + X) * C k) * g k 0 - g k 1 := by
  have h1 : (h k 0 - h k 1) * invOfUnit (h k 0 - h k 1) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ _ (by simp [h, const_S])
  unfold al
  linear_combination ((X + (1 + X) * C k) * g k 0 - g k 1) * h1

/-- the data of `HTGM11` for the series `g`, `h` -/
def dat : Dat (PowerSeries R) where
  x := X
  k := C k
  u := uS R
  w := wS R
  α := al k
  Cc := Cc k
  g := g k
  h := h k
  hu := uS_spec
  hw := wS_spec
  hg := g_rec k
  hh := h_rec k
  hC := Cc_spec k
  hα := al_spec k

/-- `ũ_n`, so that `U_p = C ũ_{idx p}` -/
def ut (n : ℕ) : PowerSeries R := (dat k).ut n

/-- the index with `U_p = C ũ_{idx p}`: `p - 1` for `p ≥ 1`, `-p` for `p ≤ 0` -/
def idx (p : ℤ) : ℕ := (2 * p - 1).natAbs / 2

/-- the closed vector `G` -/
def Gh (p : ℤ) : PowerSeries R := Cc k * g k p.natAbs
/-- the closed vector `U` -/
def Uh (p : ℤ) : PowerSeries R := Cc k * ut k (idx p)

/-- `P_a = κ D_B(a) G_a + (1-q) [a = 0]` -/
def Pv (G : ℤ → PowerSeries R) (a : ℤ) : PowerSeries R :=
  C k * X ^ dBz a * G a + (1 - X ^ 2) * (if a = 0 then 1 else 0)

lemma ut_rec (n : ℕ) : X * (ut k (n + 2) + ut k n) =
    (1 + X ^ 2 - (1 - X ^ 2) * C k * X ^ (2 * n + 3)) * ut k (n + 1) -
      (1 - X ^ 2) * C k * (X ^ (2 * n + 4) * g k (n + 2) + X ^ (2 * n + 2) * g k (n + 1)) :=
  (dat k).ut_rec n

lemma ut_rec0 : X * (Cc k * ut k 1 + Cc k * ut k 0) =
    (1 + X ^ 2 - (1 - X ^ 2) * C k * X) * (Cc k * ut k 0) -
      (1 - X ^ 2) * (C k * X ^ 2 * Cc k * g k 1 + C k * X ^ 2 * Cc k * g k 0 + (1 - X ^ 2)) :=
  (dat k).ut_rec0

lemma Gh_eq (p : ℤ) : X * (Gh k (p + 1) + Gh k (p - 1)) =
    (1 + X ^ 2 - (1 - X ^ 2) * C k * X ^ dBz p) * Gh k p - (1 - X ^ 2) ^ 2 * (if p = 0 then 1 else 0) := by
  rcases lt_trichotomy p 0 with hp | hp | hp
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, p = -((n : ℤ) + 1) := ⟨(-p - 1).toNat, by omega⟩
    have e1 : (-((n : ℤ) + 1) + 1).natAbs = n := by omega
    have e2 : (-((n : ℤ) + 1) - 1).natAbs = n + 2 := by omega
    have e3 : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
    have e4 : dBz (-((n : ℤ) + 1)) = 2 * (n + 1) := by
      unfold dBz; rw [if_neg (by omega), e3]
    simp only [Gh, e1, e2, e3, e4, if_neg (show ¬ (-((n : ℤ) + 1)) = 0 by omega)]
    linear_combination Cc k * g_rec k n
  · subst hp
    have e4 : dBz 0 = 2 := rfl
    simp only [Gh, e4, if_pos, zero_add, zero_sub, Int.natAbs_neg, Int.natAbs_one, Int.natAbs_zero]
    linear_combination -Cc_spec k
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, p = (n : ℤ) + 1 := ⟨(p - 1).toNat, by omega⟩
    have e1 : ((n : ℤ) + 1 + 1).natAbs = n + 2 := by omega
    have e2 : ((n : ℤ) + 1 - 1).natAbs = n := by omega
    have e3 : ((n : ℤ) + 1).natAbs = n + 1 := by omega
    have e4 : dBz ((n : ℤ) + 1) = 2 * (n + 1) := by
      unfold dBz; rw [if_neg (by omega), e3]
    simp only [Gh, e1, e2, e3, e4, if_neg (show ¬ ((n : ℤ) + 1) = 0 by omega)]
    linear_combination Cc k * g_rec k n

lemma Uh_eq (p : ℤ) : X * (Uh k (p + 1) + Uh k (p - 1)) =
    (1 + X ^ 2 - (1 - X ^ 2) * C k * X ^ (2 * p - 1).natAbs) * Uh k p -
      (1 - X ^ 2) * (Pv k (Gh k) p + Pv k (Gh k) (p - 1)) := by
  have hC0 := ut_rec0 k
  by_cases h2 : 2 ≤ p
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, p = (n : ℤ) + 2 := ⟨(p - 2).toNat, by omega⟩
    have i1 : idx ((n : ℤ) + 2 + 1) = n + 2 := by unfold idx; omega
    have i2 : idx ((n : ℤ) + 2 - 1) = n := by unfold idx; omega
    have i3 : idx ((n : ℤ) + 2) = n + 1 := by unfold idx; omega
    have i4 : (2 * ((n : ℤ) + 2) - 1).natAbs = 2 * n + 3 := by omega
    have e1 : ((n : ℤ) + 2).natAbs = n + 2 := by omega
    have e2 : ((n : ℤ) + 2 - 1).natAbs = n + 1 := by omega
    have e4 : dBz ((n : ℤ) + 2) = 2 * n + 4 := by unfold dBz; rw [if_neg (by omega), e1]; ring
    have e5 : dBz ((n : ℤ) + 2 - 1) = 2 * n + 2 := by unfold dBz; rw [if_neg (by omega), e2]; ring
    simp only [Uh, Pv, Gh, i1, i2, i3, i4, e1, e2, e4, e5, if_neg (show ¬ ((n : ℤ) + 2) = 0 by omega),
      if_neg (show ¬ ((n : ℤ) + 2 - 1) = 0 by omega)]
    linear_combination Cc k * ut_rec k n
  by_cases h1 : p = 1
  · subst h1
    have i1 : idx ((1 : ℤ) + 1) = 1 := by unfold idx; omega
    have i2 : idx ((1 : ℤ) - 1) = 0 := by unfold idx; omega
    have i3 : idx (1 : ℤ) = 0 := by unfold idx; omega
    have i4 : (2 * (1 : ℤ) - 1).natAbs = 1 := by omega
    have e4 : dBz (1 : ℤ) = 2 := rfl
    have e5 : dBz ((1 : ℤ) - 1) = 2 := rfl
    simp only [Uh, Pv, Gh, i1, i2, i3, i4, e4, e5, if_neg (show ¬ (1 : ℤ) = 0 by omega),
      if_pos (show (1 : ℤ) - 1 = 0 by omega), Int.natAbs_one, show ((1 : ℤ) - 1).natAbs = 0 by omega]
    linear_combination hC0
  by_cases h0 : p = 0
  · subst h0
    have i1 : idx ((0 : ℤ) + 1) = 0 := by unfold idx; omega
    have i2 : idx ((0 : ℤ) - 1) = 1 := by unfold idx; omega
    have i3 : idx (0 : ℤ) = 0 := by unfold idx; omega
    have i4 : (2 * (0 : ℤ) - 1).natAbs = 1 := by omega
    have e4 : dBz (0 : ℤ) = 2 := rfl
    have e5 : dBz ((0 : ℤ) - 1) = 2 := rfl
    simp only [Uh, Pv, Gh, i1, i2, i3, i4, e4, e5, if_pos, if_neg (show ¬ (0 : ℤ) - 1 = 0 by omega),
      Int.natAbs_zero, show ((0 : ℤ) - 1).natAbs = 1 by omega]
    linear_combination hC0
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, p = -((n : ℤ) + 1) := ⟨(-p - 1).toNat, by omega⟩
    have i1 : idx (-((n : ℤ) + 1) + 1) = n := by unfold idx; omega
    have i2 : idx (-((n : ℤ) + 1) - 1) = n + 2 := by unfold idx; omega
    have i3 : idx (-((n : ℤ) + 1)) = n + 1 := by unfold idx; omega
    have i4 : (2 * (-((n : ℤ) + 1)) - 1).natAbs = 2 * n + 3 := by omega
    have e1 : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
    have e2 : (-((n : ℤ) + 1) - 1).natAbs = n + 2 := by omega
    have e4 : dBz (-((n : ℤ) + 1)) = 2 * n + 2 := by unfold dBz; rw [if_neg (by omega), e1]; ring
    have e5 : dBz (-((n : ℤ) + 1) - 1) = 2 * n + 4 := by unfold dBz; rw [if_neg (by omega), e2]; ring
    simp only [Uh, Pv, Gh, i1, i2, i3, i4, e1, e2, e4, e5, if_neg (show ¬ (-((n : ℤ) + 1)) = 0 by omega),
      if_neg (show ¬ (-((n : ℤ) + 1) - 1) = 0 by omega)]
    linear_combination Cc k * ut_rec k n

lemma V_dvd (a : ℕ) : X ^ a ∣ (dat k).V a := by
  have hg : ∀ b, a ≤ b → X ^ a ∣ g k b := fun b hb => (pow_dvd_pow _ hb).trans (g_dvd k b)
  have hh : ∀ b, a ≤ b → X ^ a ∣ h k b := fun b hb => (pow_dvd_pow _ hb).trans (h_dvd k b)
  have hJ : ∀ b, a ≤ b → X ^ a ∣ (dat k).J b := by
    intro b hb
    have e : (dat k).J b = g k b * (X * g k b - (1 + X ^ 2 - (1 - X ^ 2) * C k * X ^ (2 * b)) * g k (b + 1)) +
        g k (b + 1) * (X * g k (b + 1)) := by
      simp only [Dat.J, dat]; ring
    rw [e]
    exact ((hg b hb).mul_right _).add ((hg (b + 1) (by omega)).mul_right _)
  have hN : X ^ a ∣ (dat k).N a := ((hg a le_rfl).mul_right _).sub ((hg (a + 1) (by omega)).mul_right _)
  have hN' : X ^ a ∣ (dat k).N' a := ((hh a le_rfl).mul_right _).sub ((hh (a + 1) (by omega)).mul_right _)
  exact (((hJ a le_rfl).mul_left _).sub (hJ (a + 1) (by omega))).mul_left _ |>.sub
    (((hN.mul_left _).add (hN'.mul_left _)).mul_left _)

/-- the summand of (S) -/
def tS (G U : ℤ → PowerSeries R) (a : ℤ) : PowerSeries R :=
  Pv k G a * (2 * U (a + 1) - (G (a + 1) + G a))

/-- **Closed form of the sum (S).**  If `G`, `U` solve the local equations (E1), (E2), then the sum over `ℤ`
of `P_a (2 U_{a+1} - G_{a+1} - G_a)` is the closed form `UUcl κ` of Theorem 6.4. -/
theorem closed_sum (G U : ℤ → PowerSeries R)
    (hG : ∀ p, X * (G (p + 1) + G (p - 1)) =
      (1 + X ^ 2 - (1 - X ^ 2) * C k * X ^ dBz p) * G p - (1 - X ^ 2) ^ 2 * (if p = 0 then 1 else 0))
    (hU : ∀ p, X * (U (p + 1) + U (p - 1)) =
      (1 + X ^ 2 - (1 - X ^ 2) * C k * X ^ (2 * p - 1).natAbs) * U p -
        (1 - X ^ 2) * (Pv k G p + Pv k G (p - 1))) :
    tS k G U 0 + qsum (fun n : ℕ => tS k G U ((n : ℤ) + 1) + tS k G U (-((n : ℤ) + 1))) = UUcl k := by
  have hGe : G = Gh k := by
    funext p
    have := local_unique (D := fun p => G p - Gh k p)
      (e := fun p => 1 + X ^ 2 - (1 - X ^ 2) * C k * X ^ dBz p) (by intro p; simp [dBz_ne])
      (by intro p; linear_combination hG p - Gh_eq k p) p
    exact sub_eq_zero.1 this
  subst hGe
  have hUe : U = Uh k := by
    funext p
    have := local_unique (D := fun p => U p - Uh k p)
      (e := fun p => 1 + X ^ 2 - (1 - X ^ 2) * C k * X ^ (2 * p - 1).natAbs)
      (by intro p; simp [show (2 * p - 1).natAbs ≠ 0 by omega])
      (by intro p; linear_combination hU p - Uh_eq k p) p
    exact sub_eq_zero.1 this
  subst hUe
  have hstep : ∀ n : ℕ, tS k (Gh k) (Uh k) ((n : ℤ) + 1) + tS k (Gh k) (Uh k) (-((n : ℤ) + 1)) =
      Cc k ^ 2 * (dat k).V n - Cc k ^ 2 * (dat k).V (n + 1) := by
    intro n
    have i1 : idx ((n : ℤ) + 1 + 1) = n + 1 := by unfold idx; omega
    have i2 : idx (-((n : ℤ) + 1) + 1) = n := by unfold idx; omega
    have e1 : ((n : ℤ) + 1 + 1).natAbs = n + 2 := by omega
    have e2 : ((n : ℤ) + 1).natAbs = n + 1 := by omega
    have e3 : (-((n : ℤ) + 1) + 1).natAbs = n := by omega
    have e4 : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
    have e5 : dBz ((n : ℤ) + 1) = 2 * n + 2 := by unfold dBz; rw [if_neg (by omega), e2]; ring
    have e6 : dBz (-((n : ℤ) + 1)) = 2 * n + 2 := by unfold dBz; rw [if_neg (by omega), e4]; ring
    have ht : C k * X ^ (2 * n + 2) * g k (n + 1) *
        (2 * ut k (n + 1) + 2 * ut k n - g k (n + 2) - 2 * g k (n + 1) - g k n) =
          (dat k).V n - (dat k).V (n + 1) := (dat k).tele n
    simp only [tS, Pv, Gh, Uh, i1, i2, e1, e2, e3, e4, e5, e6, if_neg (show ¬ ((n : ℤ) + 1) = 0 by omega),
      if_neg (show ¬ (-((n : ℤ) + 1)) = 0 by omega)]
    linear_combination Cc k ^ 2 * ht
  rw [qsum_congr hstep, qsum_telescope (V := fun s => Cc k ^ 2 * (dat k).V s)
    (fun s => (V_dvd k s).mul_left _) (fun s => rfl)]
  have hfin : (C k * X ^ 2 * (Cc k * g k 0) + (1 - X ^ 2)) * (2 * (Cc k * ut k 0) - Cc k * (g k 1 + g k 0)) +
      Cc k ^ 2 * (dat k).V 0 = Xf' (C k) X (rS k) (oS k) (uS R) (wS R) (dS k) (mS k) :=
    (dat k).final_alg (rS k) (oS k) (dS k) (mS k) (g_one k) (h_one k) (dS_spec k) (mS_spec k)
  have hX : Xf' (C k) X (rS k) (oS k) (uS R) (wS R) (dS k) (mS k) = UUcl k := rfl
  rw [← hX, ← hfin]
  have i1 : idx (1 : ℤ) = 0 := by unfold idx; omega
  have e4 : dBz (0 : ℤ) = 2 := rfl
  simp only [tS, Pv, Gh, Uh, i1, e4, if_pos, zero_add, Int.natAbs_one, Int.natAbs_zero]
  ring

end

end HTGM

#print axioms HTGM.closed_sum
