import SF7

/-!
# SF8: the scalar formula

`master`: for every substitution `T` (`y = T.y`) and every ladder, with `q = x²`, `P = p_0 - A`,
`4 x (1-x)² C ((1-qy)A - qP)² φ(W) = RHSF`.
-/

namespace HT

open PowerSeries

noncomputable section

/-- M3's array `W_+ + W_- + W_0`; this is `M3Port.W` (`rfl`, in SF9). -/
def Warr : M3.PS := M3.add (M3.add (M3.Wp M3.Pc) (M3.Wm M3.Pc)) (M3.W0 M3.Pc)

/-- `(1-qy)² (Λ_y² E - R_y C)`, with `(1-qy) σ = -(1-y) q P`. -/
def RHSF {R : Type*} [CommRing R] (x y a p e c : R) : R :=
  ((1 - x ^ 2 * y) * ((1 + x) * a + 2 * x * (p - a)) - 2 * x * (1 - x) * ((1 - y) * x ^ 2 * (p - a))) ^ 2 * e -
    ((1 - x ^ 2 * y) ^ 2 * ((1 - 2 * x - x ^ 2 + 4 * x ^ 3 + 2 * x ^ 4) * a ^ 2 +
      2 * x * (1 + x ^ 2 + 2 * x ^ 4) * a * (p - a) + 4 * x ^ 3 * (p - a) ^ 2) -
      (1 - x ^ 2 * y) * (4 * x ^ 3 * (1 - x ^ 2) * ((1 - y) * x ^ 2 * (p - a)) * (x ^ 2 * a + (p - a)))) * c

namespace Tr
variable {A : Type*} [CommRing A] [IsDomain A] [CharZero A] (T : Tr A) (Λ : Ladder A)

omit [IsDomain A] [CharZero A] in
lemma pair_eq (P : ℕ → M3.PS) :
    2 * X * (T.φ (M3.Wp P) + T.φ (M3.Wm P)) = T.φ (M3.pairLam P) := by
  have h : M3.pairLam P = M3.mulMono 1 0 2 (M3.add (M3.Wp P) (M3.Wm P)) := by
    funext n m
    rcases n with _ | n
    · rw [(M3.pair_ord P).2.2 0 m (by omega)]; simp [M3.mulMono]
    · have := M3.Wpm_sum P n m
      simp only [M3.mulMono, M3.add, M3.shiftDown] at this ⊢
      rw [if_pos (by omega), Nat.add_sub_cancel, Nat.sub_zero, this]
  rw [h, T.mulMono, T.add]; push_cast; ring

/-- `4x(1-x)² D² φ(W) = Λ_y² E/C - R_y`. -/
theorem scalar (hP : M3.IsBulkSol M3.Pc) {Ci : PowerSeries A} (hCi : Λ.C * Ci = 1) :
    4 * X * (1 - X) ^ 2 * T.D Λ ^ 2 * T.φ Warr =
      T.Lam Λ ^ 2 * Λ.b 0 * Ci - Ry X (Λ.a 0) (PP Λ) (T.sg Λ) := by
  apply X_cancel
  rw [← T.VV_zero Λ hCi]
  have hsum := (M3.pair_summable M3.Pc).2.2
  have h1 : 2 * X * (1 - X) * T.D Λ ^ 2 * T.φ (M3.pairLam M3.Pc) = qsum fun s => T.lam Λ s * T.GG Λ Ci s := by
    rw [M3.pairLam, T.tsum hsum, qsum_mul_left (T.dvd hsum)]
    refine qsum_congr fun s => ?_
    rw [T.mul, ← T.lamV_sol Λ hP, ← T.GV_sol Λ hCi hP]; ring
  have hd1 : ∀ s, X ^ s ∣ T.lam Λ s * T.GG Λ Ci s := by
    intro s
    rw [T.GG_eq Λ hCi, Q_pow]
    exact (((pow_dvd_pow _ (by omega)).mul_left _).mul_right _).mul_left _
  have hd2 : ∀ s, X ^ s ∣ w0 Λ s := by
    intro s
    have h0 : (X : PowerSeries A) ^ s ∣ Q A ^ s := by rw [Q_pow]; exact pow_dvd_pow _ (by omega)
    refine h0.trans ⟨2 * Λ.p s ^ 2 + (1 + X ^ 2) * Λ.p s * (X ^ 2 * Λ.h s) +
      X * (Λ.p s + X ^ 2 * (X ^ 2 * Λ.h s)) * (Λ.p s + Λ.h s), ?_⟩
    rw [w0, w0F]; ring
  have hs : ∀ {f : ℕ → PowerSeries A}, (∀ s, X ^ s ∣ f s) → ∀ s, X ^ s ∣ f (s + 1) := fun h s =>
    (pow_dvd_pow _ (Nat.le_succ s)).trans (h _)
  have h2 : (1 - X) * qsum (fun s => T.lam Λ (s + 1) * T.GG Λ Ci (s + 1)) +
      4 * X ^ 2 * (1 - X) ^ 2 * qsum (fun s => w0 Λ (s + 1)) = T.VV Λ Ci 1 := by
    rw [qsum_mul_left (hs hd1), qsum_mul_left (hs hd2),
      ← qsum_add (fun s => (hs hd1 s).mul_left _) fun s => (hs hd2 s).mul_left _]
    refine (qsum_telescope (V := fun s => T.VV Λ Ci (s + 1)) (hs (T.VV_dvd Λ)) fun s => ?_).trans rfl
    rw [← T.VV_step]; ring
  rw [qsum_succ hd1] at h1
  have h3 := T.W0_sol Λ hP
  have h4 := T.pair_eq M3.Pc
  rw [Warr, T.add, T.add]
  linear_combination 2 * X * (1 - X) ^ 2 * T.D Λ ^ 2 * h4 + (1 - X) * h1 +
    4 * X ^ 2 * (1 - X) ^ 2 * h3 + h2

/-- **The scalar formula**, without denominators. -/
theorem master : 4 * X * (1 - X) ^ 2 * Λ.C * ((1 - X ^ 2 * T.y) * Λ.a 0 - X ^ 2 * (Λ.p 0 - Λ.a 0)) ^ 2 *
    T.φ Warr = RHSF X T.y (Λ.a 0) (Λ.p 0) (Λ.b 0) Λ.C := by
  obtain ⟨Ci, hCi⟩ : ∃ Ci, Λ.C * Ci = 1 := by
    have : IsUnit Λ.C := by rw [isUnit_iff_constantCoeff, Λ.cC]; exact isUnit_one
    exact this.exists_right_inv
  have h1 := T.scalar Λ M3.bulk_exists hCi
  have hg := T.hg
  have hD : (1 - X ^ 2 * T.y) * T.D Λ = (1 - X ^ 2 * T.y) * Λ.a 0 - X ^ 2 * (Λ.p 0 - Λ.a 0) := by
    rw [D]; linear_combination -(Λ.p 0 - Λ.a 0) * hg
  have hsg : (1 - X ^ 2 * T.y) * T.sg Λ = -((1 - T.y) * X ^ 2 * (Λ.p 0 - Λ.a 0)) := by
    rw [sg]; linear_combination -(1 - T.y) * (Λ.p 0 - Λ.a 0) * hg
  have hL : (1 - X ^ 2 * T.y) * T.Lam Λ = (1 - X ^ 2 * T.y) * ((1 + X) * Λ.a 0 + 2 * X * (Λ.p 0 - Λ.a 0)) -
      2 * X * (1 - X) * ((1 - T.y) * X ^ 2 * (Λ.p 0 - Λ.a 0)) := by
    rw [Lam]; linear_combination 2 * X * (1 - X) * hsg
  rw [← hD, RHSF, ← hL]
  rw [Ry] at h1
  linear_combination (1 - X ^ 2 * T.y) ^ 2 * Λ.C * h1 +
    (1 - X ^ 2 * T.y) ^ 2 * T.Lam Λ ^ 2 * Λ.b 0 * hCi -
    (1 - X ^ 2 * T.y) * Λ.C * (4 * X ^ 3 * (1 - X ^ 2) * (X ^ 2 * Λ.a 0 + (Λ.p 0 - Λ.a 0))) * hsg

end Tr

end

end HT
#print axioms HT.Tr.master
