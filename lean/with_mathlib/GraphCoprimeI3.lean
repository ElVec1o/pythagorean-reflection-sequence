import GraphCoprimeS4
import GraphCoprimeI2

/-! GraphCoprimeI3: degree case analysis; irreducibility from the specialisation data. -/

namespace GraphCoprime

open Classical

theorem tau_ne_zero {n : ℕ} (u : Fin n) {g : RR n} (hg : g ≠ 0) : tau u g ≠ 0 := by
  intro h; apply hg
  have := RingHom.congr_fun (ev1_tau u) g
  simp only [RingHom.comp_apply, h, map_zero, RingHom.id_apply] at this
  exact this.symm

theorem tau_free {n : ℕ} (u : Fin n) {g : RR n} (hg : (tau u g).natDegree = 0) :
    psi0 u g = g := by
  obtain ⟨a, ha⟩ : ∃ a, tau u g = Polynomial.C a :=
    ⟨_, Polynomial.eq_C_of_natDegree_eq_zero hg⟩
  have h1 := RingHom.congr_fun (ev1_tau u) g
  have h0 := RingHom.congr_fun (ev0_tau u) g
  simp only [RingHom.comp_apply, ha, Polynomial.coe_evalRingHom, Polynomial.eval_C,
    RingHom.id_apply] at h1 h0
  exact h0.symm.trans h1

theorem free_factor {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) (g h : RR n)
    (hf : fPoly G = g * h) (hg : (tau u g).natDegree = 0)
    (hNon : ∃ w : Fin n, G.Adj u w)
    (hReach : ∀ i j, G.Adj i j → G.Reachable i u ∨ G.Reachable j u) : IsUnit g := by
  refine lem_coprime' G u hNon hReach ⟨h, hf⟩ ⟨psi0 u h, ?_⟩
  rw [← psi0_fPoly, hf, map_mul, tau_free u hg]

theorem natDeg_tau_f {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) (ρ : RR n →+* ℤ)
    (h2 : ρ (fPoly G - fPoly (vertDel G u)) = -2) : (tau u (fPoly G)).natDegree = 2 := by
  rw [tau_fPoly]
  have hne : fPoly G - fPoly (vertDel G u) ≠ 0 := by
    intro h; rw [h] at h2; simp at h2
  have e : Polynomial.C (fPoly (vertDel G u)) +
      Polynomial.C (fPoly G - fPoly (vertDel G u)) * Polynomial.X ^ 2 =
      Polynomial.C (fPoly G - fPoly (vertDel G u)) * Polynomial.X ^ 2 +
        Polynomial.C 0 * Polynomial.X + Polynomial.C (fPoly (vertDel G u)) := by
    simp; ring
  rw [e]
  exact Polynomial.natDegree_quadratic hne

theorem case11 {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) (g h : RR n)
    (hf : fPoly G = g * h) (hg : (tau u g).natDegree = 1) (hh : (tau u h).natDegree = 1)
    (ρ : RR n →+* ℤ) (h0 : ρ (fPoly (vertDel G u)) = 1)
    (h2 : ρ (fPoly G - fPoly (vertDel G u)) = -2) : False := by
  obtain ⟨a1, a0, hg'⟩ : ∃ a1 a0, tau u g = Polynomial.C a1 * Polynomial.X + Polynomial.C a0 :=
    ⟨_, _, Polynomial.eq_X_add_C_of_natDegree_le_one hg.le⟩
  obtain ⟨b1, b0, hh'⟩ : ∃ a1 a0, tau u h = Polynomial.C a1 * Polynomial.X + Polynomial.C a0 :=
    ⟨_, _, Polynomial.eq_X_add_C_of_natDegree_le_one hh.le⟩
  have E : tau u (fPoly G) = tau u g * tau u h := by rw [hf, map_mul]
  rw [tau_fPoly, hg', hh'] at E
  set F0 := fPoly (vertDel G u) with hF0
  set F2 := fPoly G - F0 with hF2
  have E' : Polynomial.C F0 + Polynomial.C F2 * Polynomial.X ^ 2 =
      Polynomial.C (a1 * b1) * Polynomial.X ^ 2 +
        Polynomial.C (a1 * b0 + a0 * b1) * Polynomial.X + Polynomial.C (a0 * b0) := by
    rw [E]; simp only [map_mul, map_add]; ring
  obtain ⟨m2, hm2⟩ : ∃ m, m = a1 * b1 := ⟨_, rfl⟩
  obtain ⟨m1, hm1⟩ : ∃ m, m = a1 * b0 + a0 * b1 := ⟨_, rfl⟩
  obtain ⟨m0, hm0⟩ : ∃ m, m = a0 * b0 := ⟨_, rfl⟩
  rw [← hm2, ← hm1, ← hm0] at E'
  have c0 := congrArg (fun p => Polynomial.coeff p 0) E'
  have c1 := congrArg (fun p => Polynomial.coeff p 1) E'
  have c2 := congrArg (fun p => Polynomial.coeff p 2) E'
  simp [Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_X_pow] at c0 c1 c2
  have d0 := congrArg ρ c0
  have d1 := congrArg ρ c1
  have d2 := congrArg ρ c2
  simp only [map_mul, map_add, map_zero] at d0 d1 d2
  rw [h0] at d0
  rw [h2] at d2
  rw [hm2] at d2; rw [hm1] at d1; rw [hm0] at d0
  simp only [map_mul, map_add] at d0 d1 d2
  generalize ρ a0 = A0 at *
  generalize ρ a1 = A1 at *
  generalize ρ b0 = B0 at *
  generalize ρ b1 = B1 at *
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' d0.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hA : A1 = -B1 := by linarith
    subst hA
    have hB : B1 * B1 = 2 := by linarith
    have : B1 ≤ 1 := by nlinarith
    have : B1 ≥ -1 := by nlinarith
    have h3 : B1 = -1 ∨ B1 = 0 ∨ B1 = 1 := by omega
    rcases h3 with h3 | h3 | h3 <;> (subst h3; norm_num at hB)
  · have hA : A1 = -B1 := by linarith
    subst hA
    have hB : B1 * B1 = 2 := by linarith
    have : B1 ≤ 1 := by nlinarith
    have : B1 ≥ -1 := by nlinarith
    have h3 : B1 = -1 ∨ B1 = 0 ∨ B1 = 1 := by omega
    rcases h3 with h3 | h3 | h3 <;> (subst h3; norm_num at hB)

theorem irred_of_data {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n)
    (hNon : ∃ w : Fin n, G.Adj u w)
    (hReach : ∀ i j, G.Adj i j → G.Reachable i u ∨ G.Reachable j u)
    (ρ : RR n →+* ℤ) (h0 : ρ (fPoly (vertDel G u)) = 1)
    (h2 : ρ (fPoly G - fPoly (vertDel G u)) = -2) : Irreducible (fPoly G) := by
  have hdeg := natDeg_tau_f G u ρ h2
  refine ⟨fun hU => ?_, fun g h hf => ?_⟩
  · have := Polynomial.natDegree_eq_zero_of_isUnit (hU.map (tau u))
    omega
  · have hg0 : g ≠ 0 := by
      rintro rfl; exact fPoly_ne_zero G (by simpa using hf)
    have hh0 : h ≠ 0 := by
      rintro rfl; exact fPoly_ne_zero G (by simpa using hf)
    have hsum : (tau u g).natDegree + (tau u h).natDegree = 2 := by
      rw [← Polynomial.natDegree_mul (tau_ne_zero u hg0) (tau_ne_zero u hh0), ← map_mul,
        ← hf, hdeg]
    have hcases : ((tau u g).natDegree = 0 ∧ (tau u h).natDegree = 2) ∨
        ((tau u g).natDegree = 1 ∧ (tau u h).natDegree = 1) ∨
        ((tau u g).natDegree = 2 ∧ (tau u h).natDegree = 0) := by omega
    rcases hcases with ⟨hg, _⟩ | ⟨hg, hh⟩ | ⟨_, hh⟩
    · exact Or.inl (free_factor G u g h hf hg hNon hReach)
    · exact (case11 G u g h hf hg hh ρ h0 h2).elim
    · exact Or.inr (free_factor G u h g (by rw [hf, mul_comm]) hh hNon hReach)

end GraphCoprime

#print axioms GraphCoprime.irred_of_data
