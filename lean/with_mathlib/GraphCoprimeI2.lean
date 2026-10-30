import GraphCoprimeI1

/-! GraphCoprimeI2: the scaling hom tau and tau(f_G) = C f_{G-u} + T^2 C (f_G - f_{G-u}). -/

namespace GraphCoprime

open Classical

abbrev RR (n : ℕ) := MvPolynomial (Sym2 (Fin n)) ℤ

noncomputable def tau {n : ℕ} (u : Fin n) : RR n →+* Polynomial (RR n) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (fun e => if u ∈ e then Polynomial.C (MvPolynomial.X e) * Polynomial.X
      else Polynomial.C (MvPolynomial.X e))

theorem tau_X {n : ℕ} (u : Fin n) (e : Sym2 (Fin n)) :
    tau u (MvPolynomial.X e) = if u ∈ e then Polynomial.C (MvPolynomial.X e) * Polynomial.X
      else Polynomial.C (MvPolynomial.X e) := by
  simp [tau, MvPolynomial.eval₂Hom_X']

theorem tau_C {n : ℕ} (u : Fin n) (z : ℤ) :
    tau u (MvPolynomial.C z) = Polynomial.C (MvPolynomial.C z) := by
  simp [tau]

/-- evaluation at T = 1 undoes tau -/
theorem ev1_tau {n : ℕ} (u : Fin n) :
    (Polynomial.evalRingHom (1 : RR n)).comp (tau u) = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro z; simp [tau_C]
  · intro e; rw [RingHom.comp_apply, tau_X]; split_ifs <;> simp

/-- the hom killing all u-variables -/
noncomputable def psi0 {n : ℕ} (u : Fin n) : RR n →+* RR n :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun e => if u ∈ e then 0 else MvPolynomial.X e)

theorem ev0_tau {n : ℕ} (u : Fin n) :
    (Polynomial.evalRingHom (0 : RR n)).comp (tau u) = psi0 u := by
  apply MvPolynomial.ringHom_ext
  · intro z; simp [tau_C, psi0]
  · intro e
    rw [RingHom.comp_apply, tau_X, psi0, MvPolynomial.eval₂Hom_X']
    split_ifs <;> simp

theorem psi0_fPoly {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) :
    psi0 u (fPoly G) = fPoly (vertDel G u) := fPoly_eval_zero_vertDel G u

/-- main identity -/
theorem tau_fPoly {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) :
    tau u (fPoly G) = Polynomial.C (fPoly (vertDel G u)) +
      Polynomial.C (fPoly G - fPoly (vertDel G u)) * Polynomial.X ^ 2 := by
  set M : Matrix (Fin n) (Fin n) (RR n) := 1 - adjMatrix G with hM
  have hMuu : M u u = 1 := by simp [hM, adjMatrix]
  have key := det_scale_row_col M u hMuu ((M.map (tau u))) (by
    intro i j
    simp only [Matrix.map_apply, hM, Matrix.sub_apply, Matrix.one_apply, adjMatrix,
      Matrix.of_apply]
    by_cases hi : i = u
    · subst hi
      by_cases hj : j = i
      · subst hj; simp
      · have hij : i ≠ j := Ne.symm hj
        by_cases ha : G.Adj i j
        · simp [hj, hij, ha, tau_X, Sym2.mem_iff]
        · simp [hj, hij, ha]
    · by_cases hj : j = u
      · subst hj
        have hij : i ≠ j := hi
        by_cases ha : G.Adj i j
        · simp [hi, hij, ha, tau_X, Sym2.mem_iff]
        · simp [hi, hij, ha]
      · by_cases ha : G.Adj i j
        · have : u ∉ s(i, j) := by simp [Sym2.mem_iff]; tauto
          simp [hi, hj, ha, tau_X, this]
        · simp [hi, hj, ha])
  have h0 : tau u (fPoly G) = (M.map (tau u)).det := by
    simp [fPoly, hM, RingHom.map_det]
  have hc : (M.updateRow u (Pi.single u 1)).det = fPoly (vertDel G u) := by
    have e0 := congrArg (Polynomial.eval (0 : RR n)) (h0.trans key)
    have e1 : Polynomial.eval (0 : RR n) (tau u (fPoly G)) = psi0 u (fPoly G) := by
      rw [← ev0_tau]; rfl
    rw [e1, psi0_fPoly] at e0
    simpa using e0.symm
  rw [h0, key, hc]
  have : M.det = fPoly G := rfl
  rw [this]
  simp only [map_sub]
  ring

end GraphCoprime

#print axioms GraphCoprime.tau_fPoly
#print axioms GraphCoprime.ev1_tau
#print axioms GraphCoprime.ev0_tau
