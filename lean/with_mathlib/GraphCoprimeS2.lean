import GraphCoprimeS1
import GraphCoprimePendant

/-! GraphCoprimeS2: Lemma S (steps C onward). Narrow imports, no Mathlib.Tactic. -/

namespace GraphCoprime

open Classical MvPolynomial

theorem eval_fixes_of_free {n : ℕ} (Z : Sym2 (Fin n) → Prop)
    (g : Sym2 (Fin n) → MvPolynomial (Sym2 (Fin n)) ℤ)
    (hg : ∀ e, ¬ Z e → g e = MvPolynomial.X e)
    (d : MvPolynomial (Sym2 (Fin n)) ℤ)
    (hfree : ∀ e, Z e → MvPolynomial.degreeOf e d = 0) :
    MvPolynomial.eval₂Hom MvPolynomial.C g d = d := by
  have hid : ∀ f : MvPolynomial (Sym2 (Fin n)) ℤ,
      MvPolynomial.eval₂Hom MvPolynomial.C MvPolynomial.X f = f := by
    intro f
    apply MvPolynomial.induction_on f
    · intro a; simp
    · intro p q hp hq; simp [map_add, hp, hq]
    · intro p i hp; simp [map_mul, hp, MvPolynomial.eval₂Hom_X']
  conv_rhs => rw [← hid d]
  apply MvPolynomial.eval₂Hom_congr' rfl _ rfl
  intro e he _
  by_cases hZ : Z e
  · exfalso; exact (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp he) (hfree e hZ)
  · exact hg e hZ

theorem free_of_dvd_delS {n : ℕ} (H : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (d : MvPolynomial (Sym2 (Fin n)) ℤ) (hS : ∀ s ∈ S, d ∣ fPoly (vertDel H s)) :
    ∀ e : Sym2 (Fin n), (∃ s ∈ S, s ∈ e) → MvPolynomial.degreeOf e d = 0 := by
  intro e ⟨s, hs, hse⟩
  have hne : fPoly (vertDel H s) ≠ 0 := by
    intro h; have := fPoly_constantTerm (vertDel H s)
    rw [h, map_zero] at this; exact one_ne_zero this.symm
  induction e using Sym2.ind with
  | h a b =>
    rcases Sym2.mem_iff.mp hse with h | h
    · rw [← h]
      exact dvd_degreeOf_zero s(s, b) d _ (hS s hs) (fPoly_vertDel_degreeOf_uvar H s b) hne
    · rw [← h, Sym2.eq_swap]
      exact dvd_degreeOf_zero s(s, a) d _ (hS s hs) (fPoly_vertDel_degreeOf_uvar H s a) hne

theorem dvd_fPoly_delSet {n : ℕ} (H : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (d : MvPolynomial (Sym2 (Fin n)) ℤ) (hH : d ∣ fPoly H)
    (hS : ∀ s ∈ S, d ∣ fPoly (vertDel H s)) : d ∣ fPoly (delSet H S) := by
  have hfree := free_of_dvd_delS H S d hS
  have h1 : psiS S d = d :=
    eval_fixes_of_free (n := n) (fun e => ∃ s ∈ S, s ∈ e)
      (fun e => if ∃ s ∈ S, s ∈ e then 0 else MvPolynomial.X e)
      (fun e he => if_neg he) d hfree
  obtain ⟨g, hg⟩ := hH
  have := congrArg (psiS S) hg
  rw [map_mul, h1, fPoly_eval_subgraph] at this
  exact ⟨psiS S g, this⟩

/-- K plus the edge ab (a ≠ b). -/
def addEdge {n : ℕ} (K : SimpleGraph (Fin n)) (a b : Fin n) (hab : a ≠ b) : SimpleGraph (Fin n) where
  Adj i j := K.Adj i j ∨ s(i, j) = s(a, b)
  symm := fun {i j} h => by
    rcases h with h | h
    · exact Or.inl h.symm
    · exact Or.inr (by rw [Sym2.eq_swap]; exact h)
  loopless := ⟨fun v h => by
    rcases h with h | h
    · exact K.loopless.irrefl v h
    · rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hab (h1.symm.trans h2)
      · exact hab (h2.symm.trans h1)⟩

noncomputable def psiSY {n : ℕ} (S : Finset (Fin n)) (s y : Fin n) :
    MvPolynomial (Sym2 (Fin n)) ℤ →+* MvPolynomial (Sym2 (Fin n)) ℤ :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun e => if e = s(s, y) then 1 else if ∃ t ∈ S, t ∈ e then 0 else MvPolynomial.X e)

noncomputable def chiE {n : ℕ} (e0 : Sym2 (Fin n)) :
    MvPolynomial (Sym2 (Fin n)) ℤ →+* MvPolynomial (Sym2 (Fin n)) ℤ :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun e => if e = e0 then 1 else MvPolynomial.X e)

theorem psiSY_X {n : ℕ} (S : Finset (Fin n)) (s y : Fin n) (e : Sym2 (Fin n)) :
    psiSY S s y (MvPolynomial.X e) =
      if e = s(s, y) then 1 else if ∃ t ∈ S, t ∈ e then 0 else MvPolynomial.X e := by
  simp [psiSY, MvPolynomial.eval₂Hom_X']

theorem chiE_X {n : ℕ} (e0 e : Sym2 (Fin n)) :
    chiE e0 (MvPolynomial.X e) = if e = e0 then 1 else MvPolynomial.X e := by
  simp [chiE, MvPolynomial.eval₂Hom_X']

theorem fPoly_eval_pendant {n : ℕ} (H : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (s y : Fin n) (hs : s ∈ S) (hy : y ∉ S) (hadj : H.Adj s y) :
    psiSY S s y (fPoly H) = fPoly (delSet H S) - fPoly (vertDel (delSet H S) y) := by
  have hsy : s ≠ y := hadj.ne
  have hKs : ∀ v, ¬ (delSet H S).Adj s v := fun v h => h.2.1 hs
  have hDeg : ∀ v, (addEdge (delSet H S) s y hsy).Adj s v → v = y := by
    intro v h
    rcases h with h | h
    · exact absurd h (hKs v)
    · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · exact absurd h1 hsy
  have hAdjG : (addEdge (delSet H S) s y hsy).Adj s y := Or.inr rfl
  have hv : vertDel (addEdge (delSet H S) s y hsy) s = delSet H S := by
    ext i j
    simp only [vertDel_adj]
    constructor
    · rintro ⟨h | h, hi, hj⟩
      · exact h
      · exfalso
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hi h1
        · exact hj h2
    · intro h
      refine ⟨Or.inl h, ?_, ?_⟩
      · intro hi; rw [hi] at h; exact hKs j h
      · intro hj; rw [hj] at h; exact hKs i h.symm
  have hp := fPoly_pendant (addEdge (delSet H S) s y hsy) s y hAdjG hDeg
  simp only [bothDel, hv] at hp
  have hf1 : MvPolynomial.degreeOf s(s, y) (fPoly (delSet H S)) = 0 := by
    have := fPoly_vertDel_degreeOf_uvar (addEdge (delSet H S) s y hsy) s y
    rwa [hv] at this
  have hf2 : MvPolynomial.degreeOf s(s, y) (fPoly (vertDel (delSet H S) y)) = 0 := by
    have := fPoly_vertDel_degreeOf_uvar (delSet H S) y s
    rwa [Sym2.eq_swap] at this
  have hχ1 : chiE s(s, y) (fPoly (delSet H S)) = fPoly (delSet H S) :=
    eval_fixes_of_free (fun e => e = s(s, y)) _ (fun e he => if_neg he) _
      (fun e he => by rw [he]; exact hf1)
  have hχ2 : chiE s(s, y) (fPoly (vertDel (delSet H S) y)) = fPoly (vertDel (delSet H S) y) :=
    eval_fixes_of_free (fun e => e = s(s, y)) _ (fun e he => if_neg he) _
      (fun e he => by rw [he]; exact hf2)
  have key : ∀ i j, psiSY S s y (adjMatrix H i j) =
      chiE s(s, y) (adjMatrix (addEdge (delSet H S) s y hsy) i j) := by
    intro i j
    simp only [adjMatrix, Matrix.of_apply]
    by_cases h0 : s(i, j) = s(s, y)
    · have hH : H.Adj i j := by
        rcases Sym2.eq_iff.mp h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; exact hadj
        · rw [h1, h2]; exact hadj.symm
      have hG : (addEdge (delSet H S) s y hsy).Adj i j := Or.inr h0
      simp only [if_pos hH, if_pos hG, psiSY_X, chiE_X, h0, if_true]
    · by_cases hK : (delSet H S).Adj i j
      · have hH : H.Adj i j := hK.1
        have hG : (addEdge (delSet H S) s y hsy).Adj i j := Or.inl hK
        have hnS : ¬ ∃ t ∈ S, t ∈ s(i, j) := by
          rintro ⟨t, ht, hm⟩
          rcases Sym2.mem_iff.mp hm with h | h
          · exact hK.2.1 (h ▸ ht)
          · exact hK.2.2 (h ▸ ht)
        simp only [if_pos hH, if_pos hG, psiSY_X, chiE_X, if_neg h0, if_neg hnS]
      · have hG : ¬ (addEdge (delSet H S) s y hsy).Adj i j := by
          rintro (h | h)
          · exact hK h
          · exact h0 h
        rw [if_neg hG, map_zero]
        by_cases hH : H.Adj i j
        · have hS : ∃ t ∈ S, t ∈ s(i, j) := by
            by_contra hn
            push_neg at hn
            exact hK ⟨hH, fun hi => hn i hi (Sym2.mem_mk_left _ _),
              fun hj => hn j hj (Sym2.mem_mk_right _ _)⟩
          rw [if_pos hH, psiSY_X, if_neg h0, if_pos hS]
        · rw [if_neg hH, map_zero]
  have hmap : (1 - adjMatrix H).map (psiSY S s y) =
      (1 - adjMatrix (addEdge (delSet H S) s y hsy)).map (chiE s(s, y)) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply, map_sub]
    rw [key i j]
    congr 1
    split_ifs <;> simp
  have hdet : psiSY S s y (fPoly H) = chiE s(s, y) (fPoly (addEdge (delSet H S) s y hsy)) := by
    calc psiSY S s y (fPoly H) = ((1 - adjMatrix H).map (psiSY S s y)).det := by
          simp [fPoly, RingHom.map_det]
      _ = ((1 - adjMatrix (addEdge (delSet H S) s y hsy)).map (chiE s(s, y))).det := by
          rw [hmap]
      _ = _ := by simp [fPoly, RingHom.map_det]
  rw [hdet, hp, map_sub, map_mul, map_pow, hχ1, hχ2, chiE_X]
  simp

theorem dvd_pendant_step {n : ℕ} (H : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (d : MvPolynomial (Sym2 (Fin n)) ℤ) (hH : d ∣ fPoly H)
    (hS : ∀ s ∈ S, d ∣ fPoly (vertDel H s)) (s y : Fin n) (hs : s ∈ S) (hy : y ∉ S)
    (hadj : H.Adj s y) : d ∣ fPoly (vertDel (delSet H S) y) := by
  have hfree := free_of_dvd_delS H S d hS
  have hψd : psiSY S s y d = d :=
    eval_fixes_of_free (fun e => ∃ t ∈ S, t ∈ e)
      (fun e => if e = s(s, y) then 1 else if ∃ t ∈ S, t ∈ e then 0 else MvPolynomial.X e)
      (fun e he => by
        have hne : e ≠ s(s, y) := fun h => he ⟨s, hs, h ▸ Sym2.mem_mk_left _ _⟩
        have he' : ¬ ∃ t ∈ S, t ∈ e := he
        show (if e = s(s, y) then 1 else if ∃ t ∈ S, t ∈ e then 0 else MvPolynomial.X e) = _
        rw [if_neg hne, if_neg he']) d hfree
  have h1 : d ∣ psiSY S s y (fPoly H) := by
    obtain ⟨g, hg⟩ := hH
    exact ⟨psiSY S s y g, by rw [hg, map_mul, hψd]⟩
  have h2 := dvd_fPoly_delSet H S d hH hS
  have h3 : fPoly (vertDel (delSet H S) y) = fPoly (delSet H S) - psiSY S s y (fPoly H) := by
    rw [fPoly_eval_pendant H S s y hs hy hadj]; exact (sub_sub_cancel _ _).symm
  rw [h3]; exact dvd_sub h2 h1

end GraphCoprime

#print axioms GraphCoprime.dvd_pendant_step
