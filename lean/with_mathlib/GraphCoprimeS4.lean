import GraphCoprimeS3

/-! GraphCoprimeS4: lem_coprime', lem_coprime2a', lem_coprime2b' from Lemma S. -/

namespace GraphCoprime

open Classical MvPolynomial

theorem lem_coprime' {n : ℕ} (H : SimpleGraph (Fin n)) (u : Fin n)
    (_hNonIso : ∃ w : Fin n, H.Adj u w)
    (hReach : ∀ i j, H.Adj i j → H.Reachable i u ∨ H.Reachable j u) :
    IsRelPrime (fPoly H) (fPoly (vertDel H u)) := by
  intro d h1 h2
  refine lemS H {u} d h1 ?_ ?_
  · intro s hs; rw [Finset.mem_singleton.mp hs]; exact h2
  · intro i j hij
    refine ⟨u, Finset.mem_singleton_self u, ?_⟩
    rcases hReach i j hij with h | h
    · exact h
    · exact (SimpleGraph.Adj.reachable hij).trans h

theorem fPoly_ne_zero {n : ℕ} (K : SimpleGraph (Fin n)) : fPoly K ≠ 0 := by
  intro h; have := fPoly_constantTerm K
  rw [h, map_zero] at this; exact one_ne_zero this.symm

theorem free_of_uvar {n : ℕ} (a : Fin n) (d : MvPolynomial (Sym2 (Fin n)) ℤ)
    (h : ∀ w, MvPolynomial.degreeOf s(a, w) d = 0) :
    ∀ e : Sym2 (Fin n), a ∈ e → MvPolynomial.degreeOf e d = 0 := by
  intro e he
  induction e using Sym2.ind with
  | h x y =>
    rcases Sym2.mem_iff.mp he with hx | hy
    · rw [← hx]; exact h _
    · rw [← hy, Sym2.eq_swap]; exact h _

theorem free_of_dvd_vertDel {n : ℕ} (K : SimpleGraph (Fin n)) (a : Fin n)
    (d : MvPolynomial (Sym2 (Fin n)) ℤ) (h : d ∣ fPoly (vertDel K a)) :
    ∀ w, MvPolynomial.degreeOf s(a, w) d = 0 :=
  fun w => dvd_degreeOf_zero s(a, w) d _ h (fPoly_vertDel_degreeOf_uvar K a w) (fPoly_ne_zero _)

noncomputable def killV {n : ℕ} (a : Fin n) :
    MvPolynomial (Sym2 (Fin n)) ℤ →+* MvPolynomial (Sym2 (Fin n)) ℤ :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun e => if a ∈ e then 0 else MvPolynomial.X e)

theorem killV_fPoly {n : ℕ} (K : SimpleGraph (Fin n)) (a : Fin n) :
    killV a (fPoly K) = fPoly (vertDel K a) := fPoly_eval_zero_vertDel K a

theorem killV_fix {n : ℕ} (a : Fin n) (d : MvPolynomial (Sym2 (Fin n)) ℤ)
    (h : ∀ w, MvPolynomial.degreeOf s(a, w) d = 0) : killV a d = d :=
  eval_fixes_of_free (fun e => a ∈ e) _ (fun e he => if_neg he) d (free_of_uvar a d h)

theorem dvd_vertDel_of_free {n : ℕ} (K : SimpleGraph (Fin n)) (a : Fin n)
    (d : MvPolynomial (Sym2 (Fin n)) ℤ) (hfree : ∀ w, MvPolynomial.degreeOf s(a, w) d = 0)
    (h : d ∣ fPoly K) : d ∣ fPoly (vertDel K a) := by
  obtain ⟨g, hg⟩ := h
  refine ⟨killV a g, ?_⟩
  rw [← killV_fPoly, hg, map_mul, killV_fix a d hfree]

theorem delSet_eq1 {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    delSet (vertDel G u) {v} = delSet G {u, v} := by
  ext i j
  simp only [delSet_adj, vertDel_adj, Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem delSet_eq2 {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    delSet (vertDel G v) {u} = delSet G {u, v} := by
  ext i j
  simp only [delSet_adj, vertDel_adj, Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem delSet_eq3 {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    delSet G {u, v} = vertDel (vertDel G u) v := by
  ext i j
  simp only [delSet_adj, vertDel_adj, Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem lem_coprime2a' {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected) (u v : Fin n)
    (hAdj : G.Adj u v)
    (_hdegu : ∃ w : Fin n, w ≠ v ∧ G.Adj u w)
    (_hdegv : ∃ w : Fin n, w ≠ u ∧ G.Adj v w) :
    IsRelPrime (fPoly (vertDel G u)) (fPoly (vertDel G v)) := by
  intro d hdGu hdGv
  have fu := free_of_dvd_vertDel G u d hdGu
  have fv := free_of_dvd_vertDel G v d hdGv
  have hduv : d ∣ fPoly (vertDel (vertDel G u) v) := dvd_vertDel_of_free _ v d fv hdGu
  have hdvu : d ∣ fPoly (vertDel (vertDel G v) u) := dvd_vertDel_of_free _ u d fu hdGv
  have hHd : d ∣ fPoly (delSet G {u, v}) := by rw [delSet_eq3]; exact hduv
  refine lemS (delSet G {u, v})
    (Finset.univ.filter (fun y => y ∉ ({u, v} : Finset (Fin n)) ∧
      ∃ s ∈ ({u, v} : Finset (Fin n)), G.Adj s y)) d hHd ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨hxS, s, hs, hadj⟩ := hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs hxS
    obtain ⟨hxu, hxv⟩ := hxS
    rcases hs with hsu | hsv
    · rw [hsu] at hadj
      have := dvd_pendant_step (vertDel G v) {u} d hdGv
        (by intro t ht; rw [Finset.mem_singleton.mp ht]; exact hdvu) u x
        (Finset.mem_singleton_self _) (by simpa using hxu) ⟨hadj, hAdj.ne, hxv⟩
      rw [delSet_eq2] at this; exact this
    · rw [hsv] at hadj
      have := dvd_pendant_step (vertDel G u) {v} d hdGu
        (by intro t ht; rw [Finset.mem_singleton.mp ht]; exact hduv) v x
        (Finset.mem_singleton_self _) (by simpa using hxv) ⟨hadj, hAdj.ne', hxu⟩
      rw [delSet_eq1] at this; exact this
  · have hc : ∀ i j, G.Adj i j → ∃ s ∈ ({u, v} : Finset (Fin n)), G.Reachable i s := by
      intro i j _
      exact ⟨u, by simp, hG.preconnected i u⟩
    exact comp_step G {u, v} hc

theorem vertDel_edgeDel_u {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    vertDel (edgeDel G s(u, v)) u = vertDel G u := by
  ext i j
  simp only [vertDel_adj, edgeDel_adj]
  constructor
  · rintro ⟨⟨h, _⟩, hi, hj⟩; exact ⟨h, hi, hj⟩
  · rintro ⟨h, hi, hj⟩
    refine ⟨⟨h, ?_⟩, hi, hj⟩
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hi h1
    · exact hj h2

theorem vertDel_edgeDel_v {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    vertDel (edgeDel G s(u, v)) v = vertDel G v := by
  ext i j
  simp only [vertDel_adj, edgeDel_adj]
  constructor
  · rintro ⟨⟨h, _⟩, hi, hj⟩; exact ⟨h, hi, hj⟩
  · rintro ⟨h, hi, hj⟩
    refine ⟨⟨h, ?_⟩, hi, hj⟩
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hj h2
    · exact hi h1

theorem lem_coprime2b' {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected) (u v : Fin n)
    (hAdj : G.Adj u v)
    (hdegu : ∃ w : Fin n, w ≠ v ∧ G.Adj u w)
    (hdegv : ∃ w : Fin n, w ≠ u ∧ G.Adj v w) :
    IsRelPrime (fPoly (edgeDel G s(u, v))) (fPoly (bothDel G u v)) := by
  intro d hde hdb
  have hdb' : d ∣ fPoly (bothDel G v u) := by rw [bothDel_comm]; exact hdb
  have fv := free_of_dvd_vertDel (vertDel G u) v d hdb
  have fu := free_of_dvd_vertDel (vertDel G v) u d hdb'
  have h1 : d ∣ fPoly (vertDel G u) := by
    have := dvd_vertDel_of_free _ u d fu hde
    rwa [vertDel_edgeDel_u] at this
  have h2 : d ∣ fPoly (vertDel G v) := by
    have := dvd_vertDel_of_free _ v d fv hde
    rwa [vertDel_edgeDel_v] at this
  exact lem_coprime2a' G hG u v hAdj hdegu hdegv h1 h2

end GraphCoprime

#print axioms GraphCoprime.lem_coprime'
#print axioms GraphCoprime.lem_coprime2a'
#print axioms GraphCoprime.lem_coprime2b'
