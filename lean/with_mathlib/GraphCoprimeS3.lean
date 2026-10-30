import GraphCoprimeS2

/-! GraphCoprimeS3: Lemma S (component condition + strong induction on edge count). -/

namespace GraphCoprime

open Classical MvPolynomial

noncomputable def edgeCnt {n : ℕ} (H : SimpleGraph (Fin n)) : ℕ :=
  (Finset.univ.filter (fun p : Fin n × Fin n => H.Adj p.1 p.2)).card

theorem fPoly_edgeless {n : ℕ} (H : SimpleGraph (Fin n)) (h : ∀ i j, ¬ H.Adj i j) :
    fPoly H = 1 := by
  have hzero : adjMatrix H = 0 := by
    ext i j; simp only [adjMatrix, Matrix.of_apply, if_neg (h i j), Matrix.zero_apply]
  simp only [fPoly, hzero, sub_zero, Matrix.det_one]

theorem comp_step {n : ℕ} (H : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (hcomp : ∀ i j, H.Adj i j → ∃ s ∈ S, H.Reachable i s) :
    ∀ i j, (delSet H S).Adj i j →
      ∃ y ∈ (Finset.univ.filter (fun y => y ∉ S ∧ ∃ s ∈ S, H.Adj s y)),
        (delSet H S).Reachable i y := by
  have walk : ∀ (a b : Fin n) (p : H.Walk a b), a ∉ S → b ∈ S →
      ∃ y, (y ∉ S ∧ ∃ s ∈ S, H.Adj s y) ∧ (delSet H S).Reachable a y := by
    intro a b p
    induction p with
    | nil => intro ha hb; exact absurd hb ha
    | @cons a v b h p ih =>
      intro ha hb
      by_cases hv : v ∈ S
      · exact ⟨a, ⟨ha, v, hv, h.symm⟩, SimpleGraph.Reachable.refl _⟩
      · obtain ⟨y, hy, hr⟩ := ih hv hb
        exact ⟨y, hy, (SimpleGraph.Adj.reachable (show (delSet H S).Adj a v from ⟨h, ha, hv⟩)).trans hr⟩
  intro i j hij
  obtain ⟨s, hs, hr⟩ := hcomp i j hij.1
  obtain ⟨p⟩ := hr
  obtain ⟨y, hy, hr'⟩ := walk i s p hij.2.1 hs
  exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, hr'⟩

theorem lemS_aux {n : ℕ} : ∀ (c : ℕ) (H : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (d : MvPolynomial (Sym2 (Fin n)) ℤ), edgeCnt H = c → d ∣ fPoly H →
    (∀ s ∈ S, d ∣ fPoly (vertDel H s)) →
    (∀ i j, H.Adj i j → ∃ s ∈ S, H.Reachable i s) → IsUnit d := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
  intro H S d hc hH hS hcomp
  by_cases hinc : ∃ s ∈ S, ∃ v, H.Adj s v
  · obtain ⟨s0, hs0, v0, hv0⟩ := hinc
    have hsub : (Finset.univ.filter (fun p : Fin n × Fin n => (delSet H S).Adj p.1 p.2)) ⊆
        (Finset.univ.filter (fun p : Fin n × Fin n => H.Adj p.1 p.2)) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, delSet_adj] at hp ⊢
      exact hp.1
    have hlt : edgeCnt (delSet H S) < c := by
      rw [← hc]; unfold edgeCnt
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset hsub]
      refine ⟨(s0, v0), ?_, ?_⟩
      · simp [hv0]
      · simp [delSet_adj, hs0]
    refine ih _ hlt (delSet H S)
      (Finset.univ.filter (fun y => y ∉ S ∧ ∃ s ∈ S, H.Adj s y)) d rfl
      (dvd_fPoly_delSet H S d hH hS) ?_ (comp_step H S hcomp)
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨hyS, s, hs, hadj⟩ := hy
    exact dvd_pendant_step H S d hH hS s y hs hyS hadj
  · push_neg at hinc
    have hnone : ∀ i j, ¬ H.Adj i j := by
      intro i j hij
      obtain ⟨s, hs, hr⟩ := hcomp i j hij
      have his : i = s := by
        obtain ⟨p⟩ := hr.symm
        cases p with
        | nil => rfl
        | cons h _ => exact absurd h (hinc _ hs _)
      exact hinc s hs j (his ▸ hij)
    rw [fPoly_edgeless H hnone] at hH
    exact isUnit_of_dvd_one hH

/-- **Lemma S.** -/
theorem lemS {n : ℕ} (H : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (d : MvPolynomial (Sym2 (Fin n)) ℤ) (hH : d ∣ fPoly H)
    (hS : ∀ s ∈ S, d ∣ fPoly (vertDel H s))
    (hcomp : ∀ i j, H.Adj i j → ∃ s ∈ S, H.Reachable i s) : IsUnit d :=
  lemS_aux _ H S d rfl hH hS hcomp

end GraphCoprime

#print axioms GraphCoprime.lemS
