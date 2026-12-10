/-
M3Sec0.lean  --  Mathlib-free (Lean core v4.13.0).  Imports M3Junc.

paper2b app:k0: the branch sum W_0 (eq:app-W0) and the sector k = 0.

  W_0 = Σ_{ε=±1} Σ_{δ∈{0,1}} Σ_{(u,w_L)} Σ_{(v,w_R)} x^{j(ε,δ,u,v)} w_L w_R y^χ,
  j = max(|u - 1 + ε[δ=0]|, |v - ε[δ=1]|),
where (u, w) runs over the kinds E:(0,1), Z:(0,gS), N_{±,b}:(±2b, P_b/2) (kind index i, `kHead`,
`kGF`), and χ = 1 iff δ = 0, the right chain has kind Z and u = 1 - ε (the summary of the
case table: δ=0, ε=+1, left kind E or Z; or δ=0, ε=-1, u=+2).

`sec0_gf`: the configurations (ε, δ, c^L, c^R) with the site-0 cost and cut indicator of
M3Junction.pointwise_zero have generating function W_0.
-/
import M3Port.Junc

namespace M3

set_option synthInstance.maxSize 4096

def j0 (ε : Int) (δ : Bool) (u v : Int) : Nat :=
  max (u - 1 + ε * dz δ).natAbs (v - ε * dOne δ).natAbs

def chi0 (ε : Int) (δ : Bool) (i i' : Nat) : Nat :=
  if δ = false ∧ i' = 1 ∧ kHead i = 1 - ε then 1 else 0

noncomputable def W0e (P : Nat → PS) (ε : Int) (δ : Bool) : PS :=
  tsum (fun i => tsum (fun i' =>
    mulMono (j0 ε δ (kHead i) (kHead i')) (chi0 ε δ i i') 1 (mul (kGF P i) (kGF P i'))))

/-- eq:app-W0 -/
noncomputable def W0 (P : Nat → PS) : PS :=
  add (add (W0e P 1 false) (W0e P 1 true)) (add (W0e P (-1) false) (W0e P (-1) true))

abbrev ZX := Int × (Bool × (List Int × List Int))

def sec0W (x : ZX) : Nat := wl x.2.2.1 + wl x.2.2.2 + j0 x.1 x.2.1 (x.2.2.1.headD 0) (x.2.2.2.headD 0)
def sec0C (x : ZX) : Nat := gl x.2.2.1 + gl x.2.2.2 +
  (if x.2.1 = false ∧ x.2.2.2.headD 0 = 0 ∧ x.2.2.1.headD 0 = 1 - x.1 ∧ x.2.2.2 ≠ [] then 1 else 0)
def Sec0P (x : ZX) : Prop := (x.1 = 1 ∨ x.1 = -1) ∧ Valid x.2.2.1 ∧ Valid x.2.2.2

/-- fixed (ε, δ): the double sum over the two chain kinds -/
theorem sec0_part (P : Nat → PS) (hP : IsBulkSol P) (ε : Int) (δ : Bool) :
    IsGF (fun x : ZX => x.1 = ε ∧ x.2.1 = δ ∧ Valid x.2.2.1 ∧ Valid x.2.2.2) sec0W sec0C (W0e P ε δ) := by
  -- weights on a pair of chains
  let pw : List Int × List Int → Nat := fun y => sec0W (ε, δ, y)
  let pc : List Int × List Int → Nat := fun y => sec0C (ε, δ, y)
  have hpair : ∀ i i', IsGF (fun y : List Int × List Int => KindP i y.1 ∧ KindP i' y.2) pw pc
      (mulMono (j0 ε δ (kHead i) (kHead i')) (chi0 ε δ i i') 1 (mul (kGF P i) (kGF P i'))) := by
    intro i i'
    have h := gf_shift (j0 ε δ (kHead i) (kHead i')) (chi0 ε δ i i') (gf_prod (kind_gf P hP i) (kind_gf P hP i'))
    refine gf_congr (fun _ => Iff.rfl) (fun y hy => ⟨?_, ?_⟩) h
    · have a := (kind_head y.1 hy.1.1).1; have b := (kind_head y.2 hy.2.1).1
      rw [hy.1.2] at a; rw [hy.2.2] at b
      simp only [pw, sec0W, a, b]
    · have a := (kind_head y.1 hy.1.1).1
      rw [hy.1.2] at a
      have k1 := kind1_iff y.2 hy.2.1
      simp only [pc, sec0C, chi0, a]
      rw [hy.2.2] at k1
      by_cases g : δ = false ∧ i' = 1 ∧ kHead i = 1 - ε
      · rw [if_pos g, if_pos ⟨g.1, (k1.1 g.2.1).1, g.2.2, (k1.1 g.2.1).2⟩]
      · rw [if_neg g, if_neg (fun h => g ⟨h.1, k1.2 ⟨h.2.1, h.2.2.2⟩, h.2.2.1⟩)]
  have hin : ∀ i, IsGF (fun y : List Int × List Int => KindP i y.1 ∧ Valid y.2) pw pc
      (tsum (fun i' => mulMono (j0 ε δ (kHead i) (kHead i')) (chi0 ε δ i i') 1 (mul (kGF P i) (kGF P i')))) := by
    intro i
    have := gf_iUnion (fun i' i'' y h a b => h (a.2.2.symm.trans b.2.2))
      (fun i' y hy => by have := kind_le y.2 hy.2.1; rw [hy.2.2] at this
                         show i' ≤ sec0W (ε, δ, y); simp only [sec0W]; omega) (hpair i)
    exact gf_congr (fun y => ⟨fun ⟨i', a, b⟩ => ⟨a, b.1⟩, fun ⟨a, b⟩ => ⟨kindOf y.2, a, b, rfl⟩⟩)
      (fun _ _ => ⟨rfl, rfl⟩) this
  have hall := gf_iUnion (fun i i'' y h a b => h (a.1.2.symm.trans b.1.2))
    (fun i y hy => by have := kind_le y.1 hy.1.1; rw [hy.1.2] at this
                      show i ≤ sec0W (ε, δ, y); simp only [sec0W]; omega) hin
  have hv : IsGF (fun y : List Int × List Int => Valid y.1 ∧ Valid y.2) pw pc (W0e P ε δ) :=
    gf_congr (fun y => ⟨fun ⟨i, a, b⟩ => ⟨a.1, b⟩, fun ⟨a, b⟩ => ⟨kindOf y.1, ⟨a, rfl⟩, b⟩⟩)
      (fun _ _ => ⟨rfl, rfl⟩) hall
  have := gf_image (fun y => ((ε, δ, y) : ZX)) (fun a b e => by simpa using e) (w' := sec0W) (c' := sec0C)
    (fun y _ => ⟨rfl, rfl⟩) hv
  exact gf_congr (fun x => ⟨fun ⟨y, hy, e⟩ => by rw [e]; exact ⟨rfl, rfl, hy⟩,
    fun ⟨h1, h2, h3⟩ => ⟨x.2.2, h3, by rw [← h1, ← h2]⟩⟩) (fun _ _ => ⟨rfl, rfl⟩) this

/-- **sector k = 0**: Σ = W_0 -/
theorem sec0_gf (P : Nat → PS) (hP : IsBulkSol P) : IsGF Sec0P sec0W sec0C (W0 P) := by
  have a := gf_or (fun x u v => by have := u.2.1; have := v.2.1; rw [this] at *; simp_all)
    (sec0_part P hP 1 false) (sec0_part P hP 1 true)
  have b := gf_or (fun x u v => by have := u.2.1; have := v.2.1; rw [this] at *; simp_all)
    (sec0_part P hP (-1) false) (sec0_part P hP (-1) true)
  have c := gf_or (fun x u v => by
    rcases u with u | u <;> rcases v with v | v <;> (have := u.1; have := v.1; omega)) a b
  refine gf_congr (fun x => ⟨?_, ?_⟩) (fun _ _ => ⟨rfl, rfl⟩) c
  · rintro ((⟨a1, _, a3, a4⟩ | ⟨a1, _, a3, a4⟩) | (⟨a1, _, a3, a4⟩ | ⟨a1, _, a3, a4⟩))
    · exact ⟨Or.inl a1, a3, a4⟩
    · exact ⟨Or.inl a1, a3, a4⟩
    · exact ⟨Or.inr a1, a3, a4⟩
    · exact ⟨Or.inr a1, a3, a4⟩
  · rintro ⟨a1 | a1, a3, a4⟩ <;> cases hd : x.2.1
    · exact Or.inl (Or.inl ⟨a1, rfl, a3, a4⟩)
    · exact Or.inl (Or.inr ⟨a1, rfl, a3, a4⟩)
    · exact Or.inr (Or.inl ⟨a1, rfl, a3, a4⟩)
    · exact Or.inr (Or.inr ⟨a1, rfl, a3, a4⟩)

end M3
