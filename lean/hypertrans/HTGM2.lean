import HTGM1

/-!
# HTGM2: Lemma `lem:lower` for words in `a^{±1}, ν`

Core Lean only. For a word `w` (a `List Gen`, read left to right as right multiplication, starting
from the identity at marker position `0`):

* `crossCnt j p w` is the number `m_j` of letters `a^{±1}` of `w` that move the marker across the edge
  `j` (between the vertices `j` and `j+1`), when the marker starts at `p`;
* `nuCnt w` is the number of letters `ν`.

`lem_lower` : with `g = eval w`: `|x_j(g)| ≤ m_j`, `m_j ≡ x_j(g) (mod 2)`, and `V(g) ≤ nuCnt w`.
(The proof is by induction on the word, generalised over the start state; it does not use the
run decomposition `M_1 ν M_2 ⋯` of the printed proof.)
-/

namespace HTGM2
open HTGM1

/-- number of crossings of the edge `j`, marker starting at `p` -/
def crossCnt (j : Int) : Int → List Gen → Nat
  | _, [] => 0
  | p, Gen.a :: w => (if p = j then 1 else 0) + crossCnt j (p + 1) w
  | p, Gen.ai :: w => (if p = j + 1 then 1 else 0) + crossCnt j (p - 1) w
  | p, Gen.nu :: w => crossCnt j p w

def nuCnt : List Gen → Nat
  | [] => 0
  | Gen.nu :: w => 1 + nuCnt w
  | _ :: w => nuCnt w

theorem xf_actNu (g : G) (j : Int) : xf (actNu g) j = xf g j := rfl

/-- edge part of `lem:lower`, generalised over the start state -/
theorem edge_aux (j : Int) (w : List Gen) : ∀ g : G,
    (xf (w.foldl act g) j - xf g j).natAbs ≤ crossCnt j g.k w ∧
    ((crossCnt j g.k w : Int) - (xf (w.foldl act g) j - xf g j)) % 2 = 0 := by
  induction w with
  | nil => intro g; simp [crossCnt]
  | cons γ w ih =>
    intro g
    cases γ with
    | a =>
      obtain ⟨h1, h2⟩ := ih (actA g)
      have hx := xf_actA g j
      have hk : (actA g).k = g.k + 1 := rfl
      rw [hk] at h1 h2
      have hs := sg_cases g.s
      have e : (Gen.a :: w).foldl act g = w.foldl act (actA g) := rfl
      rw [e]
      simp only [crossCnt]
      by_cases hj : j = g.k
      · rw [if_pos hj] at hx; rw [if_pos hj.symm]; omega
      · rw [if_neg hj] at hx; rw [if_neg (fun h => hj h.symm)]; omega
    | ai =>
      obtain ⟨h1, h2⟩ := ih (actAi g)
      have hx := xf_actAi g j
      have hk : (actAi g).k = g.k - 1 := rfl
      rw [hk] at h1 h2
      have hs := sg_cases g.s
      have e : (Gen.ai :: w).foldl act g = w.foldl act (actAi g) := rfl
      rw [e]
      simp only [crossCnt]
      by_cases hj : j = g.k - 1
      · rw [if_pos hj] at hx; rw [if_pos (by omega)]; omega
      · rw [if_neg hj] at hx; rw [if_neg (by omega)]; omega
    | nu =>
      obtain ⟨h1, h2⟩ := ih (actNu g)
      have hk : (actNu g).k = g.k := rfl
      rw [hk] at h1 h2
      have e : (Gen.nu :: w).foldl act g = w.foldl act (actNu g) := rfl
      rw [e]
      simp only [crossCnt]
      rw [xf_actNu] at h1 h2
      exact ⟨h1, h2⟩

/-- vertex part of `lem:lower`: `ν` raises `V` by at most one, `a^{±1}` do not change it -/
theorem V_actA (g : G) : fsum (vT (actA g)) = fsum (vT g) := by
  rw [show vT (actA g) = vT g from funext (vT_actA g)]

theorem V_actAi (g : G) : fsum (vT (actAi g)) = fsum (vT g) := by
  rw [show vT (actAi g) = vT g from funext (vT_actAi g)]

theorem V_actNu (g : G) : fsum (vT (actNu g)) ≤ fsum (vT g) + 1 := by
  obtain ⟨N1, h1⟩ := supp_vT g
  obtain ⟨N2, h2⟩ := supp_vT (actNu g)
  have := fsum_point h1 h2 g.k (fun j hj => by
    show (cc g j + (if j = g.k then (bif g.s then 1 else 0) else 0)).natAbs
      = (cc g j + (if j = g.k then (bif !g.s then 1 else 0) else 0)).natAbs
    rw [if_neg hj, if_neg hj])
  have hs := vT_nu_le g
  omega

theorem V_foldl_le (w : List Gen) : ∀ g : G,
    fsum (vT (w.foldl act g)) ≤ fsum (vT g) + nuCnt w := by
  induction w with
  | nil => intro g; simp [nuCnt]
  | cons γ w ih =>
    intro g
    cases γ with
    | a =>
      have h1 := ih (actA g); have h2 := V_actA g
      have e : (Gen.a :: w).foldl act g = w.foldl act (actA g) := rfl
      rw [e]; simp only [nuCnt]; omega
    | ai =>
      have h1 := ih (actAi g); have h2 := V_actAi g
      have e : (Gen.ai :: w).foldl act g = w.foldl act (actAi g) := rfl
      rw [e]; simp only [nuCnt]; omega
    | nu =>
      have h1 := ih (actNu g); have h2 := V_actNu g
      have e : (Gen.nu :: w).foldl act g = w.foldl act (actNu g) := rfl
      rw [e]; simp only [nuCnt]; omega

theorem V_one : fsum (vT one) = 0 := by
  apply fsum_zero
  intro j
  by_cases hj : j = 0 <;> simp [vT, cc, mkr, one, hj]

/-- **Lemma `lem:lower`.** -/
theorem lem_lower (w : List Gen) (j : Int) :
    (xf (eval w) j).natAbs ≤ crossCnt j 0 w ∧ ((crossCnt j 0 w : Int) - xf (eval w) j) % 2 = 0 ∧
    fsum (vT (eval w)) ≤ nuCnt w := by
  have h := edge_aux j w one
  have hk : one.k = 0 := rfl
  rw [hk, xf_one] at h
  have hv := V_foldl_le w one
  rw [V_one] at hv
  unfold eval
  simp only [Int.sub_zero] at h
  exact ⟨h.1, h.2, by omega⟩

end HTGM2

#print axioms HTGM2.lem_lower
