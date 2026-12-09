/-
M3Paths.lean  --  Mathlib-free (Lean core v4.13.0).  Imports M3Vec.

paper2b app:travel: Lemma M3:lem:travel, eq:app-transfer and the sign bookkeeping of
Lemma M3:lem:sign, as statements about weighted sets.

A travel path from s to t is a list ds of odd deposits whose first magnitude is s
(magnitude of d = ±(2s+1) is s), with "next magnitude" t after the last one.  Its weight
`pathW ds t` gives each deposit d_j its edge and the site after it, with one x moved from
the site to the edge:  Σ_j (2 + 2 s_j + 2 max(s_j, s_{j+1})) = Σ_j tA(s_j, s_{j+1}).
  * `paths_gf`  :  Σ_{paths s→t} x^{pathW} = Res(s,t) = ((I - T)^{-1})(s,t)     (T = D_e K);
  * `tail_gf`   :  a travel tail (path s→t, last deposit ±(2t+1), far configuration whose
                   weighted set has GF Λ_t for BOTH signs of the last deposit) has GF
                   Σ_t Res(s,t) · 2x^{2+2t} Λ_t   (= GV_s when Λ = λ);
  * `tail_half` :  with the sign of the FIRST travel deposit fixed (either sign), the GF is
                   exactly half of that, and the full GF is even (lem:sign).
`travel_weight`: pathW ds t + 2 + 2t = (travel edges + travel-interior sites of ds ++ [last]) + 1,
which is lem:travel's x^{-1} (proved in M3Tuple for the element's own travel block).
-/
import M3Vec

namespace M3

set_option linter.unusedSectionVars false

def mag (d : Int) : Nat := d.natAbs / 2

def nextMag : List Int → Nat → Nat
  | [], t => t
  | e :: _, _ => mag e

def pathW : List Int → Nat → Nat
  | [], _ => 0
  | d :: rest, t => tA (mag d) (nextMag rest t) + pathW rest t

def PathP (s t : Nat) (ds : List Int) : Prop :=
  (∀ d, d ∈ ds → d % 2 = 1) ∧ (ds = [] → s = t) ∧ (∀ d rest, ds = d :: rest → mag d = s)

theorem mag_odd (s : Nat) : mag (2 * (s : Int) + 1) = s ∧ mag (-(2 * (s : Int) + 1)) = s := by
  simp only [mag]; omega

theorem pathW_bound : ∀ (ds : List Int) (t : Nat), (∀ d, d ∈ ds → d % 2 = 1) →
    2 * ds.length ≤ pathW ds t ∧ ∀ d, d ∈ ds → d.natAbs ≤ pathW ds t
  | [], _, _ => ⟨by simp [pathW], fun d h => absurd h (List.not_mem_nil d)⟩
  | d :: rest, t, h => by
    have ih := pathW_bound rest t (fun e he => h e (List.mem_cons_of_mem d he))
    have hd := h d (List.mem_cons_self d rest)
    have : d.natAbs ≤ tA (mag d) (nextMag rest t) := by simp only [tA, mag]; omega
    refine ⟨by simp only [pathW, List.length_cons, tA] at ih ⊢; omega, fun e he => ?_⟩
    rcases List.mem_cons.1 he with e' | e'
    · subst e'; simp only [pathW]; omega
    · have := ih.2 e e'; simp only [pathW]; omega

/-- a subset of a weighted set with a GF has a GF -/
theorem gf_sub {α : Type} [DecidableEq α] {p q : α → Prop} {w c : α → Nat} {F : PS}
    (h : IsGF p w c F) (hq : ∀ a, q a → p a) : ∃ G, IsGF q w c G := by
  have ex : ∀ n m, ∃ k : Nat, HasCard (fun a => q a ∧ w a = n ∧ c a = m) k := by
    intro n m
    obtain ⟨_, ⟨l, hl, hm, _⟩, _⟩ := h n m
    have : DecidablePred (fun a => q a ∧ w a = n ∧ c a = m) := fun _ => Classical.propDecidable _
    exact ⟨_, card_of_superset l hl (fun a ha => (hm a).2 ⟨hq a ha.1, ha.2⟩)⟩
  exact ⟨fun n m => ((Classical.choose (ex n m) : Nat) : Int), fun n m => ⟨_, Classical.choose_spec (ex n m), rfl⟩⟩

/-! ### paths: Σ = Res -/

theorem path_next {u t : Nat} {r : List Int} (hp : PathP u t r) : nextMag r t = u := by
  cases r with
  | nil => exact (hp.2.1 rfl).symm
  | cons x r => exact hp.2.2 x r rfl

theorem paths_exists (s t : Nat) : ∃ F, IsGF (PathP s t) (fun ds => pathW ds t) (fun _ => 0) F := by
  have ex : ∀ n m, ∃ k : Nat, HasCard (fun ds => PathP s t ds ∧ pathW ds t = n ∧ 0 = m) k := by
    intro n m
    obtain ⟨k, hk⟩ := card_of_box (fun ds => PathP s t ds ∧ pathW ds t = n ∧ 0 = m) n n (fun ds h => by
      have b := pathW_bound ds t h.1.1
      exact ⟨by omega, fun d hd => by have := b.2 d hd; omega⟩)
    exact ⟨k, hk⟩
  exact ⟨fun n m => ((Classical.choose (ex n m) : Nat) : Int), fun n m => ⟨_, Classical.choose_spec (ex n m), rfl⟩⟩

noncomputable def PF (s t : Nat) : PS := Classical.choose (paths_exists s t)
theorem PF_spec (s t : Nat) : IsGF (PathP s t) (fun ds => pathW ds t) (fun _ => 0) (PF s t) :=
  Classical.choose_spec (paths_exists s t)

theorem PF_rec (s t : Nat) : PF s t = add (Iden s t) (tMul PF s t) := by
  apply gf_unique (PF_spec s t)
  -- the empty path
  have hE : IsGF (fun ds : List Int => ds = [] ∧ s = t) (fun ds => pathW ds t) (fun _ => 0) (Iden s t) := by
    by_cases hst : s = t
    · have := gf_single (p := fun ds : List Int => ds = [] ∧ s = t) (w := fun ds => pathW ds t)
        (c := fun _ => 0) [] (fun ds => by simp [hst])
      exact gf_eq this (by simp [Iden, hst, pathW])
    · exact gf_eq (gf_empty (fun ds h => hst h.2)) (by simp [Iden, hst])
  -- a first deposit of sign σ and magnitude s, then a path from u
  have hC : ∀ u, IsGF (fun ds : List Int => ∃ rest, PathP u t rest ∧
      (ds = (2 * (s : Int) + 1) :: rest ∨ ds = (-(2 * (s : Int) + 1)) :: rest))
      (fun ds => pathW ds t) (fun _ => 0) (mulMono (tA s u) 0 2 (PF u t)) := by
    intro u
    have hw : ∀ (d : Int) rest, mag d = s → PathP u t rest → pathW (d :: rest) t = pathW rest t + tA s u := by
      intro d rest hd hp
      simp only [pathW]
      have : nextMag rest t = u := by
        cases rest with
        | nil => exact (hp.2.1 rfl).symm
        | cons e r => exact hp.2.2 e r rfl
      rw [this, hd]; omega
    have h1 := gf_image (fun rest => (2 * (s : Int) + 1) :: rest) (fun a b e => by simpa using e)
      (w' := fun ds => pathW ds t) (c' := fun _ => 0)
      (fun rest hp => ⟨hw _ rest (mag_odd s).1 hp, rfl⟩) (gf_shift (tA s u) 0 (PF_spec u t))
    have h2 := gf_image (fun rest => (-(2 * (s : Int) + 1)) :: rest) (fun a b e => by simpa using e)
      (w' := fun ds => pathW ds t) (c' := fun _ => 0)
      (fun rest hp => ⟨hw _ rest (mag_odd s).2 hp, rfl⟩) (gf_shift (tA s u) 0 (PF_spec u t))
    have h3 := gf_or (fun ds ⟨r, _, e⟩ ⟨r', _, e'⟩ => by rw [e] at e'; simp at e'; omega) h1 h2
    rw [mulMono_two]
    exact gf_congr (fun ds => ⟨fun h => by
        rcases h with ⟨r, hp, e⟩ | ⟨r, hp, e⟩
        · exact ⟨r, hp, Or.inl e⟩
        · exact ⟨r, hp, Or.inr e⟩,
      fun ⟨r, hp, e⟩ => by
        rcases e with e | e
        · exact Or.inl ⟨r, hp, e⟩
        · exact Or.inr ⟨r, hp, e⟩⟩) (fun _ _ => ⟨rfl, rfl⟩) h3
  have hU := gf_iUnion (fun u u' ds huu ⟨r, hp, e⟩ ⟨r', hp', e'⟩ => by
      have hr : r = r' := by
        rcases e with e | e <;> rcases e' with e' | e' <;> exact (List.cons.inj (e.symm.trans e')).2
      subst hr
      exact huu ((path_next hp).symm.trans (path_next hp')))
    (fun u ds ⟨r, hp, e⟩ => by
      have : pathW ds t ≥ tA s u := by
        have hn : nextMag r t = u := by
          cases r with
          | nil => exact (hp.2.1 rfl).symm
          | cons x r => exact hp.2.2 x r rfl
        rcases e with e | e
        · rw [e]; simp only [pathW, hn, (mag_odd s).1]; omega
        · rw [e]; simp only [pathW, hn, (mag_odd s).2]; omega
      show u ≤ pathW ds t
      simp only [tA] at this; omega)
    hC
  have hAll := gf_or (fun ds h ⟨u, r, _, e⟩ => by rw [h.1] at e; rcases e with e | e <;> simp at e) hE hU
  refine gf_congr (fun ds => ?_) (fun _ _ => ⟨rfl, rfl⟩) hAll
  constructor
  · rintro (⟨rfl, hst⟩ | ⟨u, r, hp, e⟩)
    · exact ⟨fun d h => absurd h (List.not_mem_nil d), fun _ => hst, fun d rest h => by simp at h⟩
    · rcases e with rfl | rfl
      · refine ⟨fun d hd => ?_, fun h => by simp at h, fun d rest h => ?_⟩
        · rcases List.mem_cons.1 hd with e | e
          · subst e; omega
          · exact hp.1 d e
        · simp at h; rw [← h.1]; exact (mag_odd s).1
      · refine ⟨fun d hd => ?_, fun h => by simp at h, fun d rest h => ?_⟩
        · rcases List.mem_cons.1 hd with e | e
          · subst e; omega
          · exact hp.1 d e
        · simp at h; rw [← h.1]; exact (mag_odd s).2
  · intro hp
    cases ds with
    | nil => exact Or.inl ⟨rfl, hp.2.1 rfl⟩
    | cons d rest =>
      right
      refine ⟨nextMag rest t, rest, ⟨fun e he => hp.1 e (List.mem_cons_of_mem d he), fun h => by
        subst h; rfl, fun e r h => by subst h; rfl⟩, ?_⟩
      have hd := hp.1 d (List.mem_cons_self d rest)
      have hs := hp.2.2 d rest rfl
      simp only [mag] at hs
      by_cases g : 0 ≤ d
      · left; congr 1; omega
      · right; congr 1; omega

/-- **paths**: Σ_{paths s → t} x^{pathW} = ((I - T)^{-1})(s,t) -/
theorem paths_gf (s t : Nat) : IsGF (PathP s t) (fun ds => pathW ds t) (fun _ => 0) (Res s t) := by
  have := res_unique PF Res PF_rec neumann s t
  rw [← this]; exact PF_spec s t

end M3
