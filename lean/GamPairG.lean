/-
GamPairG.lean  --  core Lean 4 (v4.13.0); imports `GamCount`.

gamma.tex, Corollary `cor:pair` (b), the length statements, in a model of G = Γ ⋊ ⟨R₀⟩:
  |g R₀^ε|_{S ∪ {R₀}}   = |g|_S   + ε     (S   = {a^{±1}, ν}),
  |g R₀^ε|_{S_b ∪ {R₀}} = |g|_{S_b} + ε   (S_b = {a^{±1}, b^{±1}, ν}),
for g ∈ Γ, ε ∈ {0,1}; hence the growth series of G are (1+z)U and (1+z)σ_b = (1+z)²σ_H.

MODEL (scope).  An element g R₀^ε is the pair `(g, ε)`, `g` a triple of `GammaMetric`.  Right
multiplication uses only the relations R₀ a R₀ = a⁻¹, R₀ ν R₀ = ν, R₀² = 1 (so R₀ b R₀ = b⁻¹):
`(g,ε)·a = (g a^{±1}, ε)` (sign `-` iff ε = 1), `(g,ε)·ν = (g ν, ε)`, `(g,ε)·R₀ = (g, 1-ε)`.
`Theta` (proved here: `Theta_actA`, `Theta_actNu`, `Theta_one`, `Theta_invol`) is the involution of
the model of Γ with Θ(g a) = Θ(g) a⁻¹ and Θ(g ν) = Θ(g) ν; so a ↦ a⁻¹, ν ↦ ν defines an
automorphism of Γ and the pair model is the Cayley graph of the semidirect product Γ ⋊_Θ C₂.
NOT formalised: that the reflection group G = ⟨R₀,R₁,R₂⟩ of gamma.tex IS this semidirect product
(Lemma `lem:index`: R₀ ∉ Γ, [G:Γ] = 2, and the two conjugation relations, which are statements
about plane isometries).  The statements below are about the model.  Nothing about U (Theorem A).

Proved: `lengthG_S` and `lengthG_Sb` (both bounds, true word lengths); `mem_sphereGb`,
`sphereGb_pw`, `sigmaGb_eq` (count = σ_b(n) + σ_b(n-1)), `sigmaGb_isRatDeg` (rational, degree ≤ 12);
`mem_sphereGS` (the S∪{R₀}-sphere of radius n is {(g,0): |g|_S = n} ∪ {(g,1): |g|_S = n-1},
which is the statement "series = (1+z)U" at the level of spheres; U itself is not enumerated).
No `sorry`, no `native_decide`, no new axioms.
-/
import GamCount

namespace GamPairG

open GammaMetric GamModel GamLengthH GamLengthSb GamCount GamSeries BodartRational
open Classical

/-! ## generic word length -/

section generic
variable {X L : Type} (act : X → L → X) (x0 : X)

def ReachW (x : X) (n : Nat) : Prop := ∃ w : List L, w.foldl act x0 = x ∧ w.length = n

noncomputable def wlen (x : X) : Nat :=
  if h : ∃ n, ReachW act x0 x n then least (ReachW act x0 x) (Classical.choose h) else 0

theorem foldl_le (F : X → Nat) (hF : ∀ x l, F (act x l) ≤ F x + 1) :
    ∀ (w : List L) (x : X), F (w.foldl act x) ≤ F x + w.length := by
  intro w
  induction w with
  | nil => intro x; simp
  | cons l w ih =>
    intro x
    have h1 := ih (act x l)
    have h2 := hF x l
    simp only [List.foldl, List.length_cons]
    omega

/-- if `F` is 1-Lipschitz, vanishes at the base point and is attained by a word, it is the
word length -/
theorem wlen_eq (F : X → Nat) (hF : ∀ x l, F (act x l) ≤ F x + 1) (h0 : F x0 = 0) (x : X)
    (hw : ∃ w : List L, w.foldl act x0 = x ∧ w.length = F x) : wlen act x0 x = F x := by
  have hR : ReachW act x0 x (F x) := hw
  have hex : ∃ n, ReachW act x0 x n := ⟨F x, hR⟩
  have spec := least_spec (Classical.choose_spec hex)
  have e : wlen act x0 x = least (ReachW act x0 x) (Classical.choose hex) := by
    unfold wlen; rw [dif_pos hex]
  rw [e]
  obtain ⟨⟨w, hw1, hw2⟩, hmin⟩ := spec
  have h1 : F x ≤ least (ReachW act x0 x) (Classical.choose hex) := by
    have := foldl_le act F hF w x0
    rw [hw1, h0] at this; omega
  have h2 : least (ReachW act x0 x) (Classical.choose hex) ≤ F x := by
    by_cases h : least (ReachW act x0 x) (Classical.choose hex) ≤ F x
    · exact h
    · exact absurd hR (hmin _ (by omega))
  omega

end generic

/-! ## the involution Θ (a ↦ a⁻¹, ν ↦ ν) -/

def Theta (g : G) : G where
  s := g.s
  k := -g.k
  φ := fun j => -g.φ (-1 - j)
  fin := by
    obtain ⟨N, hN⟩ := g.fin
    refine ⟨N + 1, fun j hj => ?_⟩
    show -g.φ (-1 - j) = 0
    rw [hN (-1 - j) (by omega)]; rfl

theorem Theta_actA (g : G) : Theta (actA g) = actAi (Theta g) := by
  refine G.ext' rfl ?_ ?_
  · show -(g.k + 1) = -g.k - 1; omega
  · intro j
    show -(g.φ (-1 - j) + (if -1 - j = g.k then (bif g.s then 1 else 0) else 0))
      = -g.φ (-1 - j) - (if j = -g.k - 1 then (bif g.s then 1 else 0) else 0)
    by_cases h : j = -g.k - 1
    · rw [if_pos (by omega), if_pos h]; omega
    · rw [if_neg (by omega), if_neg h]; omega

theorem Theta_actNu (g : G) : Theta (actNu g) = actNu (Theta g) := rfl

theorem Theta_one : Theta one = one := G.ext' rfl (by show -(0 : Int) = 0; rfl) (fun _ => rfl)

theorem Theta_invol (g : G) : Theta (Theta g) = g :=
  G.ext' rfl (by show -(-g.k) = g.k; omega)
    (fun j => by show -(-g.φ (-1 - (-1 - j))) = g.φ j; rw [show -1 - (-1 - j) = j by omega]; omega)

theorem Theta_actAi (g : G) : Theta (actAi g) = actA (Theta g) := by
  have h1 : actA (actAi g) = g := act_inv g Gen.ai
  calc Theta (actAi g) = actA (actAi (Theta (actAi g))) := (act_inv _ Gen.ai).symm
    _ = actA (Theta (actA (actAi g))) := by rw [Theta_actA]
    _ = actA (Theta g) := by rw [h1]

/-! ## G with `S ∪ {R₀}` -/

inductive T1
  | g (γ : Gen)
  | r0

def actG1 (x : G × Bool) : T1 → G × Bool
  | .g γ => (act x.1 (if x.2 then γ.inv else γ), x.2)
  | .r0 => (x.1, !x.2)

noncomputable def F1 (x : G × Bool) : Nat := ell x.1 + (if x.2 then 1 else 0)

theorem F1_le (x : G × Bool) (l : T1) : F1 (actG1 x l) ≤ F1 x + 1 := by
  cases l with
  | g γ =>
    unfold F1
    show ell (act x.1 _) + (if x.2 then 1 else 0) ≤ _
    have := ell_act_le x.1 (if x.2 then γ.inv else γ)
    omega
  | r0 =>
    unfold F1
    show ell x.1 + (if (!x.2) then 1 else 0) ≤ ell x.1 + (if x.2 then 1 else 0) + 1
    cases x.2 <;> simp <;> omega

theorem foldl_g1 (w : List Gen) : ∀ g : G,
    (w.map T1.g).foldl actG1 (g, false) = (w.foldl act g, false) := by
  induction w with
  | nil => intro g; rfl
  | cons γ w ih => intro g; exact ih (act g γ)

/-- `|g R₀^ε|_{S∪{R₀}} = |g|_S + ε` (with `|g|_S = ℓ(g)` by `GammaMetric.wordLength_eq_ell`) -/
theorem lengthG_S (g : G) (e : Bool) :
    wlen actG1 (one, false) (g, e) = wordLength g + (if e then 1 else 0) := by
  rw [wordLength_eq_ell]
  apply wlen_eq actG1 (one, false) F1 F1_le (by unfold F1; rw [ell_one]; rfl)
  obtain ⟨w, hw, hl⟩ := exists_word g
  cases e
  · refine ⟨w.map T1.g, ?_, ?_⟩
    · rw [foldl_g1]; show (eval w, false) = _; rw [hw]
    · rw [List.length_map, hl]; rfl
  · refine ⟨w.map T1.g ++ [T1.r0], ?_, ?_⟩
    · rw [List.foldl_append, foldl_g1]; show (eval w, !false) = _; rw [hw]; rfl
    · rw [List.length_append, List.length_map, hl]; rfl

/-- the `S ∪ {R₀}`-sphere of radius `n` is `{(g,0) : |g|_S = n} ∪ {(g,1) : |g|_S = n-1}`; i.e.
the growth series is `(1+z)·U` with `U` the growth series of `(Γ, S)` -/
theorem mem_sphereGS (n : Nat) (g : G) (e : Bool) :
    wlen actG1 (one, false) (g, e) = n ↔
      (e = false ∧ wordLength g = n) ∨ (e = true ∧ 1 ≤ n ∧ wordLength g = n - 1) := by
  rw [lengthG_S]
  cases e <;> simp <;> omega

/-! ## G with `S_b ∪ {R₀}` -/

inductive T2
  | g (γ : Sb)
  | r0

def twist : Sb → Sb
  | .h .a => .h .ai
  | .h .ai => .h .a
  | .h .b => .h .bi
  | .h .bi => .h .b
  | .nu => .nu

def actG2 (x : G × Bool) : T2 → G × Bool
  | .g γ => (actSb x.1 (if x.2 then twist γ else γ), x.2)
  | .r0 => (x.1, !x.2)

noncomputable def F2 (x : G × Bool) : Nat := F x.1 + (if x.2 then 1 else 0)

theorem F2_le (x : G × Bool) (l : T2) : F2 (actG2 x l) ≤ F2 x + 1 := by
  cases l with
  | g γ =>
    unfold F2
    show F (actSb x.1 _) + (if x.2 then 1 else 0) ≤ _
    have := F_act_le x.1 (if x.2 then twist γ else γ)
    omega
  | r0 =>
    unfold F2
    show F x.1 + (if (!x.2) then 1 else 0) ≤ F x.1 + (if x.2 then 1 else 0) + 1
    cases x.2 <;> simp <;> omega

theorem foldl_g2 (w : List Sb) : ∀ g : G,
    (w.map T2.g).foldl actG2 (g, false) = (w.foldl actSb g, false) := by
  induction w with
  | nil => intro g; rfl
  | cons γ w ih => intro g; exact ih (actSb g γ)

/-- `|g R₀^ε|_{S_b∪{R₀}} = |g|_{S_b} + ε` -/
theorem lengthG_Sb (g : G) (e : Bool) :
    wlen actG2 (one, false) (g, e) = wordLengthB g + (if e then 1 else 0) := by
  rw [lengthB_eq]
  apply wlen_eq actG2 (one, false) F2 F2_le (by unfold F2; rw [F_one]; rfl)
  obtain ⟨w, hw, hl⟩ := exists_wordB g
  cases e
  · refine ⟨w.map T2.g, ?_, ?_⟩
    · rw [foldl_g2]; show (evalB w, false) = _; rw [hw]
    · rw [List.length_map, hl]; rfl
  · refine ⟨w.map T2.g ++ [T2.r0], ?_, ?_⟩
    · rw [List.foldl_append, foldl_g2]; show (evalB w, !false) = _; rw [hw]; rfl
    · rw [List.length_append, List.length_map, hl]; rfl

def sphereGb (n : Nat) : List (G × Bool) :=
  (sphereB n).map (·, false) ++ (if 1 ≤ n then (sphereB (n - 1)).map (·, true) else [])

theorem mem_map_pair {L : List G} {b e : Bool} {g : G} :
    (g, e) ∈ L.map (fun h => (h, b)) ↔ e = b ∧ g ∈ L := by
  rw [List.mem_map]
  constructor
  · rintro ⟨h, hh, he⟩
    injection he with h1 h2
    subst h1
    exact ⟨h2.symm, hh⟩
  · rintro ⟨rfl, hg⟩
    exact ⟨g, hg, rfl⟩

theorem mem_sphereGb (n : Nat) (x : G × Bool) :
    x ∈ sphereGb n ↔ wlen actG2 (one, false) x = n := by
  obtain ⟨g, e⟩ := x
  rw [lengthG_Sb]
  have hA : (g, e) ∈ (sphereB n).map (fun h => (h, false)) ↔ e = false ∧ wordLengthB g = n := by
    rw [mem_map_pair, mem_sphereB]
  have hB : (g, e) ∈ (if 1 ≤ n then (sphereB (n - 1)).map (fun h => (h, true)) else []) ↔
      1 ≤ n ∧ e = true ∧ wordLengthB g = n - 1 := by
    split
    · rw [mem_map_pair, mem_sphereB]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by assumption, h1, h2⟩
      · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
    · constructor
      · intro h; exact absurd h (List.not_mem_nil _)
      · rintro ⟨h, _⟩; omega
  unfold sphereGb
  rw [List.mem_append, hA, hB]
  cases e <;> simp <;> omega

theorem sphereGb_pw (n : Nat) : (sphereGb n).Pairwise (· ≠ ·) := by
  unfold sphereGb
  rw [List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.pairwise_map]
    exact (sphereB_pw n).imp (fun hne e => hne (congrArg Prod.fst e))
  · split
    · rw [List.pairwise_map]
      exact (sphereB_pw _).imp (fun hne e => hne (congrArg Prod.fst e))
    · exact List.Pairwise.nil
  · intro a ha b hb e
    rw [List.mem_map] at ha
    obtain ⟨_, _, rfl⟩ := ha
    split at hb
    · rw [List.mem_map] at hb
      obtain ⟨_, _, rfl⟩ := hb
      exact Bool.noConfusion (congrArg Prod.snd e)
    · exact absurd hb (List.not_mem_nil _)

def sigmaGb (n : Nat) : Int := (sphereGb n).length

/-- `σ_{G, S_b∪{R₀}} = (1+z) σ_b = (1+z)² σ_H` -/
theorem sigmaGb_eq (n : Nat) : sigmaGb n = conv (pc [1, 1]) sigmaB n := by
  rw [conv_one_plus_z]
  unfold sigmaGb sphereGb sigmaB
  rw [List.length_append, List.length_map]
  split
  · rw [List.length_map]; omega
  · simp

theorem sigmaGb_rational (n : Nat) :
    conv (pc Den) sigmaGb n = pc (pmul [1, 1] (pmul [1, 1] Num)) n := by
  have e : sigmaGb = fun m => conv (pc [1, 1]) sigmaB m := funext sigmaGb_eq
  rw [e]
  have eq : cv (pc Den) (cv (pc [1, 1]) sigmaB) = cv (pc [1, 1]) (cv (pc Den) sigmaB) :=
    swap3 _ _ _
  have hc : cv (pc Den) sigmaB = pc (pmul [1, 1] Num) := funext sigmaB_rational
  rw [hc, cv_pc] at eq
  exact congrFun eq n

/-- the growth series of `(G, S_b ∪ {R₀})` is rational: `Den · σ = (1+z)² Num` -/
theorem sigmaGb_isRatDeg : IsRatDeg sigmaGb 12 := by
  have hl : (pmul [1, 1] (pmul [1, 1] Num)).length = 13 := by decide
  have hd : Den.length = 11 := by decide
  refine ⟨pc (pmul [1, 1] (pmul [1, 1] Num)), pc Den, by rw [Den_list]; decide,
    fun k hk => pc_deg _ k (by omega), fun k hk => pc_deg _ k (by omega), sigmaGb_rational⟩

end GamPairG

#print axioms GamPairG.Theta_actA
#print axioms GamPairG.Theta_actAi
#print axioms GamPairG.Theta_invol
#print axioms GamPairG.lengthG_S
#print axioms GamPairG.mem_sphereGS
#print axioms GamPairG.lengthG_Sb
#print axioms GamPairG.mem_sphereGb
#print axioms GamPairG.sphereGb_pw
#print axioms GamPairG.sigmaGb_eq
#print axioms GamPairG.sigmaGb_isRatDeg
