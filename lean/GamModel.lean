/-
GamModel.lean  --  core Lean 4 (v4.13.0), imports only `GammaMetric` (itself import-free).

gamma.tex, §`sec:rational`, Proposition `prop:rational`, the group-theoretic part:
  b = ν a ν,  S₀ = {a^{±1}, b^{±1}},  S_b = S₀ ∪ {ν},
  Γ⁺ = ⟨a, b⟩ ≅ Z ≀ Z,  Γ = Γ⁺ ⋊ ⟨ν⟩,  and the action rules
    g a = (+1, k+1, x + e_k),  g b = (+1, k+1, x - e_k),
    g a⁻¹ = (+1, k-1, x - e_{k-1}),  g b⁻¹ = (+1, k-1, x + e_{k-1}).

Model (from `GammaMetric`, unchanged): an element of `Γ` is a triple `(s, k, φ)`, lamp values
`x_j = xf g j = 2 φ_j - τ_j`; `actA`, `actAi`, `actNu` are right multiplication by `a`, `a⁻¹`, `ν`;
`GammaMetric.Phi` identifies triples injectively with affine maps `z ↦ ± t^k z + P(t)` over
`Z[t, t⁻¹]`, intertwining the actions with composition (`GammaMetric.Phi_act`, `Phi_injective`).
Here `b` and `b⁻¹` are DEFINED as the composites `ν a ν` and `ν a⁻¹ ν`; nothing about `b` is assumed.

Proved here:
  * `rules_a`, `rules_ai`, `rules_b`, `rules_bi`: the paper's four action rules on `s = +1`;
  * `affB`: the affine map of `b` is `z ↦ t z - (1 - t)`;
  * `nu_conj_a`, `nu_conj_b`: conjugation by `ν` exchanges `a` and `b` (as maps of the model);
  * `split`: every element is `h` or `h ν` with `h ∈ Γ⁺ = {s = +1}`, uniquely, `ν ∉ Γ⁺`, `ν² = 1`;
  * `evalH_s`: every word over `S₀` lands in `Γ⁺`;
  * Z ≀ Z = `WZ` (pairs `(k, f)`, `f : Z → Z` finitely supported, `(k,f)(k',f') = (k+k', f + f'(· - k))`)
    with its group laws (`WZ.mul_assoc`, `WZ.one_mul`, `WZ.mul_one`, `WZ.mul_inv`);
    `theta : (s = +1 triples) → WZ`, `(+1,k,φ) ↦ (k, φ)` is a bijection (`theta_injective`,
    `theta_surjective`) carrying `a ↦ A = (1, δ₀)`, `b ↦ B = (1, 0)` and words to products
    (`theta_evalH`), and the affine composition on `Γ⁺` to the product of `WZ`
    (`Phi_mul`): `Phi g ∘ Phi h = Phi (θ⁻¹ (θ g · θ h))`.  So `Γ⁺` (as a set of affine maps closed
    under composition) is isomorphic to `Z ≀ Z`.
  That `⟨a,b⟩` is ALL of `Γ⁺` is the upper bound of `GamLengthH` (`GamLengthH.exists_wordH`).

Scope (not formalised): the identification of these formal affine maps over `Z[t^{±1}]` with the
plane isometries of gamma.tex (needs `t` transcendental of modulus one), as in `GammaMetric`.
No `sorry`, no `native_decide`, no axioms beyond Lean's core ones.
-/
import GammaMetric

namespace GamModel

open GammaMetric

/-! ## `b = ν a ν` and the generating sets -/

def actB (g : G) : G := actNu (actA (actNu g))
def actBi (g : G) : G := actNu (actAi (actNu g))

/-- `S₀ = {a, a⁻¹, b, b⁻¹}` -/
inductive S0
  | a
  | ai
  | b
  | bi
  deriving DecidableEq

def S0.inv : S0 → S0
  | .a => .ai
  | .ai => .a
  | .b => .bi
  | .bi => .b

def actH (g : G) : S0 → G
  | .a => actA g
  | .ai => actAi g
  | .b => actB g
  | .bi => actBi g

def evalH (w : List S0) : G := w.foldl actH one

theorem actH_inv (g : G) (γ : S0) : actH (actH g γ) γ.inv = g := by
  cases γ
  · exact act_inv g Gen.a
  · exact act_inv g Gen.ai
  · show actNu (actAi (actNu (actNu (actA (actNu g))))) = g
    have e : actNu (actNu (actA (actNu g))) = actA (actNu g) := act_inv _ Gen.nu
    rw [e]
    have e2 : actAi (actA (actNu g)) = actNu g := act_inv _ Gen.a
    rw [e2]; exact act_inv g Gen.nu
  · show actNu (actA (actNu (actNu (actAi (actNu g))))) = g
    have e : actNu (actNu (actAi (actNu g))) = actAi (actNu g) := act_inv _ Gen.nu
    rw [e]
    have e2 : actA (actAi (actNu g)) = actNu g := act_inv _ Gen.ai
    rw [e2]; exact act_inv g Gen.nu

/-! ## The action rules (paper's display) -/

theorem xf_nu (g : G) (j : Int) : xf (actNu g) j = xf g j := rfl

theorem rules_a (g : G) (hs : g.s = true) :
    (actA g).s = true ∧ (actA g).k = g.k + 1 ∧
      ∀ j, xf (actA g) j = xf g j + (if j = g.k then 1 else 0) := by
  refine ⟨hs, rfl, fun j => ?_⟩
  rw [xf_actA]; simp [hs, sg]

theorem rules_ai (g : G) (hs : g.s = true) :
    (actAi g).s = true ∧ (actAi g).k = g.k - 1 ∧
      ∀ j, xf (actAi g) j = xf g j - (if j = g.k - 1 then 1 else 0) := by
  refine ⟨hs, rfl, fun j => ?_⟩
  rw [xf_actAi]; simp [hs, sg]

theorem rules_b (g : G) (hs : g.s = true) :
    (actB g).s = true ∧ (actB g).k = g.k + 1 ∧
      ∀ j, xf (actB g) j = xf g j - (if j = g.k then 1 else 0) := by
  refine ⟨by show (!!g.s) = true; rw [hs]; rfl, rfl, fun j => ?_⟩
  show xf (actA (actNu g)) j = _
  rw [xf_actA]
  show xf g j + (if j = g.k then sg (!g.s) else 0) = _
  rw [hs]; simp [sg]; split <;> omega

theorem rules_bi (g : G) (hs : g.s = true) :
    (actBi g).s = true ∧ (actBi g).k = g.k - 1 ∧
      ∀ j, xf (actBi g) j = xf g j + (if j = g.k - 1 then 1 else 0) := by
  refine ⟨by show (!!g.s) = true; rw [hs]; rfl, rfl, fun j => ?_⟩
  show xf (actAi (actNu g)) j = _
  rw [xf_actAi]
  show xf g j - (if j = g.k - 1 then sg (!g.s) else 0) = _
  rw [hs]; simp [sg]; split <;> omega

/-- the affine map of `b`: `z ↦ t z - (1 - t)` (coefficients `-1` at `t⁰`, `+1` at `t¹`) -/
theorem affB : (affGen .nu).comp ((affGen .a).comp (affGen .nu)) =
    ⟨true, 1, fun m => if m = 0 then -1 else if m = 1 then 1 else 0⟩ := by
  apply Aff.ext'
  · rfl
  · rfl
  · intro m
    show sg false * (sg true * 0 + (if m - 0 = 0 then 1 else if m - 0 = 1 then -1 else 0)) + 0 = _
    simp only [sg, cond_true, cond_false]
    (repeat' split) <;> omega

theorem Aff.comp_assoc (A B C : Aff) : (A.comp B).comp C = A.comp (B.comp C) := by
  apply Aff.ext'
  · show ((A.s == B.s) == C.s) = (A.s == (B.s == C.s))
    cases A.s <;> cases B.s <;> cases C.s <;> rfl
  · show A.k + B.k + C.k = A.k + (B.k + C.k); omega
  · intro m
    show sg (A.s == B.s) * C.P (m - (A.k + B.k)) + (sg A.s * B.P (m - A.k) + A.P m)
      = sg A.s * (sg B.s * C.P (m - A.k - B.k) + B.P (m - A.k)) + A.P m
    rw [show m - (A.k + B.k) = m - A.k - B.k by omega]
    cases A.s <;> cases B.s <;> simp [sg] <;> omega

/-- `Phi` turns `actB` into right composition with the affine map of `b` -/
theorem Phi_actB (g : G) :
    Phi (actB g) = (Phi g).comp ((affGen .nu).comp ((affGen .a).comp (affGen .nu))) := by
  show Phi (act (act (act g .nu) .a) .nu) = _
  rw [Phi_act, Phi_act, Phi_act, Aff.comp_assoc, Aff.comp_assoc]

/-- conjugation by `ν` sends `a` to `b` and `b` to `a` (as right actions on the model) -/
theorem nu_conj_a (g : G) : actNu (actA (actNu g)) = actB g := rfl

theorem nu_conj_b (g : G) : actNu (actB (actNu g)) = actA g := by
  show actNu (actNu (actA (actNu (actNu g)))) = actA g
  have e : actNu (actNu g) = g := act_inv g Gen.nu
  rw [e]; exact act_inv _ Gen.nu

/-! ## The splitting `Γ = Γ⁺ ⋊ ⟨ν⟩` in the model -/

theorem nu_sq (g : G) : actNu (actNu g) = g := act_inv g Gen.nu

/-- Every element is `h` or `h ν` with `h.s = +1`, and not both; `ν ∉ Γ⁺`. -/
theorem split (g : G) :
    (g.s = true ∧ ¬ ∃ h : G, h.s = true ∧ actNu h = g) ∨
    (g.s = false ∧ (actNu g).s = true ∧ actNu (actNu g) = g) := by
  cases hs : g.s
  · exact Or.inr ⟨rfl, by show (!g.s) = true; rw [hs]; rfl, nu_sq g⟩
  · refine Or.inl ⟨rfl, fun ⟨h, hh, e⟩ => ?_⟩
    have : g.s = false := by rw [← e]; show (!h.s) = false; rw [hh]; rfl
    rw [hs] at this; exact Bool.noConfusion this

theorem nu_not_pos : (actNu one).s = false := rfl

theorem actH_s (g : G) (γ : S0) (hs : g.s = true) : (actH g γ).s = true := by
  cases γ
  · exact (rules_a g hs).1
  · exact (rules_ai g hs).1
  · exact (rules_b g hs).1
  · exact (rules_bi g hs).1

theorem foldl_s (w : List S0) : ∀ g : G, g.s = true → (w.foldl actH g).s = true := by
  induction w with
  | nil => intro g h; exact h
  | cons γ w ih => intro g h; exact ih (actH g γ) (actH_s g γ h)

/-- `⟨a, b⟩ ≤ Γ⁺` -/
theorem evalH_s (w : List S0) : (evalH w).s = true := foldl_s w one rfl

/-! ## `Z ≀ Z` and the isomorphism -/

structure WZ where
  k : Int
  f : Int → Int
  fin : ∃ N : Nat, SuppZ f N

theorem WZ.ext' {p q : WZ} (hk : p.k = q.k) (hf : ∀ j, p.f j = q.f j) : p = q := by
  cases p; cases q
  simp only [WZ.mk.injEq]
  exact ⟨hk, funext hf⟩

def WZ.mul (p q : WZ) : WZ where
  k := p.k + q.k
  f := fun j => p.f j + q.f (j - p.k)
  fin := by
    obtain ⟨N, hN⟩ := p.fin
    obtain ⟨M, hM⟩ := q.fin
    refine ⟨N + M + p.k.natAbs, fun j hj => ?_⟩
    show p.f j + q.f (j - p.k) = 0
    rw [hN j (by omega), hM (j - p.k) (by omega)]; rfl

def WZ.one : WZ := ⟨0, fun _ => 0, ⟨0, fun _ _ => rfl⟩⟩

def WZ.inv (p : WZ) : WZ where
  k := -p.k
  f := fun j => -p.f (j + p.k)
  fin := by
    obtain ⟨N, hN⟩ := p.fin
    refine ⟨N + p.k.natAbs, fun j hj => ?_⟩
    show -p.f (j + p.k) = 0
    rw [hN (j + p.k) (by omega)]; rfl

theorem WZ.mul_assoc (p q r : WZ) : (p.mul q).mul r = p.mul (q.mul r) := by
  apply WZ.ext'
  · show p.k + q.k + r.k = p.k + (q.k + r.k); omega
  · intro j
    show p.f j + q.f (j - p.k) + r.f (j - (p.k + q.k)) = p.f j + (q.f (j - p.k) + r.f (j - p.k - q.k))
    rw [show j - (p.k + q.k) = j - p.k - q.k by omega]; omega

theorem WZ.one_mul (p : WZ) : WZ.one.mul p = p := by
  apply WZ.ext'
  · show 0 + p.k = p.k; omega
  · intro j; show 0 + p.f (j - 0) = p.f j; rw [show j - 0 = j by omega]; omega

theorem WZ.mul_one (p : WZ) : p.mul WZ.one = p := by
  apply WZ.ext'
  · show p.k + 0 = p.k; omega
  · intro j; show p.f j + 0 = p.f j; omega

theorem WZ.mul_inv (p : WZ) : p.mul p.inv = WZ.one := by
  apply WZ.ext'
  · show p.k + -p.k = 0; omega
  · intro j; show p.f j + -p.f (j - p.k + p.k) = 0; rw [show j - p.k + p.k = j by omega]; omega

theorem WZ.inv_mul (p : WZ) : p.inv.mul p = WZ.one := by
  apply WZ.ext'
  · show -p.k + p.k = 0; omega
  · intro j; show -p.f (j + p.k) + p.f (j - -p.k) = 0; rw [show j - -p.k = j + p.k by omega]; omega

/-- `A = (1, δ₀)` (image of `a`) and `B = (1, 0)` (image of `b`) -/
def WZ.A : WZ := ⟨1, fun j => if j = 0 then 1 else 0, ⟨1, fun j hj => by
  show (if j = 0 then 1 else 0) = 0; rw [if_neg (by omega)]⟩⟩
def WZ.B : WZ := ⟨1, fun _ => 0, ⟨0, fun _ _ => rfl⟩⟩

def S0.img : S0 → WZ
  | .a => WZ.A
  | .ai => WZ.A.inv
  | .b => WZ.B
  | .bi => WZ.B.inv

def theta (g : G) : WZ := ⟨g.k, g.φ, g.fin⟩

def thetaInv (p : WZ) : G := ⟨true, p.k, p.f, p.fin⟩

theorem theta_injective {g h : G} (hg : g.s = true) (hh : h.s = true) (e : theta g = theta h) :
    g = h :=
  G.ext' (by rw [hg, hh]) (congrArg WZ.k e) (fun j => congrFun (congrArg WZ.f e) j)

theorem theta_surjective (p : WZ) : (thetaInv p).s = true ∧ theta (thetaInv p) = p :=
  ⟨rfl, rfl⟩

theorem thetaInv_theta {g : G} (hg : g.s = true) : thetaInv (theta g) = g :=
  G.ext' hg.symm rfl (fun _ => rfl)

theorem theta_actH (g : G) (hs : g.s = true) (γ : S0) :
    theta (actH g γ) = (theta g).mul γ.img := by
  cases γ
  · apply WZ.ext'
    · rfl
    · intro j
      show g.φ j + (if j = g.k then (bif g.s then 1 else 0) else 0)
        = g.φ j + (if j - g.k = 0 then 1 else 0)
      rw [hs]; simp only [cond_true]; (repeat' split) <;> omega
  · apply WZ.ext'
    · show g.k - 1 = g.k + -1; omega
    · intro j
      show g.φ j - (if j = g.k - 1 then (bif g.s then 1 else 0) else 0)
        = g.φ j + -(if j - g.k + 1 = 0 then 1 else 0)
      rw [hs]; simp only [cond_true]; (repeat' split) <;> omega
  · apply WZ.ext'
    · rfl
    · intro j
      show g.φ j + (if j = g.k then (bif !g.s then 1 else 0) else 0) = g.φ j + 0
      rw [hs]; simp
  · apply WZ.ext'
    · show g.k - 1 = g.k + -1; omega
    · intro j
      show g.φ j - (if j = g.k - 1 then (bif !g.s then 1 else 0) else 0) = g.φ j + -0
      rw [hs]; simp

def WZ.prod (p : WZ) (w : List S0) : WZ := w.foldl (fun q γ => q.mul γ.img) p

theorem theta_foldl (w : List S0) : ∀ g : G, g.s = true →
    theta (w.foldl actH g) = (theta g).prod w := by
  induction w with
  | nil => intro g _; rfl
  | cons γ w ih =>
    intro g hs
    show theta (w.foldl actH (actH g γ)) = List.foldl _ ((theta g).mul γ.img) w
    rw [ih (actH g γ) (actH_s g γ hs), theta_actH g hs γ]; rfl

/-- words over `S₀` evaluate in `Γ⁺` exactly as the corresponding products in `Z ≀ Z` -/
theorem theta_evalH (w : List S0) : theta (evalH w) = WZ.one.prod w :=
  theta_foldl w one rfl

/-! ## The group law of `Γ⁺` (affine composition) is the product of `Z ≀ Z` -/

/-- the travel indicator is a cocycle: `τ(k+k')_j = τ(k)_j + τ(k')_{j-k}` -/
theorem tau_cocycle (k k' j : Int) : tau (k + k') j = tau k j + tau k' (j - k) := by
  unfold tau; (repeat' split) <;> omega

theorem Phi_mul {g h : G} (hg : g.s = true) (hh : h.s = true) :
    (Phi g).comp (Phi h) = Phi (thetaInv ((theta g).mul (theta h))) := by
  apply Aff.ext'
  · show (g.s == h.s) = true; rw [hg, hh]; rfl
  · rfl
  · intro m
    show sg g.s * (xf h (m - g.k) - xf h (m - g.k - 1)) + (xf g m - xf g (m - 1))
      = (2 * (g.φ m + h.φ (m - g.k)) - tau (g.k + h.k) m)
        - (2 * (g.φ (m - 1) + h.φ (m - 1 - g.k)) - tau (g.k + h.k) (m - 1))
    rw [hg, tau_cocycle, tau_cocycle, show m - 1 - g.k = m - g.k - 1 by omega]
    unfold xf
    simp only [sg, cond_true]
    omega

end GamModel

#print axioms GamModel.rules_a
#print axioms GamModel.rules_b
#print axioms GamModel.rules_ai
#print axioms GamModel.rules_bi
#print axioms GamModel.affB
#print axioms GamModel.Phi_actB
#print axioms GamModel.nu_conj_b
#print axioms GamModel.split
#print axioms GamModel.evalH_s
#print axioms GamModel.WZ.mul_assoc
#print axioms GamModel.WZ.mul_inv
#print axioms GamModel.theta_injective
#print axioms GamModel.theta_evalH
#print axioms GamModel.Phi_mul
