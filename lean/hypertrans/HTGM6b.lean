import HTGM6

/-!
# HTGM6b: `P_F` lies over `Γ`, and `prop:label` restricts to `thm:metric`

* `evalL_g`: the first component of the value of an `S_lab`-word is the value in `Γ` (`HTGM1.eval`) of the projected
  word (`(a, f b) ↦ a`, `(a, f b)⁻¹ ↦ a⁻¹`, `(ν, 1) ↦ ν`).
* `ellL_triv`: on elements without labels, `ellL` is the length function `HTGM1.ell` of Theorem 6.1 (`thm:metric`).
-/

namespace HTGM6

open HTGM1 HTGM4 Classical

variable {F : Type} [Group F]

def projG : GenL F → Gen
  | .up _ => .a
  | .dn _ => .ai
  | .nu => .nu

theorem actL_g (p : PL F) (γ : GenL F) : (actL p γ).g = act p.g (projG γ) := by
  cases γ <;> rfl

theorem foldl_g (w : List (GenL F)) : ∀ p : PL F,
    (w.foldl actL p).g = (w.map projG).foldl act p.g := by
  induction w with
  | nil => intro p; rfl
  | cons γ w ih =>
    intro p
    simp only [List.foldl, List.map_cons]
    rw [ih, actL_g]

/-- the first component of `P_F` is `Γ` -/
theorem evalL_g (w : List (GenL F)) : (evalL w).g = eval (w.map projG) := foldl_g w oneL

theorem eTE_empty (g : G) {E : Int → Prop} (hE : ∀ j, ¬ E j) (j : Int) : eTE g E j = eT g j := by
  have hM : ∀ v, MkE g E v ↔ Mk g v := fun v =>
    ⟨fun h => h.elim id (fun h' => h'.elim (fun a => absurd a (hE _)) (fun a => absurd a (hE _))), Or.inl⟩
  have hH : InHullE g E j ↔ InHull g j :=
    ⟨fun ⟨⟨u, hu, mu⟩, ⟨v, hv, mv⟩⟩ => ⟨⟨u, hu, (hM u).1 mu⟩, ⟨v, hv, (hM v).1 mv⟩⟩,
     fun ⟨⟨u, hu, mu⟩, ⟨v, hv, mv⟩⟩ => ⟨⟨u, hu, (hM u).2 mu⟩, ⟨v, hv, (hM v).2 mv⟩⟩⟩
  unfold eTE eT
  rw [if_congr Iff.rfl (if_congr hH rfl rfl) rfl]

/-- without labels, `ellL` is the length function of Theorem 6.1 -/
theorem ellL_triv (g : G) : ellL (⟨g, fun _ => 1, ⟨0, fun _ _ => rfl⟩⟩ : PL F) = ell g := by
  have e : eTE g (lab (⟨g, fun _ => 1, ⟨0, fun _ _ => rfl⟩⟩ : PL F)) = eT g :=
    funext (eTE_empty g (fun _ h => h rfl))
  show fsum (eTE g (lab (⟨g, fun _ => 1, ⟨0, fun _ _ => rfl⟩⟩ : PL F))) + fsum (vT g) = ell g
  rw [e]
  rfl

end HTGM6

#print axioms HTGM6.evalL_g
#print axioms HTGM6.ellL_triv
