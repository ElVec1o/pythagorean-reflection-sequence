import HTGM7
import HTGM8b

/-!
# HTGM9: the vectors `G_φ`, `U_φ`; peeling one edge of a half sequence; equation (E1)

`G_φ = ∑_u x^{|φ - u_0| + B(u)}` and `U_φ = ∑_{θ,k,u} x^{|u_0 - φ + [k=0]θ| + R(θ,k,u)}` (sums over half data; they are
locally finite because balls of `P_F` are finite).  `P_a = |F| x^{dB a} G_a + (1 - x²)[a = 0]`.

* `peelB`: `∑_l c(l_0) x^{B(l)} = ∑_a c(a) P_a` for any cofactor `c`.
* `G_eq_K`, `E1`: `G = K P`, hence `x (G_{p+1} + G_{p-1}) + (1 - x²) P_p = (1 + x²) G_p`.
-/

namespace HTGM9

open PowerSeries HTGM HTGM6 HTGM8 Classical

noncomputable section

/-- right data: mode, marker `k ≥ 0`, right half -/
abbrev Jr (F : Type) [Group F] : Type := Bool × ℕ × Hs F

variable {F : Type} [Group F]

def wG (φ : ℤ) (u : Hs F) : ℕ := (φ - hd u).natAbs + B u

def wU (φ : ℤ) (j : Jr F) : ℕ :=
  (hd j.2.2 - φ + (if j.2.1 = 0 then b2i j.1 else 0)).natAbs + R j.1 j.2.1 j.2.2

def bmap (i : Hs F × Jr F) : PL F := build i.2.1 i.2.2.1 i.1 i.2.2.2

def Wt (i : Hs F × Jr F) : ℕ := ellL (bmap i)

theorem bmap_inj : Function.Injective (bmap (F := F)) := by
  rintro ⟨l, θ, k, u⟩ ⟨l', θ', k', u'⟩ h
  obtain ⟨h1, h2, h3, h4⟩ := build_inj (h : build θ k l u = build θ' k' l' u')
  subst h1 h2 h3 h4
  rfl

theorem FB_dB : FB dB := fun n =>
  (Finset.Icc (-(n : ℤ)) n).finite_toSet.subset (fun a ha => by
    have ha' : dB a ≤ n := ha
    unfold dB at ha'
    simp only [Finset.coe_Icc, Set.mem_Icc]
    split_ifs at ha' <;> omega)

section fin

variable [Fintype F]

theorem FB_Wt : FB (Wt (F := F)) := fun n => (ball_finite n).preimage bmap_inj.injOn

theorem FB_wG (φ : ℤ) : FB (wG (F := F) φ) :=
  FB.of_le FB_Wt (fun u => ((trivH, (false, 0, u)) : Hs F × Jr F))
    (fun _ _ h => (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2) (φ.natAbs + 1) (fun u => by
      show ellL (build false 0 trivH u) ≤ _
      rw [ellL_build, B_triv, R_zero, if_pos rfl]
      unfold wG
      show 0 + (hd u - 0 - 1 + 0).natAbs + B u ≤ (φ - hd u).natAbs + B u + (φ.natAbs + 1)
      omega)

theorem FB_wU (φ : ℤ) : FB (wU (F := F) φ) :=
  FB.of_le FB_Wt (fun j => ((trivH, j) : Hs F × Jr F)) (fun _ _ h => (Prod.mk.inj h).2)
    (φ.natAbs + 1) (fun j => by
      obtain ⟨θ, k, u⟩ := j
      show ellL (build θ k trivH u) ≤ _
      rw [ellL_build, B_triv]
      unfold wU
      show 0 + (hd u - 0 - 1 + (if k = 0 then b2i θ else 0)).natAbs + R θ k u ≤
        (hd u - φ + (if k = 0 then b2i θ else 0)).natAbs + R θ k u + (φ.natAbs + 1)
      generalize (if k = 0 then b2i θ else 0) = c
      omega)

variable (F) (A : Type*) [CommRing A]

/-- `G_φ` -/
def Gs (φ : ℤ) : A⟦X⟧ := psum fun u : Hs F => X ^ wG φ u

/-- `U_φ` -/
def Us (φ : ℤ) : A⟦X⟧ := psum fun j : Jr F => X ^ wU φ j

/-- `P_a = |F| x^{dB a} G_a + (1 - x²)[a = 0]` -/
def Pv (a : ℤ) : A⟦X⟧ :=
  (Fintype.card F : A⟦X⟧) * X ^ dB a * Gs F A a + (1 - X ^ 2) * (if a = 0 then 1 else 0)

variable {F}

omit [Fintype F] in
theorem pow_Bcons (x : ℤ × F) (l : Hs F) : (X : A⟦X⟧) ^ B (cons x l) =
    X ^ dB x.1 * X ^ wG x.1 l + (1 - X ^ 2) * (if x = (0, 1) ∧ l = trivH then 1 else 0) := by
  by_cases h : x = (0, 1) ∧ l = trivH
  · obtain ⟨hx, hl⟩ := h
    subst hx hl
    rw [if_pos ⟨rfl, rfl⟩, Bcons_triv]
    have e1 : dB ((0 : ℤ), (1 : F)).1 = 2 := rfl
    have e2 : wG ((0 : ℤ), (1 : F)).1 (trivH : Hs F) = 0 := by
      show ((0 : ℤ) - 0).natAbs + B (trivH : Hs F) = 0
      rw [B_triv]
      rfl
    rw [e1, e2]
    ring
  · rw [if_neg h, Bcons_ne h, mul_zero, add_zero, ← pow_add]
    congr 1
    unfold wG
    omega

variable (F)

theorem psum_Bcons (x : ℤ × F) : LF (fun l : Hs F => (X : A⟦X⟧) ^ B (cons x l)) ∧
    psum (fun l : Hs F => (X : A⟦X⟧) ^ B (cons x l)) =
      X ^ dB x.1 * Gs F A x.1 + (1 - X ^ 2) * (if x = (0, 1) then 1 else 0) := by
  have h0 : LF fun l : Hs F => (X : A⟦X⟧) ^ wG x.1 l := LF_pow (FB_wG x.1)
  have h1 : LF fun l : Hs F => (X : A⟦X⟧) ^ dB x.1 * X ^ wG x.1 l := h0.mul_left _
  have h2 : LF fun l : Hs F => (1 - (X : A⟦X⟧) ^ 2) * (if x = (0, 1) ∧ l = trivH then 1 else 0) :=
    LF.single trivH (fun l hl => by rw [if_neg (fun h => hl h.2), mul_zero])
  have e : (fun l : Hs F => (X : A⟦X⟧) ^ B (cons x l)) = fun l =>
      X ^ dB x.1 * X ^ wG x.1 l + (1 - X ^ 2) * (if x = (0, 1) ∧ l = trivH then 1 else 0) :=
    funext (pow_Bcons A x)
  rw [e]
  refine ⟨h1.add h2, ?_⟩
  rw [psum_add h1 h2, psum_mul_left h0,
    psum_single (t := fun l : Hs F => (1 - (X : A⟦X⟧) ^ 2) * (if x = (0, 1) ∧ l = trivH then 1 else 0))
      trivH (fun l hl => by
        show (1 - (X : A⟦X⟧) ^ 2) * (if x = (0, 1) ∧ l = trivH then 1 else 0) = 0
        rw [if_neg (fun h => hl h.2), mul_zero])]
  have hc : (x = (0, 1) ∧ (trivH : Hs F) = trivH) ↔ x = (0, 1) := ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩
  rw [if_congr hc rfl rfl]
  rfl

/-- **Peeling the first edge of a half sequence.** -/
theorem peelB (c : ℤ → A⟦X⟧) (hLF : LF fun l : Hs F => c (hd l) * X ^ B l) :
    psum (fun l : Hs F => c (hd l) * X ^ B l) = psum fun a : ℤ => c a * Pv F A a := by
  have hJ : LF fun p : (ℤ × F) × Hs F => c p.1.1 * X ^ B (cons p.1 p.2) :=
    hLF.comp_injective consEquiv consEquiv.injective
  have hin : ∀ x : ℤ × F, (psum fun l : Hs F => c x.1 * X ^ B (cons x l)) =
      c x.1 * (X ^ dB x.1 * Gs F A x.1 + (1 - X ^ 2) * (if x = (0, 1) then 1 else 0)) := fun x => by
    rw [psum_mul_left (psum_Bcons F A x).1, (psum_Bcons F A x).2]
  have hI : LF fun x : ℤ × F =>
      c x.1 * (X ^ dB x.1 * Gs F A x.1 + (1 - X ^ 2) * (if x = (0, 1) then 1 else 0)) := by
    have h := hJ.curry_outer
    have e : (fun x : ℤ × F => psum fun l : Hs F => c x.1 * X ^ B (cons x l)) = fun x =>
        c x.1 * (X ^ dB x.1 * Gs F A x.1 + (1 - X ^ 2) * (if x = (0, 1) then 1 else 0)) := funext hin
    rw [← e]
    exact h
  have hsum : ∀ a : ℤ, ∑ f : F, c a * (X ^ dB a * Gs F A a +
      (1 - X ^ 2) * (if ((a, f) : ℤ × F) = (0, 1) then 1 else 0)) = c a * Pv F A a := by
    intro a
    have h2 : ∑ f : F, (if ((a, f) : ℤ × F) = (0, 1) then (1 : A⟦X⟧) else 0) =
        if a = 0 then 1 else 0 := by
      by_cases ha : a = 0
      · subst ha
        rw [if_pos rfl, Finset.sum_eq_single (1 : F)
          (fun f _ hf => if_neg (fun h => hf (Prod.mk.inj h).2))
          (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
      · rw [if_neg ha]
        exact Finset.sum_eq_zero fun f _ => if_neg (fun h => ha (Prod.mk.inj h).1)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum, h2]
    unfold Pv
    ring
  calc psum (fun l : Hs F => c (hd l) * X ^ B l)
      = psum (fun p : (ℤ × F) × Hs F => c p.1.1 * X ^ B (cons p.1 p.2)) :=
        (psum_equiv consEquiv _).symm
    _ = psum fun x : ℤ × F => psum fun l : Hs F => c x.1 * X ^ B (cons x l) := psum_curry hJ
    _ = psum fun x : ℤ × F =>
          c x.1 * (X ^ dB x.1 * Gs F A x.1 + (1 - X ^ 2) * (if x = (0, 1) then 1 else 0)) :=
        psum_congr hin
    _ = psum fun a : ℤ => psum fun f : F => c a * (X ^ dB a * Gs F A a +
          (1 - X ^ 2) * (if ((a, f) : ℤ × F) = (0, 1) then 1 else 0)) := psum_curry hI
    _ = psum fun a : ℤ => c a * Pv F A a := psum_congr fun a => by
        rw [psum_fintype]
        exact hsum a

/-- `G = K P` -/
theorem G_eq_K (φ : ℤ) : Gs F A φ = Kc (Pv F A) φ := by
  have e : (fun u : Hs F => (X : A⟦X⟧) ^ wG φ u) = fun u => X ^ (φ - hd u).natAbs * X ^ B u :=
    funext fun u => pow_add _ _ _
  have hLF : LF fun u : Hs F => (X : A⟦X⟧) ^ (φ - hd u).natAbs * X ^ B u := by
    rw [← e]
    exact LF_pow (FB_wG φ)
  unfold Gs
  rw [e]
  exact peelB F A (fun a => X ^ (φ - a).natAbs) hLF

/-- **(E1)** -/
theorem E1 (p : ℤ) : X * (Gs F A (p + 1) + Gs F A (p - 1)) + (1 - X ^ 2) * Pv F A p =
    (1 + X ^ 2) * Gs F A p := by
  rw [G_eq_K F A (p + 1), G_eq_K F A (p - 1), G_eq_K F A p]
  exact Kloc _ p

/-- `a ↦ c_a P_a` is locally finite for every cofactor -/
theorem LF_Pv (c : ℤ → A⟦X⟧) : LF fun a : ℤ => c a * Pv F A a := by
  have h1 : LF fun a : ℤ => (X : A⟦X⟧) ^ dB a * ((Fintype.card F : A⟦X⟧) * Gs F A a * c a) :=
    LF_of_FB FB_dB _
  have h2 : LF fun a : ℤ => (if a = 0 then (1 - (X : A⟦X⟧) ^ 2) * c a else 0) :=
    LF.single 0 (fun a ha => if_neg ha)
  have e : (fun a : ℤ => c a * Pv F A a) = fun a =>
      X ^ dB a * ((Fintype.card F : A⟦X⟧) * Gs F A a * c a) +
        (if a = 0 then (1 - (X : A⟦X⟧) ^ 2) * c a else 0) := funext fun a => by
    unfold Pv
    split_ifs <;> ring
  rw [e]
  exact h1.add h2

end fin

end

end HTGM9

#print axioms HTGM9.peelB
#print axioms HTGM9.E1
