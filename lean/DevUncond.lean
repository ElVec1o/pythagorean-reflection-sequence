/-
DevUncond.lean  --  Mathlib-free (Lean core v4.13.0).  Imports DevKerQuad, DevSphere.

thm:general and thm:quad with the kernel hypothesis `KerHyp` DISCHARGED, for the concrete model
W_T = image of G in L ⋉ Λ/μΛ (`evM`, DevKer), and stated as sphere-size (in)equalities
(`sph`, DevSphere): u_d = `sph eval d`, u^T_d = `sph (evM hM ∘ eval) d`.

* `thm_general_model`: for any M with the properties `IdealM` and K = min Φ over M ∖ 0
  (hK1, hK2): u^T_d = u_d for 2d < K, and u^T_n < u_n at 2n = K.
* `thm_general_transcendental`: M = {0} has `IdealM`; then u^T_d = u_d for all d.
* `thm_quad_uncond`: for μ = ct² ∓ et + c with c ≥ 2, 0 < e < 2c, e ≠ c and c, e not both even
  (true when gcd(c, e) = 1): u^T_d = u_d for 2d < λ(c, e) and u^T_n < u_n at 2n = λ(c, e),
  i.e. n_T = λ(c, e)/2 = 6c + min(e, 3(c − e)) (e < c), 3(c + e) (e > c).  No hypothesis besides
  the arithmetic conditions on (c, e).
* `triangle_1_2`: the (1, 2) triangle (μ = 5t² + 6t + 5): spheres agree for d ≤ 32, differ at 33.

What is still NOT formal (and is the only remaining input): that the concrete model is W_T, i.e.
that (ℓ, [P]) ↦ (z ↦ ℓ(ζ)(z) + P(ζ)) is injective on L ⋉ Λ/μ_TΛ.  This is the pair of facts
about the complex number ζ_T: it is not a root of unity, and {P ∈ Λ : P(ζ_T) = 0} = μ_T·Λ
(μ_T its primitive minimal polynomial; for β² ∈ Q this is μ_T = ct² − e't + c with
ζ + ζ⁻¹ = e'/c, a two-line computation in the draft, plus Gauss's lemma over Z).
-/
import DevKerQuad
import DevSphere

namespace Dev

theorem isLen_iff {g : GEl} {n : Nat} : IsLen g n ↔ LenF eval g n := Iff.rfl

/-- **thm:general in the model** -/
theorem thm_general_model {M : (Int → Int) → Prop} (hM : IdealM M) {K : Int}
    (hK1 : ∀ b p s, M b → IsSpan b p s → K ≤ PhiW b p s)
    (hK2 : ∃ b p s, M b ∧ IsSpan b p s ∧ PhiW b p s = K) :
    KerHyp (evM hM) M ∧
    (∀ d : Nat, 2 * (d : Int) < K → sph eval d = sph (fun w => evM hM (eval w)) d) ∧
    (∃ n : Nat, 2 * (n : Int) = K ∧ sph (fun w => evM hM (eval w)) n < sph eval n) := by
  have hev := kerHyp_model hM
  refine ⟨hev, fun d hd => sph_eq eval (evM hM) (fun w w' hl h => ev_inj hev hM.hfin hK1 hl h) hd,
    ?_⟩
  obtain ⟨n, g, g', hn, hg, hg', hne, he⟩ := collision hev hM.hconj hK2
  exact ⟨n, hn, sph_lt eval (evM hM) ⟨g, g', hg, hg', hne, he⟩⟩

/-! ## the transcendental case -/

def M0 (b : Int → Int) : Prop := ∀ j, b j = 0

theorem M0_ideal : IdealM M0 where
  hzero := fun _ => rfl
  hadd := fun a b ha hb j => by show a j + b j = 0; rw [ha j, hb j]; rfl
  hneg := fun a ha j => by show -a j = 0; rw [ha j]; rfl
  hact := fun l a ha j => by
    have ha' : ∀ j, a j = 0 := ha
    unfold act; cases l.neg <;> cases l.refl <;> simp [ha']
  hconj := fun l a ha j => by
    have ha' : ∀ j, a j = 0 := ha
    unfold conjA; cases l.neg <;> cases l.refl <;> simp [ha']
  hfin := fun a ha => ⟨0, fun k hk => absurd (ha k) hk⟩
  hdop := fun a hfa hd => by
    have := Dop_inj hfa fin_zero (fun j => by rw [hd j]; show (0 : Int) = 0 - 0; rfl)
    exact this
  hhalf := fun b hb j => by have := hb j; dsimp only at this; omega

/-- **ζ transcendental**: L ⋉ Λ itself; G embeds and all spheres agree -/
theorem thm_general_transcendental :
    (∀ g g', InG g → InG g' → evM M0_ideal g = evM M0_ideal g' → g = g') ∧
    ∀ d : Nat, sph eval d = sph (fun w => evM M0_ideal (eval w)) d := by
  have hev := kerHyp_model M0_ideal
  have hinj := fun g g' hg hg' h => transcendental_case hev (fun b hb => hb) (g := g) (g' := g') hg hg' h
  refine ⟨hinj, fun d => ?_⟩
  exact sph_eq eval (evM M0_ideal) (K := 2 * (d : Int) + 1)
    (fun w w' _ h => hinj _ _ (eval_inG w) (eval_inG w') h) (by omega)

/-! ## thm:quad -/

theorem quad_h1 {c e sgn : Int} (hc : 2 ≤ c) (he : 0 < e) (he2 : e < 2 * c)
    (hsgn : sgn = 1 ∨ sgn = -1) : sgn * e ≠ 2 * c := by
  rcases hsgn with h | h <;> subst h <;> omega

theorem quad_hpar {c e sgn : Int} (hpar : c % 2 = 1 ∨ e % 2 = 1) (hsgn : sgn = 1 ∨ sgn = -1) :
    c % 2 = 1 ∨ (sgn * e) % 2 = 1 := by
  rcases hsgn with h | h <;> subst h <;> omega

theorem quad_K {c e : Int} (hc : 2 ≤ c) (he : 0 < e) (he2 : e < 2 * c) (hne : e ≠ c)
    (sgn : Int) (hsgn : sgn = 1 ∨ sgn = -1) :
    (∀ b p s, Mq c (sgn * e) b → IsSpan b p s → lam c e ≤ PhiW b p s) ∧
      (∃ b p s, Mq c (sgn * e) b ∧ IsSpan b p s ∧ PhiW b p s = lam c e) := by
  rcases hsgn with h | h <;> subst h
  · rw [show (1 : Int) * e = e by omega]; exact ⟨Mq_K1 hc he he2 hne, Mq_K2 hc he he2 hne⟩
  · rw [show (-1 : Int) * e = -e by omega]; exact ⟨MqN_K1 hc he he2 hne, MqN_K2 hc he he2 hne⟩

/-- **thm:quad, unconditional in the model**: μ_T = ct² − σet + c (σ = ±1); the kernel
hypothesis holds, the spheres of G and of W_T agree below λ/2 and differ at λ/2 -/
theorem thm_quad_uncond {c e : Int} (hc : 2 ≤ c) (he : 0 < e) (he2 : e < 2 * c) (hne : e ≠ c)
    (hpar : c % 2 = 1 ∨ e % 2 = 1) (sgn : Int) (hsgn : sgn = 1 ∨ sgn = -1) :
    IdealM (Mq c (sgn * e)) ∧
    ∀ hM : IdealM (Mq c (sgn * e)),
      KerHyp (evM hM) (Mq c (sgn * e)) ∧
      (∀ d : Nat, 2 * (d : Int) < lam c e → sph eval d = sph (fun w => evM hM (eval w)) d) ∧
      (∃ n : Nat, 2 * (n : Int) = lam c e ∧ sph (fun w => evM hM (eval w)) n < sph eval n) := by
  refine ⟨Mq_ideal (quad_h1 hc he he2 hsgn) (quad_hpar hpar hsgn), fun hM => ?_⟩
  obtain ⟨hK1, hK2⟩ := quad_K hc he he2 hne sgn hsgn
  exact thm_general_model hM hK1 hK2

/-- the triangle with legs 1, 2: ζ + ζ⁻¹ = −6/5, μ_T = 5t² + 6t + 5; u^T_d = u_d for d ≤ 32 and
u^T_33 < u_33 -/
theorem triangle_1_2 (hM : IdealM (Mq 5 ((-1) * 6))) :
    (∀ d : Nat, d ≤ 32 → sph eval d = sph (fun w => evM hM (eval w)) d) ∧
    sph (fun w => evM hM (eval w)) 33 < sph eval 33 := by
  obtain ⟨_, h⟩ := thm_quad_uncond (c := 5) (e := 6) (by decide) (by decide) (by decide)
    (by decide) (Or.inl (by decide)) (-1) (Or.inr rfl)
  obtain ⟨_, hlt, ⟨n, hn, hn'⟩⟩ := h hM
  have h66 : lam 5 6 = 66 := by unfold lam; decide
  refine ⟨fun d hd => hlt d (by rw [h66]; omega), ?_⟩
  rw [h66] at hn
  have : n = 33 := by omega
  rw [this] at hn'; exact hn'

end Dev
