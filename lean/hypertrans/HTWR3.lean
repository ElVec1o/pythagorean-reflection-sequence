import HTWR2
import HTGM7

/-!
# HTWR3: the growth series of `Λ ≀ ℤ` for the standard generators (Parry's formula)

`gs A d = ∑_i x^{d_i}`.  With `ℓ = ∑_{x ∈ Λ} x^{N x}`, `b = ∑_u x^{B u}` and `r = ∑_{k, u} x^{R k u}` the recursions of
HTWR2 give

  `b = x² ℓ b + (1 - x²)`,   `r = ℓ b + x ℓ r`,   `growth = b r + x r (ℓ b)`,

hence `parry`:  `growth * ((1 - x² ℓ)² (1 - x ℓ)) = ℓ (1 - x²)² (1 + x ℓ)`.
-/

namespace HTWR

open LL (Wr)
open PowerSeries HTGM
open Classical

noncomputable section

/-! ### Sums of powers of `x` -/

section rules

variable (A : Type*) [CommRing A] {ι ι' α β : Type*}

/-- `∑_i x^{d_i}` -/
def gs (d : ι → ℕ) : A⟦X⟧ := psum fun i => (X : A⟦X⟧) ^ d i

variable {A}

theorem gs_congr {d d' : ι → ℕ} (h : ∀ i, d i = d' i) : gs A d = gs A d' := congrArg (gs A) (funext h)

theorem gs_equiv (e : ι ≃ ι') (d : ι' → ℕ) : gs A (fun i => d (e i)) = gs A d :=
  psum_equiv e (fun i => (X : A⟦X⟧) ^ d i)

theorem FB_equiv (e : ι ≃ ι') {d : ι' → ℕ} (h : FB fun i => d (e i)) : FB d :=
  h.of_le e.symm e.symm.injective 0 (fun j => by
    show d (e (e.symm j)) ≤ d j + 0
    rw [e.apply_symm_apply, add_zero])

theorem gs_succ {d : ι → ℕ} (h : FB d) : FB (fun i => d i + 1) ∧ gs A (fun i => d i + 1) = X * gs A d := by
  refine ⟨h.of_le id Function.injective_id 0 (fun j => by show d j ≤ d j + 1 + 0; omega), ?_⟩
  unfold gs
  rw [← psum_mul_left (LF_pow h)]
  exact psum_congr fun i => pow_succ' _ _

theorem gs_prod {f : ι → ℕ} {g : ι' → ℕ} (hf : FB f) (hg : FB g) :
    FB (fun p : ι × ι' => f p.1 + g p.2) ∧ gs A (fun p : ι × ι' => f p.1 + g p.2) = gs A f * gs A g := by
  have h : FB (fun p : ι × ι' => f p.1 + g p.2) := fun n =>
    ((hf n).prod (hg n)).subset (fun p hp => by
      have hp' : f p.1 + g p.2 ≤ n := hp
      exact ⟨show f p.1 ≤ n by omega, show g p.2 ≤ n by omega⟩)
  refine ⟨h, ?_⟩
  unfold gs
  rw [psum_curry (LF_pow h), ← psum_mul_right (LF_pow hf)]
  refine psum_congr fun i => ?_
  rw [← psum_mul_left (LF_pow hg)]
  exact psum_congr fun j => pow_add _ _ _

/-- a sum over an index set that is the disjoint union of two images -/
theorem gs_split (e₁ : α → ι) (e₂ : β → ι) (h₁ : Function.Injective e₁) (h₂ : Function.Injective e₂)
    (hne : ∀ a b, e₁ a ≠ e₂ b) (hc : ∀ i, i ∈ Set.range e₁ ∨ i ∈ Set.range e₂) {d : ι → ℕ}
    (f₁ : FB fun a => d (e₁ a)) (f₂ : FB fun b => d (e₂ b)) :
    FB d ∧ gs A d = gs A (fun a => d (e₁ a)) + gs A (fun b => d (e₂ b)) := by
  have h : FB d := fun n => (((f₁ n).image e₁).union ((f₂ n).image e₂)).subset (fun i hi => by
    rcases hc i with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact Or.inl ⟨a, hi, rfl⟩
    · exact Or.inr ⟨b, hi, rfl⟩)
  refine ⟨h, ?_⟩
  have hn2 : ∀ b, e₂ b ∉ Set.range e₁ := fun b ⟨a, ha⟩ => hne a b ha
  have l1 : LF fun i => if i ∈ Set.range e₁ then (X : A⟦X⟧) ^ d i else 0 := fun n =>
    (LF_pow (R := A) h n).subset (fun i hi hz => hi (by
      show coeff n (if i ∈ Set.range e₁ then (X : A⟦X⟧) ^ d i else 0) = 0
      split_ifs
      · exact hz
      · exact map_zero _))
  have l2 : LF fun i => if i ∈ Set.range e₁ then 0 else (X : A⟦X⟧) ^ d i := fun n =>
    (LF_pow (R := A) h n).subset (fun i hi hz => hi (by
      show coeff n (if i ∈ Set.range e₁ then 0 else (X : A⟦X⟧) ^ d i) = 0
      split_ifs
      · exact map_zero _
      · exact hz))
  have e : gs A d = psum fun i => (if i ∈ Set.range e₁ then (X : A⟦X⟧) ^ d i else 0) +
      (if i ∈ Set.range e₁ then 0 else (X : A⟦X⟧) ^ d i) := psum_congr fun i => by
    split_ifs
    · rw [add_zero]
    · rw [zero_add]
  rw [e, psum_add l1 l2, ← psum_emb e₁ h₁ (fun i hi => if_neg hi),
    ← psum_emb e₂ h₂ (fun i hi => if_pos ((hc i).resolve_right hi))]
  congr 1
  · exact psum_congr fun a => if_pos ⟨a, rfl⟩
  · exact psum_congr fun b => if_neg (hn2 b)

end rules

/-! ### Finiteness -/

variable {Λ : Type*} [Group Λ] {Y : Set Λ} {N : Λ → ℕ}

theorem FB_B (h1 : N 1 = 0) (hN : FB N) : FB (B N) := by
  have key : ∀ n, {u | B N u ≤ n} ⊆ {triv} ∪ consE '' ({x | N x ≤ n} ×ˢ {u | B N u ≤ n - 2 ∧ 2 ≤ n}) := by
    intro n u hu
    obtain ⟨⟨x, v⟩, rfl⟩ := consE.surjective u
    by_cases h : x = 1 ∧ v = triv
    · obtain ⟨rfl, rfl⟩ := h
      exact Or.inl hcons_triv
    · have hu' : B N (hcons x v) ≤ n := hu
      rw [B_cons h1 h] at hu'
      exact Or.inr ⟨(x, v), ⟨show N x ≤ n by omega, show B N v ≤ n - 2 ∧ 2 ≤ n by omega⟩, rfl⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    refine ((Set.finite_singleton _).union (((hN n).prod ?_).image _)).subset (key n)
    by_cases h : 2 ≤ n
    · exact (ih (n - 2) (by omega)).subset fun u hu => hu.1
    · exact Set.finite_empty.subset fun u hu => h hu.2

theorem FB_R (h1 : N 1 = 0) (hN : FB N) : FB fun j : ℕ × Hs Λ => R N j.1 j.2 := fun n =>
  ((Set.finite_Iic n).prod (FB_B h1 hN (2 * n + 2))).subset (fun j hj => by
    obtain ⟨k, u⟩ := j
    have hj' : R N k u ≤ n := hj
    unfold R at hj'
    refine ⟨show k ≤ n by omega, ?_⟩
    show B N u ≤ 2 * n + 2
    unfold B
    omega)

theorem FB_R0 (h1 : N 1 = 0) (hN : FB N) : FB fun u : Hs Λ => R N 0 u :=
  (FB_R h1 hN).of_le (fun u => (0, u)) (fun _ _ h => (Prod.mk.inj h).2) 0 (fun _ => le_refl _)

/-! ### The equations -/

section eqs

variable (A : Type*) [CommRing A] (h1 : N 1 = 0) (hN : FB N)
include h1 hN

theorem Eb : gs A (B N) = X ^ 2 * (gs A N * gs A (B N)) + (1 - X ^ 2) := by
  obtain ⟨f, e⟩ := gs_prod (A := A) hN (FB_B h1 hN)
  have h0 : ∀ p : Λ × Hs Λ, p ≠ (1, triv) →
      (if p = (1, triv) then (1 - X ^ 2 : A⟦X⟧) else 0) = 0 := fun p hp => if_neg hp
  have key : ∀ p : Λ × Hs Λ, (X : A⟦X⟧) ^ B N (consE p) =
      X ^ 2 * X ^ (N p.1 + B N p.2) + (if p = (1, triv) then (1 - X ^ 2 : A⟦X⟧) else 0) := by
    rintro ⟨x, u⟩
    show (X : A⟦X⟧) ^ B N (hcons x u) = X ^ 2 * X ^ (N x + B N u) + _
    by_cases h : x = 1 ∧ u = triv
    · obtain ⟨rfl, rfl⟩ := h
      rw [if_pos rfl, hcons_triv, B_triv h1, h1]
      ring
    · rw [if_neg (fun e => h (Prod.mk.inj e)), B_cons h1 h, pow_add, add_zero]
  calc gs A (B N) = gs A (fun p => B N (consE p)) := (gs_equiv consE _).symm
    _ = psum _ := psum_congr key
    _ = _ := by
      rw [psum_add ((LF_pow f).mul_left _) (LF.single _ h0), psum_mul_left (LF_pow f), psum_single _ h0,
        if_pos rfl, ← e]
      rfl

theorem E0 : gs A (fun u : Hs Λ => R N 0 u) = gs A N * gs A (B N) := by
  rw [← (gs_prod (A := A) hN (FB_B h1 hN)).2, ← gs_equiv consE]
  exact gs_congr fun p => R0_cons h1 p.1 p.2

omit h1 hN in
/-- put an entry in front of the half sequence, next to a marker -/
def consK : Λ × (ℕ × Hs Λ) ≃ ℕ × Hs Λ where
  toFun p := (p.2.1, hcons p.1 p.2.2)
  invFun j := (j.2.1 0, (j.1, htail j.2))
  left_inv _ := rfl
  right_inv j := Prod.ext rfl (consE.right_inv j.2)

theorem Er : gs A (fun j : ℕ × Hs Λ => R N j.1 j.2) =
    gs A N * gs A (B N) + X * (gs A N * gs A (fun j : ℕ × Hs Λ => R N j.1 j.2)) := by
  have fR := FB_R h1 hN
  obtain ⟨f, e⟩ := gs_prod (A := A) hN fR
  obtain ⟨f', e'⟩ := gs_succ (A := A) f
  have ec : ∀ p : Λ × (ℕ × Hs Λ), R N ((consK p).1 + 1) (consK p).2 = N p.1 + R N p.2.1 p.2.2 + 1 :=
    fun p => Rs_cons h1 p.2.1 p.1 p.2.2
  have f2 : FB fun j : ℕ × Hs Λ => R N (j.1 + 1) j.2 :=
    FB_equiv consK (by rw [funext ec]; exact f')
  have h := (gs_split (A := A) (fun u : Hs Λ => ((0 : ℕ), u)) (fun j : ℕ × Hs Λ => (j.1 + 1, j.2))
    (fun _ _ h => (Prod.mk.inj h).2)
    (fun a b h => Prod.ext (Nat.succ_injective (Prod.mk.inj h).1) (Prod.mk.inj h).2)
    (fun a b h => absurd (Prod.mk.inj h).1 (by omega))
    (fun i => by
      obtain ⟨k, u⟩ := i
      cases k with
      | zero => exact Or.inl ⟨u, rfl⟩
      | succ k => exact Or.inr ⟨(k, u), rfl⟩)
    (d := fun j : ℕ × Hs Λ => R N j.1 j.2) (FB_R0 h1 hN) f2).2
  refine h.trans ?_
  rw [E0 A h1 hN, ← e, ← e', ← gs_equiv consK]
  exact congrArg _ (gs_congr ec)

theorem EG : FB (L N) ∧ gs A (L N) =
    gs A (B N) * gs A (fun j : ℕ × Hs Λ => R N j.1 j.2) +
      X * (gs A (fun j : ℕ × Hs Λ => R N j.1 j.2) * (gs A N * gs A (B N))) := by
  obtain ⟨f, e⟩ := gs_prod (A := A) (FB_B h1 hN) (FB_R h1 hN)
  obtain ⟨g, e2⟩ := gs_prod (A := A) (FB_R h1 hN) (FB_R0 h1 hN)
  obtain ⟨g', e3⟩ := gs_succ (A := A) g
  -- marker `k ≥ 0`
  let s1 : Hs Λ × (ℕ × Hs Λ) ≃ ℕ × (Hs Λ × Hs Λ) :=
    ⟨fun p => (p.2.1, (p.1, p.2.2)), fun q => (q.2.1, (q.1, q.2.2)), fun _ => rfl, fun _ => rfl⟩
  -- marker `-(k + 1)`
  let s2 : (ℕ × Hs Λ) × Hs Λ ≃ ℕ × (Hs Λ × Hs Λ) :=
    ⟨fun p => (p.1.1, (p.1.2, p.2)), fun q => ((q.1, q.2.1), q.2.2), fun _ => rfl, fun _ => rfl⟩
  have c1 : ∀ p, L N (Int.ofNat (s1 p).1, (s1 p).2) = B N p.1 + R N p.2.1 p.2.2 := fun _ => rfl
  have c2 : ∀ p, L N (Int.negSucc (s2 p).1, (s2 p).2) = R N p.1.1 p.1.2 + R N 0 p.2 + 1 := fun p => by
    show R N p.1.1 p.1.2 + 1 + R N 0 p.2 = _
    omega
  have h := gs_split (A := A) (fun q : ℕ × (Hs Λ × Hs Λ) => (Int.ofNat q.1, q.2))
    (fun q : ℕ × (Hs Λ × Hs Λ) => (Int.negSucc q.1, q.2))
    (fun a b h => Prod.ext (Int.ofNat.inj (Prod.mk.inj h).1) (Prod.mk.inj h).2)
    (fun a b h => Prod.ext (Int.negSucc.inj (Prod.mk.inj h).1) (Prod.mk.inj h).2)
    (fun a b h => Int.noConfusion (Prod.mk.inj h).1)
    (fun i => by
      obtain ⟨k, u⟩ := i
      cases k with
      | ofNat k => exact Or.inl ⟨(k, u), rfl⟩
      | negSucc k => exact Or.inr ⟨(k, u), rfl⟩)
    (d := L N) (FB_equiv s1 (by rw [funext c1]; exact f)) (FB_equiv s2 (by rw [funext c2]; exact g'))
  refine ⟨h.1, h.2.trans ?_⟩
  rw [← e, ← E0 A h1 hN, ← e2, ← e3, ← gs_equiv s1, ← gs_equiv s2, gs_congr c1, gs_congr c2]

end eqs

/-! ### The growth series -/

/-- the growth series: the coefficient of `x^n` is the number of elements of length `n` -/
def growth (A : Type*) [CommRing A] {M : Type*} [Monoid M] (S : Set M) : A⟦X⟧ :=
  PowerSeries.mk fun n => (Nat.card {w : M // IsLen S w n} : A)

/-- elements of length `n` correspond to the data with `L = n` -/
def sphereE (hN : Nrm Y N) (n : ℕ) : {w : Wr Λ // IsLen (GY Y) w n} ≃ {x // L N x = n} :=
  E.subtypeEquiv fun w => isLen_iff hN w n

theorem sphere_finite (hN : Nrm Y N) (hF : FB N) (n : ℕ) : Finite {w : Wr Λ // IsLen (GY Y) w n} := by
  have : Finite {x // L N x = n} :=
    (((EG ℤ hN.one hF).1 n).subset (fun x (hx : L N x = n) => le_of_eq hx)).to_subtype
  exact Finite.of_equiv _ (sphereE hN n).symm

variable (A : Type*) [CommRing A]

theorem growth_eq (hN : Nrm Y N) (hF : FB N) : growth A (GY Y) = gs A (L N) := by
  ext n
  unfold growth gs
  rw [coeff_mk, coeff_psum_pow (EG A hN.one hF).1, Nat.card_congr (sphereE hN n)]

/-- **Parry's formula** for `Λ ≀ ℤ` and the generators `Y ∪ {b, b⁻¹}`, where `ℓ = gs A N` -/
theorem parry (hN : Nrm Y N) (hF : FB N) :
    growth A (GY Y) * ((1 - X ^ 2 * gs A N) ^ 2 * (1 - X * gs A N)) =
      gs A N * (1 - X ^ 2) ^ 2 * (1 + X * gs A N) := by
  have hb := Eb A hN.one hF
  have hr := Er A hN.one hF
  rw [growth_eq A hN hF, (EG A hN.one hF).2]
  generalize gs A (fun j : ℕ × Hs Λ => R N j.1 j.2) = r at *
  generalize gs A (B N) = b at *
  generalize gs A N = l at *
  have hb' : b * (1 - X ^ 2 * l) = 1 - X ^ 2 := by linear_combination hb
  have hr' : r * (1 - X * l) = l * b := by linear_combination hr
  calc _ = (r * (1 - X * l)) * b * (1 - X ^ 2 * l) ^ 2 * (1 + X * l) := by ring
    _ = l * (b * (1 - X ^ 2 * l)) ^ 2 * (1 + X * l) := by rw [hr']; ring
    _ = _ := by rw [hb']

end

end HTWR

#print axioms HTWR.sphere_finite
#print axioms HTWR.growth_eq
#print axioms HTWR.parry
