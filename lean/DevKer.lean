/-
DevKer.lean  --  Mathlib-free (Lean core v4.13.0).  Imports DevGeneral.

A concrete model of W_T, and a proof of the kernel hypothesis `KerHyp` (DevGeneral) for it.

Setting.  Let M ⊆ Λ = Z[t, t⁻¹] (coefficient functions Int → Int) be a set with the properties
collected in `IdealM M`:
* M is an additive subgroup (`hzero`, `hadd`, `hneg`), finitely supported (`hfin`);
* M is stable under the action of L (`hact`) and under the conjugation formula eq:conj (`hconj`);
* (D1) `hdop`: if A ∈ Λ and (1 − t⁻¹)·A ∈ M then A ∈ M;
* (D2) `hhalf`: if 2b ∈ M then b ∈ M.
For M = μ_T·Λ these are: μ_T reciprocal up to sign (stability), μ_T(1) ≠ 0 (D1), μ_T has an odd
coefficient (D2).  For μ = ct² ∓ et + c all of them are proved in DevKerQuad.

The model.  `WT hM = L × Λ/M` with the semidirect product (`WT.mul`), and
`evM hM (ℓ, P) = (ℓ, P mod M)`.  `evM_mul`: evM is a homomorphism G → L ⋉ Λ/M (by `rfl`).
For ζ = ζ_T not a root of unity with primitive minimal polynomial μ_T, ev_ζ (Section "generic
group") is the composite of evM (M = μ_T Λ) with the map L ⋉ Λ/μ_TΛ → Isom(C),
(ℓ, [P]) ↦ (z ↦ ℓ(ζ)(z) + P(ζ)).  That map is injective iff
  (i) ℓ ↦ ℓ(ζ) is injective on L (ζ not a root of unity, ζ ∉ R), and
  (ii) {P ∈ Λ : P(ζ) = 0} = μ_T Λ (μ_T the minimal polynomial; Gauss's lemma Q → Z).
These two facts about complex numbers are the only input NOT formalised; with them the image
of evM is W_T up to isomorphism, word lengths included.

Proved here (unconditionally): `kerHyp_model : KerHyp (evM hM) M`, i.e. for g, g' ∈ G,
  evM g = evM g' ↔ g⁻¹g' = τ_{2b} for some b ∈ M.
The proof uses thm:length(a) (`tau_even`, A ∈ 2Λ), (D1) and (D2).
-/
import DevGeneral

namespace Dev

/-- the algebraic properties of M = μ_T Λ used for the kernel (see the header) -/
structure IdealM (M : (Int → Int) → Prop) : Prop where
  hzero : M (fun _ => 0)
  hadd : ∀ a b, M a → M b → M (fun j => a j + b j)
  hneg : ∀ a, M a → M (fun j => -a j)
  hact : ∀ l a, M a → M (act l a)
  hconj : ∀ l a, M a → M (conjA l a)
  hfin : ∀ a, M a → FinSupp a
  hdop : ∀ a, FinSupp a → M (Dop a) → M a
  hhalf : ∀ b, M (fun j => 2 * b j) → M b

variable {M : (Int → Int) → Prop}

theorem M_congr {a b : Int → Int} (ha : M a) (h : ∀ j, a j = b j) : M b := by
  have : a = b := funext h
  exact this ▸ ha

theorem IdealM.hsub (hM : IdealM M) {a b : Int → Int} (ha : M a) (hb : M b) :
    M (fun j => b j - a j) :=
  M_congr (hM.hadd _ _ hb (hM.hneg _ ha)) (fun j => by (try dsimp only); omega)

theorem IdealM.htwo (hM : IdealM M) {b : Int → Int} (hb : M b) : M (fun j => 2 * b j) :=
  M_congr (hM.hadd _ _ hb hb) (fun j => by (try dsimp only); omega)

theorem IdealM.hdopF (hM : IdealM M) {a : Int → Int} (ha : M a) : M (Dop a) := by
  have h1 := hM.hact ⟨false, -1, false⟩ a ha
  refine M_congr (hM.hsub h1 ha) (fun j => ?_)
  show a j - act ⟨false, -1, false⟩ a j = a j - a (j + 1)
  have : act ⟨false, -1, false⟩ a j = a (j + 1) := by
    show a (j - -1) = a (j + 1); exact fun_arg (by omega)
  rw [this]

theorem act_sub (a : LEl) (P Q : Int → Int) (j : Int) :
    act a (fun i => P i - Q i) j = act a P j - act a Q j := by
  unfold act; cases a.neg <;> cases a.refl <;> simp <;> omega

/-! ## the concrete group L ⋉ Λ/M -/

def setoidM (hM : IdealM M) : Setoid (Int → Int) where
  r P Q := M (fun j => Q j - P j)
  iseqv := ⟨fun _ => M_congr hM.hzero (fun j => by (try dsimp only); omega),
    fun h => M_congr (hM.hneg _ h) (fun j => by (try dsimp only); omega),
    fun h1 h2 => M_congr (hM.hadd _ _ h1 h2) (fun j => by (try dsimp only); omega)⟩

/-- Λ/M -/
abbrev QM (hM : IdealM M) := Quotient (setoidM hM)

/-- the model of W_T: L × Λ/M -/
abbrev WT (hM : IdealM M) := LEl × QM hM

def qadd (hM : IdealM M) : QM hM → QM hM → QM hM :=
  Quotient.lift₂ (s₁ := setoidM hM) (s₂ := setoidM hM)
    (fun P Q => Quotient.mk (setoidM hM) (fun j => P j + Q j))
    (fun a1 b1 a2 b2 h1 h2 => Quotient.sound (s := setoidM hM)
      (show M _ from M_congr (hM.hadd _ _ h1 h2) (fun j => by (try dsimp only); omega)))

def qact (hM : IdealM M) (l : LEl) : QM hM → QM hM :=
  Quotient.lift (s := setoidM hM) (fun P => Quotient.mk (setoidM hM) (act l P))
    (fun a b h => Quotient.sound (s := setoidM hM)
      (show M _ from M_congr (hM.hact l _ h) (fun j => act_sub l b a j)))

/-- the semidirect product on L × Λ/M -/
def WT.mul (hM : IdealM M) (x y : WT hM) : WT hM := (LEl.mul x.1 y.1, qadd hM x.2 (qact hM x.1 y.2))

/-- the evaluation map G → L ⋉ Λ/M -/
def evM (hM : IdealM M) (g : GEl) : WT hM := (g.l, Quotient.mk (setoidM hM) g.P)

/-- evM is a homomorphism -/
theorem evM_mul (hM : IdealM M) (g g' : GEl) :
    evM hM (GEl.mul g g') = WT.mul hM (evM hM g) (evM hM g') := rfl

theorem evM_eq (hM : IdealM M) (g g' : GEl) :
    evM hM g = evM hM g' ↔ g.l = g'.l ∧ M (fun j => g'.P j - g.P j) := by
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h, Quotient.exact (s := setoidM hM) (congrArg Prod.snd h)⟩
  · rintro ⟨h1, h2⟩
    have h3 : Quotient.mk (setoidM hM) g.P = Quotient.mk (setoidM hM) g'.P :=
      Quotient.sound (s := setoidM hM) h2
    unfold evM; rw [h1, h3]

theorem LEl.eq_of_inv_mul {a b : LEl} (h : LEl.mul (LEl.inv a) b = LEl.one) : b = a := by
  calc b = LEl.mul (LEl.mul a (LEl.inv a)) b := by rw [LEl.mul_inv, LEl.one_mul]
    _ = LEl.mul a (LEl.mul (LEl.inv a) b) := LEl.mul_assoc _ _ _
    _ = a := by rw [h, LEl.mul_one]

/-- **the kernel hypothesis holds in the model** -/
theorem kerHyp_model (hM : IdealM M) : KerHyp (evM hM) M := by
  intro g g' hg hg'
  rw [evM_eq]
  obtain ⟨w, rfl⟩ := hg
  obtain ⟨w', rfl⟩ := hg'
  have hPu : ∀ j, (GEl.mul (GEl.inv (eval w)) (eval w')).P j =
      act (LEl.inv (eval w).l) (fun i => (eval w').P i - (eval w).P i) j := by
    intro j
    show -act (LEl.inv (eval w).l) (eval w).P j + act (LEl.inv (eval w).l) (eval w').P j = _
    rw [act_sub]; omega
  constructor
  · rintro ⟨hl, hP⟩
    have hu : GEl.mul (GEl.inv (eval w)) (eval w') = eval (w.reverse ++ w') := by
      rw [eval_append, eval_reverse]
    obtain ⟨hs1, hs2⟩ := evalFrom_spec GEl.one (w.reverse ++ w')
    obtain ⟨A, hAdef⟩ : ∃ A, A = charge LEl.one (w.reverse ++ w') := ⟨_, rfl⟩
    have hAfin : FinSupp A := by rw [hAdef]; exact charge_fin _ _
    have hl1 : (GEl.mul (GEl.inv (eval w)) (eval w')).l = LEl.one := by
      show LEl.mul (LEl.inv (eval w).l) (eval w').l = LEl.one
      rw [← hl, LEl.inv_mul]
    have hP1 : ∀ j, (GEl.mul (GEl.inv (eval w)) (eval w')).P j = Dop A j := by
      intro j; rw [hu]
      have := hs2 j
      have e : GEl.one.P j = 0 := rfl
      rw [e, Int.zero_add] at this; rw [hAdef]; exact this
    have hA : eval (w.reverse ++ w') = tau A := by
      rw [← hu]; exact GEl.ext' hl1 hP1
    have hev := tau_even hAfin hA
    have hA2 : ∀ j, A j = 2 * (A j / 2) := fun j => by obtain ⟨t, ht⟩ := hev j; omega
    have hMD : M (Dop A) :=
      M_congr (hM.hact (LEl.inv (eval w).l) _ hP) (fun j => (hPu j).symm.trans (hP1 j))
    have hMA : M A := hM.hdop _ hAfin hMD
    have hMb : M (fun j => A j / 2) := hM.hhalf _ (M_congr hMA hA2)
    refine ⟨fun j => A j / 2, hMb, ?_⟩
    rw [hu, hA]; unfold tau; congr 1; funext j
    show A j - A (j + 1) = 2 * (A j / 2) - 2 * (A (j + 1) / 2)
    have := hA2 j; have := hA2 (j + 1); omega
  · rintro ⟨b, hb, he⟩
    have hl : (eval w').l = (eval w).l := by
      apply LEl.eq_of_inv_mul
      have := congrArg GEl.l he
      exact this
    refine ⟨hl.symm, ?_⟩
    have e1 : eval w' = GEl.mul (eval w) (GEl.mul (GEl.inv (eval w)) (eval w')) := by
      rw [← GEl.mul_assoc, GEl.mul_inv, GEl.one_mul]
    rw [he] at e1
    have hm := hM.hact (eval w).l _ (hM.hdopF (hM.htwo hb))
    refine M_congr hm (fun j => ?_)
    show _ = (eval w').P j - (eval w).P j
    have := congrArg (fun g => g.P j) e1
    dsimp only at this
    rw [this]
    show _ = (eval w).P j + act (eval w).l (Dop fun j => 2 * b j) j - (eval w).P j
    omega

end Dev
