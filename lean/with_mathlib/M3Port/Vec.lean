/-
M3Vec.lean  --  Mathlib-free (Lean core v4.13.0).  Imports M3Kinds, M3Neumann.

paper2b app:M3prime, the series of the statement and Lemma M3:lem:conv(c),(d) for them.
For a solution P of eq:app-bulk:
  B_0 = 1 + gS,  B_0z = 1 + y gS,  B_0^{[s]},  Q_b = P_b / 2,
  μ_s  (eq:app-mu),  E_s (eq:app-E),  λ_s = E_s + 2 μ_s (eq:app-lambda),
  GV_s = ((I-T)^{-1} D_e λ)_s = Σ_t Res(s,t) · 2x^{2+2t} λ_t      (e_t = 2 q^{1+t}),
  W_+ = x^{-1} ⟨μ, GV⟩,    W_- = x^{-1} ⟨½E, GV⟩ = x^{-1} · ½ ⟨E, GV⟩.
`shiftDown F` is x^{-1} F; it is legitimate when ord F ≥ 1 (`pair_ord`).

Proved here:
  * orders: ord μ_s ≥ 2s+1, ord E_s ≥ 2s, ord GV_s ≥ 2; every family summed is summable
    (`mu_fam_summable`, `E_fam_summable`, `GV_fam_summable`, `pair_summable`) — lem:conv(c), second half;
  * integrality (lem:conv(d)): P_b = 2 Q_b exactly (`Q_exact`); every coefficient of GV_s is even
    (`GV_even`, the factor 2 of D_e), hence ⟨E, GV⟩ is even (`EGV_even`) and W_- is the exact
    half (`Wm_exact`);
  * `Wpm_sum`: 2 (W_+ + W_-) = x^{-1} ⟨λ, GV⟩, i.e. W_+ + W_- = (2x)^{-1} ⟨λ, (I-T)^{-1} D_e λ⟩.
Coefficients are integers by construction (PS = ℕ → ℕ → ℤ).
-/
import M3Port.Kinds
import M3Neumann

namespace M3

section
variable (P : Nat → PS)

noncomputable def B0 : PS := add (mono 0 0 1) (gS P)
noncomputable def B0z : PS := add (mono 0 0 1) (mulMono 0 1 1 (gS P))
noncomputable def B0s (s : Nat) : PS := if s = 0 then B0z P else B0 P
def Qb (b : Nat) : PS := halfPS (P b)

/-- eq:app-mu -/
noncomputable def muV (s : Nat) : PS :=
  add (mulMono (2 * s + 1) 0 1 (B0 P))
    (tsum (fun b => if b = 0 then zeroPS else
      add (mulMono (max (2 * b - 1) (2 * s + 1)) 0 1 (Qb P b))
          (mulMono (max (2 * b + 1) (2 * s + 1)) 0 1 (Qb P b))))

/-- eq:app-E -/
noncomputable def EV (s : Nat) : PS :=
  add (add (mulMono (2 * s) 0 1 (B0s P s)) (mulMono (2 * s + 2) 0 1 (B0 P)))
    (tsum (fun b => if b = 0 then zeroPS else
      add (mulMono (max (2 * s) (2 * b)) 0 1 (P b)) (mulMono (max (2 * s + 2) (2 * b)) 0 1 (P b))))

/-- eq:app-lambda -/
noncomputable def lamV (s : Nat) : PS := add (EV P s) (add (muV P s) (muV P s))

/-- ((I - T)^{-1} D_e λ)_s -/
noncomputable def GV (s : Nat) : PS := tsum (fun t => mul (Res s t) (mulMono (2 + 2 * t) 0 2 (lamV P t)))

def shiftDown (F : PS) : PS := fun n m => F (n + 1) m

noncomputable def pairMu : PS := tsum (fun s => mul (muV P s) (GV P s))
noncomputable def pairE : PS := tsum (fun s => mul (EV P s) (GV P s))
noncomputable def pairLam : PS := tsum (fun s => mul (lamV P s) (GV P s))

/-- W_+ = x^{-1} ⟨μ, (I-T)^{-1} D_e λ⟩ -/
noncomputable def Wp : PS := shiftDown (pairMu P)
/-- W_- = x^{-1} ⟨½E, (I-T)^{-1} D_e λ⟩ -/
noncomputable def Wm : PS := shiftDown (halfPS (pairE P))
end

/-! ### orders and summability -/

theorem ord_add {f g : PS} {N : Nat} (hf : OrdGe f N) (hg : OrdGe g N) : OrdGe (add f g) N :=
  fun n m h => by simp only [add]; rw [hf n m h, hg n m h]; rfl

theorem ord_zero (N : Nat) : OrdGe zeroPS N := fun _ _ _ => rfl

theorem mu_fam_summable (P : Nat → PS) (s : Nat) :
    Summable (fun b => if b = 0 then zeroPS else
      add (mulMono (max (2 * b - 1) (2 * s + 1)) 0 1 (Qb P b))
          (mulMono (max (2 * b + 1) (2 * s + 1)) 0 1 (Qb P b))) := fun b => by
  by_cases h : b = 0
  · simp only [h, if_true]; exact ord_zero _
  · simp only [h, if_false]; exact ord_add (ordGe_mulMono (by omega)) (ordGe_mulMono (by omega))

theorem E_fam_summable (P : Nat → PS) (s : Nat) :
    Summable (fun b => if b = 0 then zeroPS else
      add (mulMono (max (2 * s) (2 * b)) 0 1 (P b)) (mulMono (max (2 * s + 2) (2 * b)) 0 1 (P b))) := fun b => by
  by_cases h : b = 0
  · simp only [h, if_true]; exact ord_zero _
  · simp only [h, if_false]; exact ord_add (ordGe_mulMono (by omega)) (ordGe_mulMono (by omega))

theorem mu_ord (P : Nat → PS) (s : Nat) : OrdGe (muV P s) (2 * s + 1) := by
  refine ord_add (ordGe_mulMono (Nat.le_refl _)) (tsum_ord (fun b => ?_))
  by_cases h : b = 0
  · simp only [h, if_true]; exact ord_zero _
  · simp only [h, if_false]; exact ord_add (ordGe_mulMono (by omega)) (ordGe_mulMono (by omega))

theorem E_ord (P : Nat → PS) (s : Nat) : OrdGe (EV P s) (2 * s) := by
  refine ord_add (ord_add (ordGe_mulMono (Nat.le_refl _)) (ordGe_mulMono (by omega))) (tsum_ord (fun b => ?_))
  by_cases h : b = 0
  · simp only [h, if_true]; exact ord_zero _
  · simp only [h, if_false]; exact ord_add (ordGe_mulMono (by omega)) (ordGe_mulMono (by omega))

theorem res_ord0 (s t : Nat) : OrdGe (Res s t) 0 := fun _ _ h => absurd h (by omega)

theorem GV_fam_summable (P : Nat → PS) (s : Nat) :
    Summable (fun t => mul (Res s t) (mulMono (2 + 2 * t) 0 2 (lamV P t))) := fun t =>
  ord_mono (mul_ord (res_ord0 s t) (ordGe_mulMono (Nat.le_refl _))) (by omega)

theorem GV_ord (P : Nat → PS) (s : Nat) : OrdGe (GV P s) 2 :=
  tsum_ord (fun t => ord_mono (mul_ord (res_ord0 s t) (ordGe_mulMono (Nat.le_refl _))) (by omega))

theorem pair_summable (P : Nat → PS) :
    Summable (fun s => mul (muV P s) (GV P s)) ∧ Summable (fun s => mul (EV P s) (GV P s)) ∧
    Summable (fun s => mul (lamV P s) (GV P s)) :=
  ⟨fun s => ord_mono (mul_ord (mu_ord P s) (GV_ord P s)) (by omega),
   fun s => ord_mono (mul_ord (E_ord P s) (GV_ord P s)) (by omega),
   fun s => ord_mono (mul_ord (ord_add (ord_mono (E_ord P s) (Nat.le_refl _))
      (ord_add (ord_mono (mu_ord P s) (by omega)) (ord_mono (mu_ord P s) (by omega)))) (GV_ord P s)) (by omega)⟩

/-- the pairings have order ≥ 2, so x^{-1} of them is a power series -/
theorem pair_ord (P : Nat → PS) : OrdGe (pairMu P) 2 ∧ OrdGe (pairE P) 2 ∧ OrdGe (pairLam P) 2 :=
  ⟨tsum_ord (fun s => ord_mono (mul_ord (mu_ord P s) (GV_ord P s)) (by omega)),
   tsum_ord (fun s => ord_mono (mul_ord (E_ord P s) (GV_ord P s)) (by omega)),
   tsum_ord (fun s => ord_mono (mul_ord (ord_zero' (lamV P s)) (GV_ord P s)) (by omega))⟩
where ord_zero' (f : PS) : OrdGe f 0 := fun _ _ h => absurd h (by omega)

/-! ### integrality, lem:conv(d) -/

def Even2 (f : PS) : Prop := ∀ n m, f n m % 2 = 0

theorem Q_exact (P : Nat → PS) (hP : IsBulkSol P) (b : Nat) (hb : 1 ≤ b) : P b = add (Qb P b) (Qb P b) := by
  funext n m
  have := (lem_bulk P hP b hb n m).2.2.1
  simp only [add, Qb, halfPS]; rw [this]; omega

theorem fsum_even {f : Nat → Int} (h : ∀ i, f i % 2 = 0) : ∀ n, fsum f n % 2 = 0
  | 0 => rfl
  | n + 1 => by rw [fsum_succ]; have := fsum_even h n; have := h n; omega

theorem mul_even_right (f g : PS) (hg : Even2 g) : Even2 (mul f g) := by
  intro n m; simp only [mul]
  apply fsum_even; intro i; apply fsum_even; intro j
  have h := hg (n - i) (m - j)
  rw [show g (n - i) (m - j) = 2 * (g (n - i) (m - j) / 2) by omega, Int.mul_left_comm]
  exact Int.mul_emod_right 2 _

theorem tsum_even {F : Nat → PS} (h : ∀ k, Even2 (F k)) : Even2 (tsum F) :=
  fun n m => fsum_even (fun k => h k n m) (n + 1)

theorem GV_even (P : Nat → PS) (s : Nat) : Even2 (GV P s) :=
  tsum_even (fun t => mul_even_right _ _ (fun n m => by simp only [mulMono]; split <;> omega))

theorem EGV_even (P : Nat → PS) : Even2 (pairE P) :=
  tsum_even (fun s => mul_even_right _ _ (GV_even P s))

/-- W_- is the exact half: 2 W_- = x^{-1} ⟨E, GV⟩ -/
theorem Wm_exact (P : Nat → PS) (n m : Nat) : 2 * Wm P n m = shiftDown (pairE P) n m := by
  simp only [Wm, shiftDown, halfPS]; have := EGV_even P (n + 1) m; omega

theorem mul_add_left (f g h : PS) : mul (add f g) h = add (mul f h) (mul g h) := by
  funext n m; simp only [mul, add]
  rw [← fsum_add]; apply fsum_congr; intro i _
  rw [← fsum_add]; apply fsum_congr; intro j _
  rw [Int.add_mul]

theorem tsum_add (F G : Nat → PS) : tsum (fun k => add (F k) (G k)) = add (tsum F) (tsum G) := by
  funext n m; simp only [tsum, add]; rw [fsum_add]

/-- W_+ + W_- = (2x)^{-1} ⟨λ, (I-T)^{-1} D_e λ⟩, in the form 2 (W_+ + W_-) = x^{-1} ⟨λ, GV⟩ -/
theorem Wpm_sum (P : Nat → PS) (n m : Nat) :
    2 * (Wp P n m + Wm P n m) = shiftDown (pairLam P) n m := by
  have h1 := Wm_exact P n m
  have h2 : pairLam P = add (pairE P) (add (pairMu P) (pairMu P)) := by
    simp only [pairLam, lamV, pairE, pairMu]
    rw [← tsum_add, ← tsum_add]
    have : (fun s => mul (add (EV P s) (add (muV P s) (muV P s))) (GV P s))
        = (fun k => add (mul (EV P k) (GV P k)) (add (mul (muV P k) (GV P k)) (mul (muV P k) (GV P k)))) := by
      funext s; rw [mul_add_left, mul_add_left]
    rw [this]
  simp only [Wp, shiftDown] at h1 ⊢
  rw [h2]; simp only [add]; omega

end M3
