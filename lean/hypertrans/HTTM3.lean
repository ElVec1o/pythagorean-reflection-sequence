import HTTM2

/-!
# HTTM3: TM2 -> TM1 -> TM0 with a step count

Composition of `HTM.tr_steps` (TM2 -> `TM2to1.tr`) and `HTM.tm1_to_tm0_steps` (TM1 -> `TM1to0.tr`).
The one-tape machine is `TM1to0.tr (TM2to1.tr M)`, a Mathlib `TM0.Machine`: every step is ONE move or
ONE write.  Each TM1 statement of `TM2to1.tr M` has at most 2 moves/writes on any path, so one TM1
step costs at most 3 TM0 steps.
-/

namespace HTM

open Turing Turing.TM2to1 StateTransition Function
open Turing.TM2to1.Λ'

section

variable {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}

theorem mw_trNormal (q : TM2.Stmt Γ Λ σ) : mw (trNormal q : TM1.Stmt (Γ' K Γ) (Λ' K Γ Λ σ) σ) = 0 := by
  induction q with
  | push k f q ih => rfl
  | peek k f q ih => rfl
  | pop k f q ih => rfl
  | load a q ih => simpa [trNormal, mw] using ih
  | branch f q₁ q₂ ih₁ ih₂ => simp only [trNormal, mw, ih₁, ih₂]; rfl
  | goto l => rfl
  | halt => rfl

variable [Inhabited Λ]

theorem mw_tr (M : Λ → TM2.Stmt Γ Λ σ) (l' : Λ' K Γ Λ σ) : mw (tr M l') ≤ 2 := by
  cases l' with
  | normal q => simp only [tr, mw_trNormal]; omega
  | go k s q =>
    cases s <;> simp [tr, trStAct, mw]
  | ret q => simp [tr, mw, mw_trNormal]

variable [Inhabited σ] (M : Λ → TM2.Stmt Γ Λ σ) (Bc : ℕ → ℕ) {A : ℕ}

/-- `n` TM2 blocks (stacks of length `<= H` initially, `<= A` stack actions per block, cost of a
block `<= Bc H`, `Bc` monotone) are simulated by the one-tape machine `TM1to0.tr (TM2to1.tr M)`
in at most `3 * (n * (1 + Bc (H + n * A)))` steps, each of them one move or one write. -/
theorem tm2_to_tm0_steps (hmono : Monotone Bc) (hc : ∀ l H, cost (M l) H ≤ Bc H)
    (hA : ∀ l, acts (M l) ≤ A) (n : ℕ) {a b : TM2.Cfg Γ Λ σ}
    {a₂ : TM1.Cfg (Γ' K Γ) (Λ' K Γ Λ σ) σ} {H : ℕ}
    (ha : TrCfg a a₂) (hH : ∀ k, (a.stk k).length ≤ H) (h : StepsTo (TM2.step M) n a b) :
    ∃ (b₂ : TM1.Cfg (Γ' K Γ) (Λ' K Γ Λ σ) σ) (m : ℕ), TrCfg b b₂ ∧
      m ≤ 3 * (n * (1 + Bc (H + n * A))) ∧
      StepsTo (TM0.step (TM1to0.tr (tr M))) m (TM1to0.trCfg (tr M) a₂) (TM1to0.trCfg (tr M) b₂) := by
  obtain ⟨b₂, m₁, hb, hm₁, h₁⟩ := tr_steps M Bc hmono hc hA n ha hH h
  obtain ⟨m, hm, h₂⟩ := tm1_to_tm0_steps (tr M) (B := 2) (fun l => mw_tr M l) m₁ _ _ h₁
  refine ⟨b₂, m, hb, ?_, h₂⟩
  calc m ≤ m₁ * (2 + 1) := hm
    _ ≤ (n * (1 + Bc (H + n * A))) * (2 + 1) := Nat.mul_le_mul_right _ hm₁
    _ = 3 * (n * (1 + Bc (H + n * A))) := by rw [Nat.mul_comm]

end

end HTM
