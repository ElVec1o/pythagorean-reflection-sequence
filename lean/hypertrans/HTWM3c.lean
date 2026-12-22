import HTWM3a
import HTWM2

/-!
# HTWM3c: the printed minimum (L19, light part)

`costs` is the set over which the printed formula (eq:metric) takes the minimum:
admissible boundary data `(d_1, d_m)`, ink choices `(ι_1, ι_m)`, value
`Σ_v t_v(w, β) + P_s + P_e`.  We prove that its least element is `Σ_v τ_v + κ`.
-/
namespace HTWM

open M3

/-- the first edge of a boundary datum -/
def e1 (d1 : ℤ) : ℤ := if d1 = 1 then 0 else -1

namespace St
variable (X : St)

/-- the last edge of a boundary datum -/
def em (dm : ℤ) : ℤ := if dm = 1 then X.k - 1 else X.k

/-- admissible boundary data (A0), (A1), (A2), (A3) -/
def Adm (d1 dm : ℤ) : Prop := 0 < X.wt (e1 d1) ∧ 0 < X.wt (X.em dm) ∧
  ¬ (X.k ≠ 0 ∧ X.wt (e1 d1) = 1 ∧ 0 < X.wt (-1 - e1 d1)) ∧
  ¬ (X.k ≠ 0 ∧ X.wt (X.em dm) = 1 ∧ 0 < X.wt (2 * X.k - 1 - X.em dm)) ∧
  ¬ (X.k = 0 ∧ e1 d1 = X.em dm ∧ X.wt (e1 d1) = 2 ∧ 0 < X.wt (-1 - e1 d1))

/-- ink choices -/
def Ink (d1 dm i1 im : ℤ) : Prop := InkOK (X.y (e1 d1)) i1 ∧ InkOK (X.y (X.em dm)) im ∧
  (e1 d1 = X.em dm → X.y (e1 d1) = 0 → im = -i1)

/-- the turn term `t_v(w, β)` -/
noncomputable def tv (d1 dm v : ℤ) : ℕ :=
  (((X.wt v : ℤ) - X.wt (v - 1) - (if v = 0 then d1 else 0) + (if v = X.k then dm else 0)) / 2).toNat

/-- the set over which the printed formula takes the minimum -/
def costs : Set ℕ := {n | ∃ d1 dm i1 im, pm d1 ∧ pm dm ∧ X.Adm d1 dm ∧ X.Ink d1 dm i1 im ∧
  n = ∑ᶠ v, X.tv d1 dm v + (Ps d1 i1 + Pe X.d X.e dm im)}

theorem Wt_wt (j : ℤ) : Wt (X.y j) (X.wt j) := by
  have h := X.gM.Wg_Wt (-j - 1)
  rw [← X.wt_eq] at h
  have e : -(-j - 1) - 1 = j := by omega
  rw [gM_d, e] at h
  exact h

theorem tau_zero : X.tauv 0 = 0 := by unfold tauv; rw [if_pos (Or.inl rfl)]
theorem tau_k : X.tauv X.k = 0 := by unfold tauv; rw [if_pos (Or.inr rfl)]

theorem finsum_wt (F : ℤ → ℕ) (hF : ∀ v, F v ≠ 0 → X.wt v ≠ 0) :
    ∑ᶠ v, F v = M3.nsum (fun s => F (0 - s)) X.gM.A (X.gM.B - X.gM.A + 2).toNat := by
  have hA := X.gM.A_spec; have hB := X.gM.B_spec
  refine finsum_eq_nsum F 0 X.gM.A _ (fun v hv => ?_)
  have h1 := hF v hv
  rw [X.wt_eq] at h1
  have : ¬ (-v - 1 < X.gM.A ∨ X.gM.B < -v - 1) := fun h' => h1 (X.gM.Wg_out h')
  omega

theorem tv_supp (d1 dm : ℤ) (h1 : pm d1) (h2 : pm dm)
    (hne : X.k = 0 → X.wt 0 ≠ 0 ∨ X.wt (-1) ≠ 0) (v : ℤ) (hv : X.tv d1 dm v ≠ 0) :
    X.wt v ≠ 0 := by
  unfold tv at hv; unfold pm at h1 h2
  intro h0
  apply hv
  by_cases hv0 : v = 0
  · by_cases hvk : v = X.k
    · have := hne (by omega)
      subst hv0
      have h3 : X.wt (0 - 1) = X.wt (-1) := by congr 1
      rw [h0, h3, if_pos rfl, if_pos hvk]
      omega
    · rw [h0, if_pos hv0, if_neg hvk]; omega
  · by_cases hvk : v = X.k
    · rw [h0, if_neg hv0, if_pos hvk]; omega
    · rw [h0, if_neg hv0, if_neg hvk]; omega

theorem tau_supp (v : ℤ) (hv : X.tauv v ≠ 0) : X.wt v ≠ 0 := by
  unfold tauv at hv
  intro h0
  apply hv
  rw [h0]
  split <;> omega

theorem tv_eq_tau (d1 dm v : ℤ) (h0 : v ≠ 0) (hk : v ≠ X.k) : X.tv d1 dm v = X.tauv v := by
  unfold tv tauv
  rw [if_neg h0, if_neg hk, if_neg (show ¬ (v = 0 ∨ v = X.k) by omega)]
  omega

theorem sum_tv_zero (d1 dm : ℤ) (h1 : pm d1) (h2 : pm dm) (hk : X.k = 0)
    (hne : X.wt 0 ≠ 0 ∨ X.wt (-1) ≠ 0) :
    ∑ᶠ v, X.tv d1 dm v = ∑ᶠ v, X.tauv v + X.tv d1 dm 0 := by
  have hr := X.gM.rng
  rw [X.finsum_wt _ (X.tv_supp d1 dm h1 h2 (fun _ => hne)), X.finsum_wt _ X.tau_supp]
  have := nsum_off1 (f := fun s => X.tv d1 dm (0 - s)) (h := fun s => X.tauv (0 - s))
    (a := X.gM.A) (p := 0) (n := (X.gM.B - X.gM.A + 2).toNat) ⟨by omega, by omega⟩
    (fun s _ _ hs => X.tv_eq_tau d1 dm _ (by omega) (by omega))
  have e := X.tau_zero
  have this' : nsum (fun s => X.tv d1 dm (0 - s)) X.gM.A (X.gM.B - X.gM.A + 2).toNat + X.tauv (0 - 0) =
      nsum (fun s => X.tauv (0 - s)) X.gM.A (X.gM.B - X.gM.A + 2).toNat + X.tv d1 dm (0 - 0) := this
  rw [Int.sub_self] at this'
  omega

theorem sum_tv_nz (d1 dm : ℤ) (h1 : pm d1) (h2 : pm dm) (hk : X.k ≠ 0) :
    ∑ᶠ v, X.tv d1 dm v = ∑ᶠ v, X.tauv v + X.tv d1 dm 0 + X.tv d1 dm X.k := by
  have hr := X.gM.rng
  have hk' : X.gM.k = -X.k := rfl
  rw [X.finsum_wt _ (X.tv_supp d1 dm h1 h2 (fun h => absurd h hk)), X.finsum_wt _ X.tau_supp]
  have := nsum_off2 (f := fun s => X.tv d1 dm (0 - s)) (h := fun s => X.tauv (0 - s))
    (a := X.gM.A) (p := 0) (r := -X.k) (n := (X.gM.B - X.gM.A + 2).toNat) ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩ (by omega)
    (fun s _ _ hs hs' => X.tv_eq_tau d1 dm _ (by omega) (by omega))
  have e := X.tau_zero
  have e' := X.tau_k
  have this' : nsum (fun s => X.tv d1 dm (0 - s)) X.gM.A (X.gM.B - X.gM.A + 2).toNat +
      X.tauv (0 - 0) + X.tauv (0 - -X.k) =
      nsum (fun s => X.tauv (0 - s)) X.gM.A (X.gM.B - X.gM.A + 2).toNat +
      X.tv d1 dm (0 - 0) + X.tv d1 dm (0 - -X.k) := this
  have z1 : (0:ℤ) - 0 = 0 := by omega
  have z2 : (0:ℤ) - -X.k = X.k := by omega
  rw [z1, z2] at this'
  omega


theorem k0_iff (hk : X.k = 0) (d1 dm i1 im : ℤ) (h1 : pm d1) (h2 : pm dm) :
    (X.Adm d1 dm ∧ X.Ink d1 dm i1 im) ↔
    (0 < (if d1 = 1 then X.wt 0 else X.wt (-1)) ∧ 0 < (if dm = -1 then X.wt 0 else X.wt (-1)) ∧
      ¬ (d1 = -dm ∧ (if d1 = 1 then X.wt 0 else X.wt (-1)) = 2 ∧
          0 < (if d1 = 1 then X.wt (-1) else X.wt 0)) ∧
      InkOK (if d1 = 1 then X.y 0 else X.y (-1)) i1 ∧
      InkOK (if dm = -1 then X.y 0 else X.y (-1)) im ∧
      (d1 = -dm → (if d1 = 1 then X.y 0 else X.y (-1)) = 0 → im = -i1)) := by
  unfold pm at h1 h2
  unfold Adm Ink e1 em
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp [hk] <;> tauto

theorem k_ne_iff_s (hk : X.k ≠ 0) (d1 : ℤ) (h1 : pm d1) :
    (0 < X.wt (e1 d1) ∧ ¬ (X.wt (e1 d1) = 1 ∧ 0 < X.wt (-1 - e1 d1))) ↔
    ((d1 = 1 ∧ okE (X.wt 0) (X.wt (-1))) ∨ (d1 = -1 ∧ okE (X.wt (-1)) (X.wt 0))) := by
  unfold pm at h1; unfold okE e1
  rcases h1 with rfl | rfl <;> simp <;> tauto

theorem k_ne_iff_e (hk : X.k ≠ 0) (dm : ℤ) (h1 : pm dm) :
    (0 < X.wt (X.em dm) ∧ ¬ (X.wt (X.em dm) = 1 ∧ 0 < X.wt (2 * X.k - 1 - X.em dm))) ↔
    ((dm = -1 ∧ okE (X.wt X.k) (X.wt (X.k - 1))) ∨ (dm = 1 ∧ okE (X.wt (X.k - 1)) (X.wt X.k))) := by
  unfold pm at h1; unfold okE em
  have e1' : 2 * X.k - 1 - (X.k - 1) = X.k := by omega
  have e2' : 2 * X.k - 1 - X.k = X.k - 1 := by omega
  have e3' : 2 * X.k - X.k = X.k := by omega
  rcases h1 with rfl | rfl <;> simp [e1', e2', e3'] <;> tauto

end St
end HTWM
